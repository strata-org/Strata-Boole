/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.HoareLogic.Hoare.Rules
import all Strata.DL.Imperative.Logic.HoareTemplate

/-! # The rules in weakest-precondition form

Each rule here has the shape `Triple (wp Q) [s] Q`: the postcondition is a parameter, the
precondition is a named predicate computed from it. Applied to a goal whose precondition is a
metavariable, `apply` fills that metavariable by unification, so a driver that walks a statement
list with these rules never writes a predicate itself. The named predicates (`wpSet`, `wpIte`, …)
are also what a verification-condition function would produce, which keeps the two drivers'
goals identical.

The glue the Core rules lack: `exists_pre` introduces a value the precondition fixes (the
value behind a typed input), `frame_const` carries a closed fact past a statement list, and
`vc_entry` splits a goal into the rule-driven part and one implication at the entry.

`Core.Logic.Hoare` has no rule for `cover`; it comes from the generic command rule and the
command semantics. The `while` rule takes the invariant as a predicate, left to the caller:
`Contract.lean` builds it from the program's `invariant` clauses.

A block, a branch or a loop body that declares variables drops them on exit. The rules
`block_wp`, `ite_wp` and `while_wp` ask for `PostWF`, which a driver discharges only when nothing
is declared. Their primed versions carry the projection in the postcondition instead (`wpProj`):
the verification conditions then read the store through `dropVars`, which the lifting handles
like an update, and no stability of a synthesized predicate is ever asked. -/

public section

namespace Strata.Hoare

open Core.Logic
open Core.Logic.Hoare (Triple)

variable (π : String → Option Core.Procedure) (params : Core.Logic.InitEnvWFParams)
variable {factory : Lambda.Factory Core.CoreLParams}

/-- Assertions over Core environments. -/
abbrev Pred := Imperative.Env Core.Expression → Prop

/-! ## Entry -/

/-- The precondition the rules synthesize is implied by the given one. -/
theorem vc_entry {P Pre Q : Pred} {ss : Core.Statements}
    (h : Triple π params P ss Q (factory := factory)) (himp : ∀ ρ, Pre ρ → P ρ) :
    Triple π params Pre ss Q (factory := factory) :=
  Core.Logic.Hoare.consequence π params h himp (fun _ h => h)

/-- A value the precondition fixes can be introduced before any rule runs. -/
theorem exists_pre {α : Sort _} {P : α → Pred} {ss : Core.Statements} {Q : Pred}
    (h : ∀ a, Triple π params (P a) ss Q (factory := factory)) :
    Triple π params (fun ρ => ∃ a, P a ρ) ss Q (factory := factory) := by
  intro ρ₀ hpre hinit
  obtain ⟨a, ha⟩ := hpre
  exact h a ρ₀ ha hinit

/-- A closed fact survives any statement list. -/
theorem frame_const {Pre Post : Pred} {ss : Core.Statements} (C : Prop)
    (h : Triple π params Pre ss Post (factory := factory)) :
    Triple π params (fun ρ => Pre ρ ∧ C) ss (fun ρ => Post ρ ∧ C) (factory := factory) := by
  by_cases hC : C
  · exact Core.Logic.Hoare.consequence π params h (fun _ hp => hp.1) (fun _ hp => ⟨hp, hC⟩)
  · exact Core.Logic.Hoare.consequence π params
      (Core.Logic.Hoare.false_pre π params ss (fun ρ => Post ρ ∧ C))
      (fun _ hp => hC hp.2) (fun _ hp => hp)

/-! ## Statements -/

/-- The empty statement list. -/
theorem nil_wp (Q : Pred) : Triple π params Q [] Q (factory := factory) :=
  nil π params Q

/-- Peel one statement off the front; `Mid` is left to unification. Stated for two or more
statements, so that a single unsupported statement stops a driver instead of looping. -/
theorem seq_cons {s s' : Core.Statement} {ss : Core.Statements} {Pre Mid Post : Pred}
    (h₁ : Triple π params Pre [s] Mid (factory := factory))
    (h₂ : Triple π params Mid (s' :: ss) Post (factory := factory))
    (hnoesc : Imperative.Block.exitsCoveredByBlocks
      (P := Core.Expression) (CmdT := Core.Command) [] [s]) :
    Triple π params Pre (s :: s' :: ss) Post (factory := factory) :=
  Core.Logic.Hoare.seq π params h₁ h₂ hnoesc

/-- An `exit` ends the statement list where it stands: the postcondition is asked at the `exit`,
and the statements after it are not run. The enclosing block catches it. -/
theorem exit_wp (Q : Pred) (l : String) (md : Imperative.MetaData Core.Expression)
    (ss : Core.Statements) :
    Triple π params Q (.exit l md :: ss) Q (factory := factory) :=
  Core.Logic.Hoare.exit_cons π params Q

/-- Weakest precondition of `x := e`, read off the premise of the `set` rule. -/
@[expose] def wpSet (Q : Pred) (x : Core.Expression.Ident) (e : Core.Expression.Expr) : Pred :=
  fun ρ => ∀ σ' v, Core.Expression.eval ρ.factory ρ.store e = some v →
    Imperative.UpdateState Core.Expression ρ.store x v σ' → Q { ρ with store := σ' }

theorem set_wp (Q : Pred) (x : Core.Expression.Ident) (e : Core.Expression.Expr)
    (md : Imperative.MetaData Core.Expression) :
    Triple π params (wpSet Q x e) [Core.Statement.set x e md] Q (factory := factory) :=
  Core.Logic.Hoare.set π params x e md (wpSet Q x e) Q
    (fun _ σ' v h hev hup => h σ' v hev hup)

/-- Weakest precondition of `var x : ty := e`. -/
@[expose] def wpInit (Q : Pred) (x : Core.Expression.Ident) (e : Core.Expression.Expr) : Pred :=
  fun ρ => ∀ σ' v, Core.Expression.eval ρ.factory ρ.store e = some v →
    Imperative.InitState Core.Expression ρ.store x v σ' → Q { ρ with store := σ' }

theorem init_wp (Q : Pred) (x : Core.Expression.Ident) (ty : Core.Expression.Ty)
    (e : Core.Expression.Expr) (md : Imperative.MetaData Core.Expression) :
    Triple π params (wpInit Q x e) [Core.Statement.init x ty (.det e) md] Q
      (factory := factory) :=
  Core.Logic.Hoare.init π params x ty e md (wpInit Q x e) Q
    (fun _ σ' v h hev hup => h σ' v hev hup)

/-- Weakest precondition of `if cond then … else …`, given those of the two branches. -/
@[expose] def wpIte (cond : Core.Expression.Expr) (T E : Pred) : Pred :=
  fun ρ =>
    (Core.Expression.eval ρ.factory ρ.store cond = some (Imperative.HasBool.ttVal ρ.factory) →
      T ρ) ∧
    (Core.Expression.eval ρ.factory ρ.store cond = some (Imperative.HasBool.ffVal ρ.factory) →
      E ρ)

theorem ite_wp {cond : Core.Expression.Expr} {tss ess : Core.Statements}
    {md : Imperative.MetaData Core.Expression} {T E Q : Pred}
    (ht : Triple π params T tss Q (factory := factory))
    (he : Triple π params E ess Q (factory := factory))
    (hwt : Imperative.Logic.Hoare.PostWF tss Q) (hwe : Imperative.Logic.Hoare.PostWF ess Q) :
    Triple π params (wpIte cond T E) [.ite (.det cond) tss ess md] Q (factory := factory) :=
  Core.Logic.Hoare.ite π params
    (Core.Logic.Hoare.consequence π params ht (fun _ h => h.1.1 h.2) (fun _ h => h))
    (Core.Logic.Hoare.consequence π params he (fun _ h => h.1.2 h.2) (fun _ h => h))
    hwt hwe

/-- A block: the precondition is the body's. -/
theorem block_wp {ss : Core.Statements} {l : String} {md : Imperative.MetaData Core.Expression}
    {P Q : Pred}
    (h : Triple π params P ss Q (factory := factory))
    (hwf : Imperative.Logic.Hoare.PostWF ss Q) :
    Triple π params P [.block l ss md] Q (factory := factory) :=
  Core.Logic.Hoare.block π params h hwf

/-! ## Declarations that go out of scope -/

/-- `Q` at the environment that leaves a block which declared the names `D`. -/
@[expose] def wpProj (D : List Core.Expression.Ident) (Q : Pred) : Pred :=
  fun ρ => Q { ρ with store := Imperative.dropVars D ρ.store }

theorem dropVars_idem (D : List Core.Expression.Ident) (σ : Core.CoreStore) :
    Imperative.dropVars D (Imperative.dropVars D σ) = Imperative.dropVars D σ := by
  funext x
  simp only [Imperative.dropVars]
  split <;> simp_all

/-- A projected postcondition is stable under the projection: dropping twice is dropping once. -/
theorem postWF_proj {ss : Core.Statements} {D : List Core.Expression.Ident}
    (hD : Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) ss true = D)
    (Q : Pred) : Imperative.Logic.Hoare.PostWF ss (wpProj D Q) := by
  intro ρ h
  simp only [wpProj, hD, dropVars_idem]
  exact h

/-- A block that declares `D`: the body ends in `Q` with `D` dropped. -/
theorem block_wp' {ss : Core.Statements} {l : String} {md : Imperative.MetaData Core.Expression}
    (D : List Core.Expression.Ident)
    (hD : Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) ss true = D)
    {P Q : Pred}
    (h : Triple π params P ss (wpProj D Q) (factory := factory)) :
    Triple π params P [.block l ss md] Q (factory := factory) := by
  subst hD
  exact block_proj π params h

/-- `if` with branches that declare `Dt` and `De`. -/
theorem ite_wp' {cond : Core.Expression.Expr} {tss ess : Core.Statements}
    {md : Imperative.MetaData Core.Expression}
    (Dt De : List Core.Expression.Ident)
    (hDt : Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) tss true = Dt)
    (hDe : Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) ess true = De)
    {T E Q : Pred}
    (ht : Triple π params T tss (wpProj Dt Q) (factory := factory))
    (he : Triple π params E ess (wpProj De Q) (factory := factory)) :
    Triple π params (wpIte cond T E) [.ite (.det cond) tss ess md] Q (factory := factory) := by
  subst hDt hDe
  exact ite_proj π params
    (Core.Logic.Hoare.consequence π params ht (fun _ h => h.1.1 h.2) (fun _ h => h))
    (Core.Logic.Hoare.consequence π params he (fun _ h => h.1.2 h.2) (fun _ h => h))

/-! ## Conditions

An `assert`, a loop invariant and an `ensures` clause are checked alike: the condition is
captured with the current environment and must hold in every world of `DenoteBasedInterp factory`.
Under a runtime factory over `factory`, that is evaluation to `true` (`holds_iff` in
`Contract.lean`). -/

/-- The condition a statement or clause captures at `ρ`. -/
@[expose] def condArg (ρ : Imperative.Env Core.Expression) (label : String)
    (e : Core.Expression.Expr) (md : Imperative.MetaData Core.Expression) :
    Imperative.EventArg Core.Expression :=
  { factory := ρ.factory, store := ρ.store, label := label, expr := e, metadata := md }

/-- The captured condition holds in every world. -/
@[expose] def ClauseHolds (factory : Lambda.Factory Core.CoreLParams)
    (c : Imperative.EventArg Core.Expression) : Prop :=
  ∀ world, (DenoteBasedInterp factory).holds world c

/-- Weakest precondition of `assert`: the condition holds, and the rest. -/
@[expose] def wpAssert (factory : Lambda.Factory Core.CoreLParams) (Q : Pred) (label : String)
    (e : Core.Expression.Expr) (md : Imperative.MetaData Core.Expression) : Pred :=
  fun ρ => ClauseHolds factory (condArg ρ label e md) ∧ Q ρ

theorem assert_wp (Q : Pred) (label : String) (e : Core.Expression.Expr)
    (md : Imperative.MetaData Core.Expression) :
    Triple π params (wpAssert factory Q label e md) [Core.Statement.assert label e md] Q
      (factory := factory) :=
  Core.Logic.Hoare.consequence π params
    (Core.Logic.Hoare.assert π params label e md (wpAssert factory Q label e md)
      (fun _ h world => h.1 world))
    (fun _ h => h) (fun _ h => h.2)

/-- Weakest precondition of `assume`: the rest, under the condition in some world. -/
@[expose] def wpAssume (factory : Lambda.Factory Core.CoreLParams) (Q : Pred) (label : String)
    (e : Core.Expression.Expr) (md : Imperative.MetaData Core.Expression) : Pred :=
  fun ρ => (∃ world, (DenoteBasedInterp factory).holds world (condArg ρ label e md)) → Q ρ

theorem assume_wp (Q : Pred) (label : String) (e : Core.Expression.Expr)
    (md : Imperative.MetaData Core.Expression) :
    Triple π params (wpAssume factory Q label e md) [Core.Statement.assume label e md] Q
      (factory := factory) :=
  Core.Logic.Hoare.assume π params label e md (wpAssume factory Q label e md) Q
    (fun _ h hw => h hw)

/-- Weakest precondition of `havoc x`: the rest, for every value of the stored type. -/
@[expose] def wpHavoc (Q : Pred) (x : Core.Expression.Ident) : Pred :=
  fun ρ => ∀ σ' v, Imperative.UpdateState Core.Expression ρ.store x v σ' →
    Imperative.HasVal.valueOfStoredTy (P := Core.Expression) ρ.factory ρ.store x v →
    Q { ρ with store := σ' }

theorem havoc_wp (Q : Pred) (x : Core.Expression.Ident) (md : Imperative.MetaData Core.Expression) :
    Triple π params (wpHavoc Q x) [Core.Statement.havoc x md] Q (factory := factory) :=
  Core.Logic.Hoare.havoc π params x md (wpHavoc Q x) Q
    (fun _ σ' v h hup hty => h σ' v hup hty)

/-- Weakest precondition of `var x : ty` without an initializer: the rest, for every value of
the type. -/
@[expose] def wpInitNondet (Q : Pred) (x : Core.Expression.Ident) (ty : Core.Expression.Ty) : Pred :=
  fun ρ => ∀ σ' v, Imperative.InitState Core.Expression ρ.store x v σ' →
    Imperative.HasVal.valueOfTy (P := Core.Expression) ρ.factory v ty →
    Q { ρ with store := σ' }

theorem init_nondet_wp (Q : Pred) (x : Core.Expression.Ident) (ty : Core.Expression.Ty)
    (md : Imperative.MetaData Core.Expression) :
    Triple π params (wpInitNondet Q x ty) [Core.Statement.init x ty .nondet md] Q
      (factory := factory) :=
  Core.Logic.Hoare.init_nondet π params x ty md (wpInitNondet Q x ty) Q
    (fun _ σ' v h hini hty => h σ' v hini hty)

/-! ## Loops -/

/-- `while` with the invariant `I`: the loop is entered with `I`, and leaves `Q` provided the
body re-establishes `I` from `I` and the guard (`step`) and `Q` follows from `I` and the
negated guard (`exit`). `B` is the precondition the rules synthesize for the body, so `step`
is the preservation obligation and `exit` the exit obligation. -/
theorem while_wp (I : Pred) {guard : Core.Expression.Expr} {measure : Option Core.Expression.Expr}
    {inv : List (String × Core.Expression.Expr)} {body : Core.Statements}
    {md : Imperative.MetaData Core.Expression} {B Q : Pred}
    (hbody : Triple π params B body I (factory := factory))
    (step : ∀ ρ, I ρ →
      Core.Expression.eval ρ.factory ρ.store guard = some (Imperative.HasBool.ttVal ρ.factory) →
      B ρ)
    (exit : ∀ ρ, I ρ →
      Core.Expression.eval ρ.factory ρ.store guard = some (Imperative.HasBool.ffVal ρ.factory) →
      Q ρ)
    (hcov : Imperative.Block.exitsCoveredByBlocks
      (P := Core.Expression) (CmdT := Core.Command) [] body)
    (hwf : Imperative.Logic.Hoare.PostWF body I) :
    Triple π params I [.loop (.det guard) measure inv body md] Q (factory := factory) :=
  Core.Logic.Hoare.consequence π params
    (Core.Logic.Hoare.while_rule π params
      (Core.Logic.Hoare.consequence π params hbody (fun ρ h => step ρ h.1 h.2) (fun _ h => h))
      hcov hwf)
    (fun _ h => h) (fun ρ h => exit ρ h.1 h.2)

/-- `while` whose body declares `D`: the invariant is read at the environment with `D` dropped,
which makes it stable by construction, so no `PostWF` is asked. -/
theorem while_wp' (I : Pred) {guard : Core.Expression.Expr} {measure : Option Core.Expression.Expr}
    {inv : List (String × Core.Expression.Expr)} {body : Core.Statements}
    {md : Imperative.MetaData Core.Expression} (D : List Core.Expression.Ident)
    (hD : Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) body true = D)
    {B Q : Pred}
    (hbody : Triple π params B body (wpProj D I) (factory := factory))
    (step : ∀ ρ, wpProj D I ρ →
      Core.Expression.eval ρ.factory ρ.store guard = some (Imperative.HasBool.ttVal ρ.factory) →
      B ρ)
    (exit : ∀ ρ, wpProj D I ρ →
      Core.Expression.eval ρ.factory ρ.store guard = some (Imperative.HasBool.ffVal ρ.factory) →
      Q ρ)
    (hcov : Imperative.Block.exitsCoveredByBlocks
      (P := Core.Expression) (CmdT := Core.Command) [] body) :
    Triple π params (wpProj D I) [.loop (.det guard) measure inv body md] Q
      (factory := factory) :=
  while_wp π params (wpProj D I) hbody step exit hcov (postWF_proj hD I)

/-! ## Framing a loop

`while_wp` knows nothing after the loop about a variable the body never assigns: its value is
whatever the invariant allows, and what was known about it at the entry is lost. The loop only
changes the variables its body writes, so the step and exit obligations can be stated at an
environment that agrees with the entry environment outside that write set, as the loop rule of
a verification-condition generator does. `while_wp_frame` is that rule: its precondition is the
invariant at the entry together with the two obligations, each quantified over the environments
that agree with the entry one outside `M`. -/

/-- `σ` agrees with `σ₀` on every variable outside `M`. -/
@[expose] def agreeExcept (M : List Core.Expression.Ident) (σ σ₀ : Core.CoreStore) : Prop :=
  ∀ x, x ∉ M → σ x = σ₀ x

theorem agreeExcept_refl (M : List Core.Expression.Ident) (σ : Core.CoreStore) :
    agreeExcept M σ σ := fun _ _ => rfl

theorem agreeExcept_symm {M : List Core.Expression.Ident} {σ σ' : Core.CoreStore}
    (h : agreeExcept M σ σ') : agreeExcept M σ' σ :=
  fun x hx => (h x hx).symm

theorem agreeExcept_trans {M : List Core.Expression.Ident} {σ₂ σ₁ σ₀ : Core.CoreStore}
    (h₂ : agreeExcept M σ₂ σ₁) (h₁ : agreeExcept M σ₁ σ₀) : agreeExcept M σ₂ σ₀ :=
  fun x hx => (h₂ x hx).trans (h₁ x hx)

/-- Agreement outside a smaller set is agreement outside a larger one. -/
theorem agreeExcept_mono {M' M : List Core.Expression.Ident} {σ σ' : Core.CoreStore}
    (h : agreeExcept M' σ σ') (hsub : ∀ x, x ∈ M' → x ∈ M) : agreeExcept M σ σ' :=
  fun x hx => h x (fun h' => hx (hsub x h'))

/-- Dropping names inside `M` changes nothing outside it. -/
theorem agreeExcept_dropVars {M D : List Core.Expression.Ident} (hDM : ∀ x, x ∈ D → x ∈ M)
    (σ : Core.CoreStore) : agreeExcept M (Imperative.dropVars D σ) σ := by
  intro x hx
  have hxD : x ∉ D := fun h => hx (hDM x h)
  simp [Imperative.dropVars, hxD]

/-- The step obligation at the entry environment `ρ₀`: the body's precondition `B ρ₀.store`
holds at every environment that agrees with `ρ₀` outside `M` and satisfies the invariant and
the guard. -/
@[expose] def stepObligation (M : List Core.Expression.Ident) (I : Pred)
    (guard : Core.Expression.Expr) (B : Core.CoreStore → Pred) : Pred :=
  fun ρ₀ => ∀ ρ, agreeExcept M ρ.store ρ₀.store → I ρ →
    Core.Expression.eval ρ.factory ρ.store guard = some (Imperative.HasBool.ttVal ρ.factory) →
    B ρ₀.store ρ

/-- The exit obligation at the entry environment `ρ₀`: `Q` holds at every environment that
agrees with `ρ₀` outside `M` and satisfies the invariant and the negated guard. -/
@[expose] def exitObligation (M : List Core.Expression.Ident) (I : Pred)
    (guard : Core.Expression.Expr) (Q : Pred) : Pred :=
  fun ρ₀ => ∀ ρ, agreeExcept M ρ.store ρ₀.store → I ρ →
    Core.Expression.eval ρ.factory ρ.store guard = some (Imperative.HasBool.ffVal ρ.factory) →
    Q ρ

/-- Weakest precondition of a loop whose body declares `D` and writes at most `M`: the
invariant at the entry, and the two obligations at the entry. -/
@[expose] def wpLoop (D M : List Core.Expression.Ident) (I : Pred) (guard : Core.Expression.Expr)
    (B : Core.CoreStore → Pred) (Q : Pred) : Pred :=
  fun ρ₀ => wpProj D I ρ₀ ∧ stepObligation M (wpProj D I) guard B ρ₀ ∧
    exitObligation M (wpProj D I) guard Q ρ₀

/-- The framed `while` rule. The body is verified once for every entry store `σ₀`, against the
invariant together with agreement with `σ₀` outside `M`; the soundness of the frame is what the
body's verification condition proves, so `M` need only contain the names the body declares. -/
theorem while_wp_frame (I : Pred) {guard : Core.Expression.Expr}
    {measure : Option Core.Expression.Expr} {inv : List (String × Core.Expression.Expr)}
    {body : Core.Statements} {md : Imperative.MetaData Core.Expression}
    (D M : List Core.Expression.Ident)
    (hD : Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) body true = D)
    (hDM : ∀ x, x ∈ D → x ∈ M)
    {B : Core.CoreStore → Pred} {Q : Pred}
    (hbody : ∀ σ₀, Triple π params (B σ₀) body
      (wpProj D (fun ρ => I ρ ∧ agreeExcept M ρ.store σ₀)) (factory := factory))
    (hcov : Imperative.Block.exitsCoveredByBlocks
      (P := Core.Expression) (CmdT := Core.Command) [] body) :
    Triple π params (wpLoop D M I guard B Q) [.loop (.det guard) measure inv body md] Q
      (factory := factory) := by
  intro ρ₀ hpre hinit
  obtain ⟨hI, hstep, hexit⟩ := hpre
  have hJ : ∀ ρ : Imperative.Env Core.Expression,
      wpProj D (fun ρ => I ρ ∧ agreeExcept M ρ.store ρ₀.store) ρ →
      wpProj D I ρ ∧ agreeExcept M ρ.store ρ₀.store := by
    intro ρ h
    obtain ⟨h₁, h₂⟩ := h
    exact ⟨h₁, agreeExcept_trans (agreeExcept_symm (agreeExcept_dropVars hDM ρ.store)) h₂⟩
  have h := while_wp' (factory := factory) (measure := measure) (inv := inv) (md := md) π params
    (fun ρ => I ρ ∧ agreeExcept M ρ.store ρ₀.store) D hD (hbody ρ₀.store)
    (fun ρ hρ hg => hstep ρ (hJ ρ hρ).2 (hJ ρ hρ).1 hg)
    (fun ρ hρ hg => hexit ρ (hJ ρ hρ).2 (hJ ρ hρ).1 hg) hcov
  exact h ρ₀ (And.intro hI (agreeExcept_dropVars hDM ρ₀.store)) hinit

/-! ## Nondeterministic branches and loops, and `cover`

`if (*)` requires both branches, `while (*)` is the framed loop rule with nothing learned from
a guard, and `cover` is a skip: its event is never an obligation of a triple. -/

/-- Weakest precondition of `if (*)`: both branches'. -/
@[expose] def wpIteNondet (T E : Pred) : Pred := fun ρ => T ρ ∧ E ρ

theorem ite_nondet_wp' {tss ess : Core.Statements} {md : Imperative.MetaData Core.Expression}
    (Dt De : List Core.Expression.Ident)
    (hDt : Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) tss true = Dt)
    (hDe : Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) ess true = De)
    {T E Q : Pred}
    (ht : Triple π params T tss (wpProj Dt Q) (factory := factory))
    (he : Triple π params E ess (wpProj De Q) (factory := factory)) :
    Triple π params (wpIteNondet T E) [.ite .nondet tss ess md] Q (factory := factory) := by
  subst hDt hDe
  exact ite_nondet_proj π params
    (Core.Logic.Hoare.consequence π params ht (fun _ h => h.1) (fun _ h => h))
    (Core.Logic.Hoare.consequence π params he (fun _ h => h.2) (fun _ h => h))

theorem cover_wp (Q : Pred) (label : String) (e : Core.Expression.Expr)
    (md : Imperative.MetaData Core.Expression) :
    Triple π params Q [Core.Statement.cover label e md] Q (factory := factory) := by
  refine Core.Logic.Hoare.cmd π params _ Q Q (fun ρ₀ σ' emitted hpre _ hstep => ?_)
  cases hstep with
  | cmd_sem hbase =>
    cases hbase with
    | eval_cover => exact ⟨trivial, fun _ => hpre⟩

/-- The step obligation of `while (*)`: no guard. -/
@[expose] def stepObligationN (M : List Core.Expression.Ident) (I : Pred)
    (B : Core.CoreStore → Pred) : Pred :=
  fun ρ₀ => ∀ ρ, agreeExcept M ρ.store ρ₀.store → I ρ → B ρ₀.store ρ

/-- The exit obligation of `while (*)`: no guard. -/
@[expose] def exitObligationN (M : List Core.Expression.Ident) (I : Pred) (Q : Pred) : Pred :=
  fun ρ₀ => ∀ ρ, agreeExcept M ρ.store ρ₀.store → I ρ → Q ρ

/-- Weakest precondition of a framed `while (*)`. -/
@[expose] def wpLoopN (D M : List Core.Expression.Ident) (I : Pred)
    (B : Core.CoreStore → Pred) (Q : Pred) : Pred :=
  fun ρ₀ => wpProj D I ρ₀ ∧ stepObligationN M (wpProj D I) B ρ₀ ∧
    exitObligationN M (wpProj D I) Q ρ₀

theorem while_nondet_wp (I : Pred) {measure : Option Core.Expression.Expr}
    {inv : List (String × Core.Expression.Expr)} {body : Core.Statements}
    {md : Imperative.MetaData Core.Expression} {B Q : Pred}
    (hbody : Triple π params B body I (factory := factory))
    (step : ∀ ρ, I ρ → B ρ) (exit : ∀ ρ, I ρ → Q ρ)
    (hcov : Imperative.Block.exitsCoveredByBlocks
      (P := Core.Expression) (CmdT := Core.Command) [] body)
    (hwf : Imperative.Logic.Hoare.PostWF body I) :
    Triple π params I [.loop .nondet measure inv body md] Q (factory := factory) :=
  Core.Logic.Hoare.consequence π params
    (while_nondet π params
      (Core.Logic.Hoare.consequence π params hbody step (fun _ h => h)) hcov hwf)
    (fun _ h => h) exit

theorem while_nondet_wp_frame (I : Pred) {measure : Option Core.Expression.Expr}
    {inv : List (String × Core.Expression.Expr)} {body : Core.Statements}
    {md : Imperative.MetaData Core.Expression} (D M : List Core.Expression.Ident)
    (hD : Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) body true = D)
    (hDM : ∀ x, x ∈ D → x ∈ M)
    {B : Core.CoreStore → Pred} {Q : Pred}
    (hbody : ∀ σ₀, Triple π params (B σ₀) body
      (wpProj D (fun ρ => I ρ ∧ agreeExcept M ρ.store σ₀)) (factory := factory))
    (hcov : Imperative.Block.exitsCoveredByBlocks
      (P := Core.Expression) (CmdT := Core.Command) [] body) :
    Triple π params (wpLoopN D M I B Q) [.loop .nondet measure inv body md] Q
      (factory := factory) := by
  intro ρ₀ hpre hinit
  obtain ⟨hI, hstep, hexit⟩ := hpre
  have hJ : ∀ ρ : Imperative.Env Core.Expression,
      wpProj D (fun ρ => I ρ ∧ agreeExcept M ρ.store ρ₀.store) ρ →
      wpProj D I ρ ∧ agreeExcept M ρ.store ρ₀.store := by
    intro ρ h
    obtain ⟨h₁, h₂⟩ := h
    exact ⟨h₁, agreeExcept_trans (agreeExcept_symm (agreeExcept_dropVars hDM ρ.store)) h₂⟩
  have h := while_nondet_wp (factory := factory) (measure := measure) (inv := inv) (md := md)
    π params
    (wpProj D (fun ρ => I ρ ∧ agreeExcept M ρ.store ρ₀.store)) (hbody ρ₀.store)
    (fun ρ hρ => hstep ρ (hJ ρ hρ).2 (hJ ρ hρ).1)
    (fun ρ hρ => hexit ρ (hJ ρ hρ).2 (hJ ρ hρ).1) hcov (postWF_proj hD _)
  exact h ρ₀ (And.intro hI (agreeExcept_dropVars hDM ρ₀.store)) hinit

end Strata.Hoare

end -- public section
