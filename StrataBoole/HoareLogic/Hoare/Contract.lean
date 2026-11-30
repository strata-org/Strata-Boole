/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.HoareLogic.Hoare.WP
public import StrataBoole.HoareLogic.Hoare.Lift.Eval
public import StrataBoole.HoareLogic.Hoare.Lift.Denote
public import Strata.Languages.Core.Logic.ContractToHoareTripleProps
public import Strata.Languages.Core.ProgramProps

/-! # From a procedure's contract to the rules and back

`Procedure.contractTriple` is the statement a user proves. Its entry,
`Procedure.contractTriple_of_core_typed`, asks for one triple from `contractPre` to `contractPost`
around the procedure body wrapped in a block, with conditions read over the factory visible at
the procedure. The lemmas here read both ends:

* `contract_intro` states that triple from `entryPre`: the contract's precondition, the axioms
  declared before the procedure, a store that holds values of the runtime factory, and the
  runtime factory itself as a variable `F`, which no statement changes and which resolves the
  built-in names as `Core.Factory` does (`overCore_of_entry`);
* `entryPre` then gives a typed binding for every input (`inputs_typed`) and every output
  (`output_typed`), and the `requires` clauses (`requires_eval`);
* `contractPost` is one `checkAsPredicate` per non-free `ensures` (`contractPost_intro`).

Conditions go through `holds_iff`, the reading of `DenoteBasedInterp` under a runtime factory
over the ambient one: a condition holds exactly when it evaluates to `true`. `clause_intro` and
`clause_eval` are that reading for any captured condition: a contract clause, an `assert`, a
loop invariant.

`loopInv` is the invariant `while_wp_frame` is given: besides the program's `invariant` clauses
it carries what the rules after the loop rely on and the loop rule would otherwise forget, the
runtime factory and the typed bindings of the variables the loop writes. -/

public section

namespace Strata.Hoare

open Core.Logic Core.Logic.Hoare

variable {factory : Lambda.Factory Core.CoreLParams}

/-! ## Entry -/

/-- What the rules know at the entry of the procedure `procName` of `p`: the contract's
precondition over the factory visible at the procedure, the axioms declared before it, a store
that holds values of the runtime factory, and the runtime factory, named `F`. -/
@[expose] def entryPre (p : Core.Program) (procName : String) (proc : Core.Procedure)
    (F : Core.Expression.Factory) : Pred :=
  fun ρ => Procedure.contractPre (p.factoryBeforeProcedure procName) proc ρ ∧
    Core.Specification.AxiomsBeforeProcedureDecl procName p ρ ∧
    Imperative.WellFormedStore ρ.store ρ.factory ∧ ρ.factory = F

/-- A contract from the triple the rules prove, from `entryPre` at every runtime factory.
Every admitted entry has a store of values of its runtime factory (`of_storeWF_pre`), and the
runtime factory may be fixed because the triple quantifies over the entries
(`of_forall_entryFactory`). -/
theorem contract_intro (p : Core.Program) (params : InitEnvWFParams) (procName : String)
    (proc : Core.Procedure) (bss : Core.Statements) {opq : Bool}
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .structured bss opq)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (h : ∀ F : Core.Expression.Factory, Triple p.findProcByString? params
      (entryPre p procName proc F) [Imperative.Stmt.block "" bss #[]]
      (Procedure.contractPost (p.factoryBeforeProcedure procName) proc)
      (factory := p.factoryBeforeProcedure procName))
    (hmono : proc.header.typeArgs = [] := by first | rfl | decide) :
    Procedure.contractTriple p params procName := by
  refine Procedure.contractTriple_of_core_typed_axioms p params procName proc bss hproc hbody
    hchecksTyped ?_ hmono
  refine Core.Logic.Hoare.of_storeWF_pre _ params
    (Core.Logic.Hoare.of_forall_entryFactory _ params fun F => ?_)
  exact Core.Logic.Hoare.consequence _ params (h F)
    (fun _ hρ => ⟨hρ.1.1.1, hρ.1.1.2, hρ.1.2, hρ.2⟩) (fun _ h => h)

/-- The runtime factory of an entry is over `Core.Factory`. -/
theorem overCore_of_entry {p : Core.Program} {procName : String}
    {F : Lambda.Factory Core.CoreLParams} (hfac : F = p.factoryBeforeProcedure procName) :
    Eval.OverCore F :=
  Eval.OverCore.of_eq hfac (Eval.OverCore.factoryBeforeProcedure p procName)

/-! ## Reading conditions -/

/-- Under a runtime factory over `factory`, a condition holds in a world exactly when it
evaluates to `true`. -/
theorem holds_iff (world : DenoteValuation factory) (c : Imperative.EventArg Core.Expression)
    (hfac : c.factory.factory = factory) :
    (DenoteBasedInterp factory).holds world c ↔
      Core.Expression.eval c.factory c.store c.expr =
        some (Imperative.HasBool.ttVal c.factory) := by
  simp only [DenoteBasedInterp, hfac, true_and, ne_eq, not_true_eq_false, false_and, or_false]

/-- A captured condition holds in every world once it evaluates to `true`. -/
theorem clause_intro {c : Imperative.EventArg Core.Expression}
    (hfac : c.factory.factory = factory)
    (h : Core.Expression.eval c.factory c.store c.expr =
      some (Imperative.HasBool.ttVal c.factory)) :
    ClauseHolds factory c :=
  fun world => (holds_iff world c hfac).mpr h

/-- A captured condition that holds evaluates to `true`. -/
theorem clause_eval {c : Imperative.EventArg Core.Expression}
    (h : ClauseHolds factory c) (hfac : c.factory.factory = factory) :
    Core.Expression.eval c.factory c.store c.expr =
      some (Imperative.HasBool.ttVal c.factory) :=
  (holds_iff ⟨fun _ => False⟩ c hfac).mp (h _)

/-- The event argument a contract clause is checked as. -/
abbrev clauseArg (ρ : Imperative.Env Core.Expression) (label : Core.CoreLabel)
    (check : Core.Procedure.Check) : Imperative.EventArg Core.Expression :=
  { factory := ρ.factory, store := ρ.store, label := label, expr := check.expr, metadata := check.md }

/-! ## Typed bindings -/

/-- The variables of `Γ` are bound to values of the runtime factory, of their types. -/
@[expose] def typedVars (Γ : List (Core.Expression.Ident × Lambda.LMonoTy)) : Pred :=
  fun ρ => ∀ id ty, (id, ty) ∈ Γ →
    ∃ v, ρ.store id = some v ∧ v.tc = ρ.factory.model.tcInterp ∧ Procedure.valueHasType ty v

/-- A typed integer binding, with the integer in place of the bound value. -/
theorem typed_int_of {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident}
    (h : ∃ v, σ x = some v ∧ v.tc = f.model.tcInterp ∧
      Procedure.valueHasType (.tcons "int" []) v) :
    ∃ a : Int, σ x = some (Eval.intVal f a) := by
  obtain ⟨v, hv, htc, hty⟩ := h
  obtain ⟨a, rfl⟩ := Eval.value_int htc hty
  exact ⟨a, hv⟩

/-- A typed Boolean binding, with the Boolean in place of the bound value. -/
theorem typed_bool_of {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident}
    (h : ∃ v, σ x = some v ∧ v.tc = f.model.tcInterp ∧
      Procedure.valueHasType (.tcons "bool" []) v) :
    ∃ p : Bool, σ x = some (Eval.boolVal f p) := by
  obtain ⟨v, hv, htc, hty⟩ := h
  obtain ⟨p, rfl⟩ := Eval.value_bool htc hty
  exact ⟨p, hv⟩

/-- A typed binding at any type, with the value of that type in place of the bound value. -/
theorem typed_sort_of {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {T : Lambda.LMonoTy}
    (h : ∃ v, σ x = some v ∧ v.tc = f.model.tcInterp ∧ Procedure.valueHasType T v) :
    ∃ a : Lambda.TyDenote f.model.tcInterp f.tyVarVal T, σ x = some (Eval.sortVal f T a) := by
  obtain ⟨v, hv, htc, hty⟩ := h
  obtain ⟨a, rfl⟩ := Eval.value_sort htc hty
  exact ⟨a, hv⟩

/-- The converse of `typed_sort_of`, for a type that names its own sort. -/
theorem typed_of_sort {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {T : Lambda.LMonoTy}
    {a : Lambda.TyDenote f.model.tcInterp f.tyVarVal T} (h : σ x = some (Eval.sortVal f T a))
    (hT : (T.substTyVars f.tyVarVal).toMonoTy = T) :
    ∃ v, σ x = some v ∧ v.tc = f.model.tcInterp ∧ Procedure.valueHasType T v :=
  ⟨_, h, rfl, hT⟩

/-- The converse of `typed_int_of`: an integer of the factory is a typed binding. -/
theorem typed_of_int {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {a : Int} (h : σ x = some (Eval.intVal f a)) :
    ∃ v, σ x = some v ∧ v.tc = f.model.tcInterp ∧
      Procedure.valueHasType (.tcons "int" []) v :=
  ⟨_, h, rfl, rfl⟩

theorem typed_of_bool {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {p : Bool} (h : σ x = some (Eval.boolVal f p)) :
    ∃ v, σ x = some v ∧ v.tc = f.model.tcInterp ∧
      Procedure.valueHasType (.tcons "bool" []) v :=
  ⟨_, h, rfl, rfl⟩

/-- A value of a declared type `int` is an integer of the factory: what a `var x : int`
without an initializer binds. -/
theorem valueOfTy_int {f : Core.Expression.Factory} {v : Core.Expression.Val}
    {ty : Core.Expression.Ty} (hty : ty.toMonoType? = some (.tcons "int" []))
    (h : Imperative.HasVal.valueOfTy (P := Core.Expression) f v ty) :
    ∃ a : Int, v = Eval.intVal f a := by
  obtain ⟨htc, hs⟩ := h
  rw [hty] at hs
  exact Eval.value_int htc (Option.some.inj hs).symm

theorem valueOfTy_bool {f : Core.Expression.Factory} {v : Core.Expression.Val}
    {ty : Core.Expression.Ty} (hty : ty.toMonoType? = some (.tcons "bool" []))
    (h : Imperative.HasVal.valueOfTy (P := Core.Expression) f v ty) :
    ∃ p : Bool, v = Eval.boolVal f p := by
  obtain ⟨htc, hs⟩ := h
  rw [hty] at hs
  exact Eval.value_bool htc (Option.some.inj hs).symm

/-- A value of a declared type is a value of that type in the model: what a `var` of a type
other than `int` and `bool` binds without an initializer. -/
theorem valueOfTy_sort {f : Core.Expression.Factory} {v : Core.Expression.Val}
    {ty : Core.Expression.Ty} {T : Lambda.LMonoTy} (hty : ty.toMonoType? = some T)
    (h : Imperative.HasVal.valueOfTy (P := Core.Expression) f v ty) :
    ∃ a : Lambda.TyDenote f.model.tcInterp f.tyVarVal T, v = Eval.sortVal f T a := by
  obtain ⟨htc, hs⟩ := h
  rw [hty] at hs
  exact Eval.value_sort htc (Option.some.inj hs).symm

/-- A value of the type of a stored value of the type `T` is a value of `T`: what `havoc`
assigns to a variable of a type other than `int` and `bool`. -/
theorem valueOfStoredTy_sort {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {v : Core.Expression.Val} {T : Lambda.LMonoTy}
    {a : Lambda.TyDenote f.model.tcInterp f.tyVarVal T} (hx : σ x = some (Eval.sortVal f T a))
    (h : Imperative.HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) :
    ∃ b : Lambda.TyDenote f.model.tcInterp f.tyVarVal T, v = Eval.sortVal f T b := by
  obtain ⟨prev, ty, hprev, ⟨-, hp⟩, htc, hs⟩ := h
  rw [hx] at hprev
  obtain rfl := Option.some.inj hprev
  have hsort : v.sort.toMonoTy = (T.substTyVars f.tyVarVal).toMonoTy :=
    Option.some.inj (hs.symm.trans hp)
  have hv : v.sort = T.substTyVars f.tyVarVal := Lambda.LSort.toMonoTy_injective hsort
  obtain ⟨tc, s, val⟩ := v
  obtain rfl : tc = f.model.tcInterp := htc
  obtain rfl : s = T.substTyVars f.tyVarVal := hv
  exact ⟨val, rfl⟩

/-- A value of the type of a stored integer is an integer of the factory: what `havoc` assigns
to an integer variable. -/
theorem valueOfStoredTy_int {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {v : Core.Expression.Val} {a : Int}
    (hx : σ x = some (Eval.intVal f a))
    (h : Imperative.HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) :
    ∃ b : Int, v = Eval.intVal f b := by
  obtain ⟨prev, ty, hprev, ⟨-, hp⟩, htc, hs⟩ := h
  rw [hx] at hprev
  obtain rfl := Option.some.inj hprev
  exact Eval.value_int htc (Option.some.inj (hs.symm.trans hp))

theorem valueOfStoredTy_bool {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {v : Core.Expression.Val} {p : Bool}
    (hx : σ x = some (Eval.boolVal f p))
    (h : Imperative.HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) :
    ∃ q : Bool, v = Eval.boolVal f q := by
  obtain ⟨prev, ty, hprev, ⟨-, hp⟩, htc, hs⟩ := h
  rw [hx] at hprev
  obtain rfl := Option.some.inj hprev
  exact Eval.value_bool htc (Option.some.inj (hs.symm.trans hp))

/-- Quantification over the members of a signature, one binding at a time. -/
theorem forall_mem_cons_pair {α β : Type _} {P : α → β → Prop} {x : α} {τ : β}
    {rest : List (α × β)} :
    (∀ id ty, (id, ty) ∈ (x, τ) :: rest → P id ty) ↔
      P x τ ∧ ∀ id ty, (id, ty) ∈ rest → P id ty := by
  constructor
  · intro h
    exact ⟨h x τ (List.mem_cons_self ..), fun id ty hm => h id ty (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨hx, hrest⟩ id ty hm
    rcases List.mem_cons.mp hm with heq | hm
    · cases heq
      exact hx
    · exact hrest id ty hm

theorem forall_mem_nil_pair {α β : Type _} {P : α → β → Prop} :
    (∀ id ty, (id, ty) ∈ ([] : List (α × β)) → P id ty) ↔ True := by
  simp

/-- Quantification over the members of a list, one element at a time. -/
theorem forall_mem_cons_elem {α : Type _} {P : α → Prop} {x : α} {rest : List α} :
    (∀ a ∈ x :: rest, P a) ↔ P x ∧ ∀ a ∈ rest, P a := by
  constructor
  · intro h
    exact ⟨h x (List.mem_cons_self ..), fun a hm => h a (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨hx, hrest⟩ a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hx
    · exact hrest a hm

theorem forall_mem_nil_elem {α : Type _} {P : α → Prop} :
    (∀ a ∈ ([] : List α), P a) ↔ True := by
  simp

/-! ## The precondition -/

/-- The inputs of a procedure are typed bindings of a well-formed entry store. -/
theorem inputs_typed {proc : Core.Procedure} {ρ : Imperative.Env Core.Expression}
    (hwf : Imperative.WellFormedStore ρ.store ρ.factory)
    (hin : Procedure.inputAsPredicate proc ρ) : typedVars proc.header.inputs.toList ρ := by
  intro id ty hmem
  obtain ⟨v, hv, hty⟩ := hin id ty hmem
  exact ⟨v, hv, hwf id v hv, hty⟩

/-- An output of a procedure is a typed binding of a well-formed entry store. -/
theorem output_typed {proc : Core.Procedure} {ρ : Imperative.Env Core.Expression}
    (hwf : Imperative.WellFormedStore ρ.store ρ.factory)
    (hout : Procedure.outputAsPredicate proc ρ)
    {id : Core.Expression.Ident} {ty : Lambda.LMonoTy}
    (hmem : (id, ty) ∈ proc.header.outputs.toList) :
    ∃ v, ρ.store id = some v ∧ v.tc = ρ.factory.model.tcInterp ∧ Procedure.valueHasType ty v := by
  obtain ⟨v, hv, hty⟩ := hout id ty hmem
  exact ⟨v, hv, hwf id v hv, hty⟩

/-- A `requires` clause evaluates to `true` at the entry. -/
theorem requires_eval {proc : Core.Procedure} {ρ : Imperative.Env Core.Expression}
    (hpre : Procedure.preAsPredicate factory proc ρ) (hfac : ρ.factory.factory = factory)
    {label : Core.CoreLabel} {check : Core.Procedure.Check}
    (hmem : (label, check) ∈ proc.spec.preconditions.toList) :
    Core.Expression.eval ρ.factory ρ.store check.expr =
      some (Imperative.HasBool.ttVal ρ.factory) :=
  clause_eval (c := clauseArg ρ label check) (hpre label check hmem) hfac

/-! ## Reading a store through a frame

A loop obligation knows the store it runs on agrees with the entry store outside the body's
write set `M`. A statement of the body preserves that agreement, and a variable outside `M`
is read at the entry store. -/

theorem agreeExcept_update {M : List Core.Expression.Ident} {σ σ' : Core.CoreStore}
    {y : Core.Expression.Ident} {v : Core.Expression.Val}
    (hup : Imperative.UpdateState Core.Expression σ y v σ') (hy : y ∈ M) :
    agreeExcept M σ' σ :=
  fun _ hx => Eval.UpdateState.at_other hup (fun h => hx (h ▸ hy))

theorem agreeExcept_init {M : List Core.Expression.Ident} {σ σ' : Core.CoreStore}
    {y : Core.Expression.Ident} {v : Core.Expression.Val}
    (hini : Imperative.InitState Core.Expression σ y v σ') (hy : y ∈ M) :
    agreeExcept M σ' σ :=
  fun _ hx => Eval.InitState.at_other hini (fun h => hx (h ▸ hy))

theorem agreeExcept_read {M : List Core.Expression.Ident} {σ σ₀ : Core.CoreStore}
    {x : Core.Expression.Ident} (h : agreeExcept M σ σ₀) (hx : x ∉ M) : σ x = σ₀ x :=
  h x hx

/-! ## Loop invariants -/

/-- The invariant of a loop: the runtime factory is `F`, the variables of `Γ` are typed, and
each `invariant` clause holds in every world. -/
@[expose] def loopInv (F : Core.Expression.Factory)
    (Γ : List (Core.Expression.Ident × Lambda.LMonoTy))
    (inv : List (String × Core.Expression.Expr)) : Pred :=
  fun ρ => ρ.factory = F ∧ typedVars Γ ρ ∧
    ∀ lc ∈ inv, ClauseHolds F.factory (condArg ρ lc.1 lc.2 #[])

theorem loopInv_intro {F : Core.Expression.Factory}
    {Γ : List (Core.Expression.Ident × Lambda.LMonoTy)}
    {inv : List (String × Core.Expression.Expr)} {ρ : Imperative.Env Core.Expression}
    (hF : ρ.factory = F) (hΓ : typedVars Γ ρ)
    (hinv : ∀ lc ∈ inv, ClauseHolds F.factory (condArg ρ lc.1 lc.2 #[])) :
    loopInv F Γ inv ρ :=
  ⟨hF, hΓ, hinv⟩

/-! ## The postcondition -/

/-- `contractPost` clause by clause, over the list of `ensures`. -/
theorem contractPost_intro {proc : Core.Procedure} {ρ : Imperative.Env Core.Expression}
    (h : ∀ lc ∈ proc.spec.postconditions.toList,
      lc.2.attr = Core.Procedure.CheckAttr.Default →
      ClauseHolds factory (clauseArg ρ lc.1 lc.2)) :
    Procedure.contractPost factory proc ρ := by
  intro label check hmem hattr
  exact h (label, check) hmem hattr

end Strata.Hoare

end -- public section
