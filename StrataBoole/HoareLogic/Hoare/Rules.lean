/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.Hoare
public import Strata.Languages.Core.Logic.LangDefProps
public import StrataBoole.HoareLogic.Hoare.Proj

/-! # Core Hoare rules beyond `Core.Logic.Hoare`

`Procedure.contractTriple` states a contract as a `Core.Logic.Hoare.Triple`, the judgement the
rules of `Core.Logic.Hoare` are about, so those rules apply to a contract as they are. This file
adds the rules they do not cover, for the same judgement:

* `nil`, the empty statement list;
* `block_proj` and `ite_proj`, the block rules of `StrataBoole/HoareLogic/Hoare/Proj.lean` that
  carry the store projection in the postcondition instead of asking for `PostWF`;
* `ite_nondet_proj` and `while_nondet`, for a nondeterministic guard. -/

public section

namespace Strata.Hoare

open Core.Logic
open Core.Logic.Hoare (Triple)

variable (π : String → Option Core.Procedure) (params : Core.Logic.InitEnvWFParams)
variable {factory : Lambda.Factory Core.CoreLParams}

/-! ## Structural rules -/

/-- The empty statement list leaves the environment alone. -/
theorem nil (Pre : Imperative.Env Core.Expression → Prop) :
    Triple π params Pre [] Pre (factory := factory) :=
  Imperative.Logic.Hoare.skip_block (Core.EvalCommandE π) Core.Logic.BlockInitEnvWF params Pre

/-- `block` with the projection in the body's postcondition: `Post` is checked at the environment
with the body's declarations dropped, which is the one leaving the block. -/
theorem block_proj {ss : Core.Statements} {l : String} {md : Imperative.MetaData Core.Expression}
    {Pre Post : Imperative.Env Core.Expression → Prop}
    (h : Triple π params Pre ss
      (Proj.projected (Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) ss true)
        Post) (factory := factory)) :
    Triple π params Pre [.block l ss md] Post (factory := factory) :=
  Imperative.Logic.Hoare.singleton (Core.EvalCommandE π)
    Core.Logic.InitEnvWF Core.Logic.BlockInitEnvWF params params
    (fun _ hb => blockInitEnvWF_singleton hb)
    (Proj.block_proj (Core.EvalCommandE π)
      Core.Logic.InitEnvWF Core.Logic.BlockInitEnvWF params params
      (fun he hn hnd => Core.evalCommandE_preserves_none_of_not_def π he hn hnd)
      (fun _ hb => blockInitEnvWF_of_block hb)
      (fun _ hb => blockInitEnvWF_bodyDefsUndefined (blockInitEnvWF_of_block hb))
      h)

/-- `ite` with the projection in each branch's postcondition. -/
theorem ite_proj {cond : Core.Expression.Expr} {tss ess : Core.Statements}
    {md : Imperative.MetaData Core.Expression}
    {Pre Post : Imperative.Env Core.Expression → Prop}
    (ht : Triple π params
      (fun ρ => Pre ρ ∧
        Core.Expression.eval ρ.factory ρ.store cond = some (Imperative.HasBool.ttVal ρ.factory))
      tss (Proj.projected
        (Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) tss true) Post)
      (factory := factory))
    (he : Triple π params
      (fun ρ => Pre ρ ∧
        Core.Expression.eval ρ.factory ρ.store cond = some (Imperative.HasBool.ffVal ρ.factory))
      ess (Proj.projected
        (Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) ess true) Post)
      (factory := factory)) :
    Triple π params Pre [.ite (.det cond) tss ess md] Post (factory := factory) :=
  Imperative.Logic.Hoare.singleton (Core.EvalCommandE π)
    Core.Logic.InitEnvWF Core.Logic.BlockInitEnvWF params params
    (fun _ hb => blockInitEnvWF_singleton hb)
    (Proj.ite_proj (Core.EvalCommandE π)
      Core.Logic.InitEnvWF Core.Logic.BlockInitEnvWF params params
      (fun he hn hnd => Core.evalCommandE_preserves_none_of_not_def π he hn hnd)
      (fun _ hb => blockInitEnvWF_of_ite_then hb)
      (fun _ hb => blockInitEnvWF_of_ite_else hb)
      (fun _ hb => blockInitEnvWF_bodyDefsUndefined (blockInitEnvWF_of_ite_then hb))
      (fun _ hb => blockInitEnvWF_bodyDefsUndefined (blockInitEnvWF_of_ite_else hb))
      ht he)

/-! ## Nondeterministic branches and loops

The well-formedness lemmas of `Core.Logic` are stated for a deterministic guard. A
nondeterministic guard puts no variable and no operator into the def-use check, so the same
proofs go through at `.nondet`. -/

theorem blockInitEnvWF_of_ite_then_nondet {params : InitEnvWFParams}
    {tss ess : Core.Statements} {md : Imperative.MetaData Core.Expression}
    {ρ : Imperative.Env Core.Expression}
    (h : InitEnvWF params (.ite .nondet tss ess md) ρ) : BlockInitEnvWF params tss ρ := by
  have hdu := h.defUseOk
  have hdefs := h.defsUndefined
  have hdnr := h.definedVarsNotReserved
  simp only [Imperative.Stmt.defUseWellFormed, Bool.and_eq_true] at hdu
  simp only [Imperative.Stmt.definedVars, Bool.false_eq_true, ite_false] at hdefs hdnr
  exact BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined
    (fun n hn => hdefs n (List.mem_append.mpr (Or.inl hn)))
    (fun n hn => hdnr n (List.mem_append.mpr (Or.inl hn)))
    h.reservedFresh
    (fun l hl => h.exitsNotReserved l
      (by rw [Imperative.Stmt.labels]; exact List.mem_append.mpr (Or.inl hl)))
    hdu.1.2 h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty
      (by simp only [Imperative.Stmt.initTypes]; exact List.mem_append.mpr (Or.inl hty)))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      simp only [Imperative.Stmt.fvarTypesWellAnnotated] at hw
      exact ⟨Γ, hσ, hw.2.1⟩)
    (fun m hm => h.measuresTyped m
      (by simp only [Imperative.Stmt.measures]; exact List.mem_append.mpr (Or.inl hm)))

theorem blockInitEnvWF_of_ite_else_nondet {params : InitEnvWFParams}
    {tss ess : Core.Statements} {md : Imperative.MetaData Core.Expression}
    {ρ : Imperative.Env Core.Expression}
    (h : InitEnvWF params (.ite .nondet tss ess md) ρ) : BlockInitEnvWF params ess ρ := by
  have hdu := h.defUseOk
  have hdefs := h.defsUndefined
  have hdnr := h.definedVarsNotReserved
  simp only [Imperative.Stmt.defUseWellFormed, Bool.and_eq_true] at hdu
  simp only [Imperative.Stmt.definedVars, Bool.false_eq_true, ite_false] at hdefs hdnr
  exact BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined
    (fun n hn => hdefs n (List.mem_append.mpr (Or.inr hn)))
    (fun n hn => hdnr n (List.mem_append.mpr (Or.inr hn)))
    h.reservedFresh
    (fun l hl => h.exitsNotReserved l
      (by rw [Imperative.Stmt.labels]; exact List.mem_append.mpr (Or.inr hl)))
    hdu.2 h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty
      (by simp only [Imperative.Stmt.initTypes]; exact List.mem_append.mpr (Or.inr hty)))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      simp only [Imperative.Stmt.fvarTypesWellAnnotated] at hw
      exact ⟨Γ, hσ, hw.2.2⟩)
    (fun m hm => h.measuresTyped m
      (by simp only [Imperative.Stmt.measures]; exact List.mem_append.mpr (Or.inr hm)))

theorem blockInitEnvWF_of_loop_body_nondet {params : InitEnvWFParams}
    {m : Option Core.Expression.Expr} {inv : List (String × Core.Expression.Expr)}
    {body : Core.Statements} {md : Imperative.MetaData Core.Expression}
    {ρ : Imperative.Env Core.Expression}
    (h : InitEnvWF params (.loop .nondet m inv body md) ρ) : BlockInitEnvWF params body ρ := by
  have hdu := h.defUseOk
  have hdefs := h.defsUndefined
  have hdnr := h.definedVarsNotReserved
  simp only [Imperative.Stmt.defUseWellFormed, Bool.and_eq_true] at hdu
  simp only [Imperative.Stmt.definedVars, Bool.false_eq_true, ite_false] at hdefs hdnr
  exact BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined hdefs hdnr
    h.reservedFresh
    (fun l hl => h.exitsNotReserved l (by rw [Imperative.Stmt.labels]; exact hl))
    hdu.2 h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty (by simp only [Imperative.Stmt.initTypes]; exact hty))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      simp only [Imperative.Stmt.fvarTypesWellAnnotated] at hw
      exact ⟨Γ, hσ, hw.2.2.2⟩)
    (fun m' hm => h.measuresTyped m'
      (by simp only [Imperative.Stmt.measures]; exact List.mem_append.mpr (Or.inr hm)))

theorem initEnvWF_loop_iterateE_nondet {params : InitEnvWFParams}
    {m : Option Core.Expression.Expr} {inv : List (String × Core.Expression.Expr)}
    {body : Core.Statements} {md : Imperative.MetaData Core.Expression}
    {ρ ρ_inner : Imperative.Env Core.Expression} {tr : Imperative.Trace Core.Expression}
    (h : InitEnvWF params (.loop .nondet m inv body md) ρ)
    (hrun : Imperative.StepStmtStarE Core.Expression (Core.EvalCommandE π)
      (.stmts body ρ) tr (.terminal ρ_inner)) :
    InitEnvWF params (.loop .nondet m inv body md)
      { ρ_inner with store := Imperative.projectStore ρ.store ρ_inner.store } := by
  have hstore : ∀ n, ((Imperative.projectStore ρ.store ρ_inner.store) n).isSome
      = (ρ.store n).isSome := by
    intro n
    by_cases hn : (ρ.store n).isSome = Bool.true
    · simp only [Imperative.projectStore, hn, ite_true]
      exact Core.core_stmts_preserves_isSomeE π hrun hn
    · have hnone : ρ.store n = none := by
        cases hq : ρ.store n with
        | none => rfl
        | some v => rw [hq] at hn; simp at hn
      simp [Imperative.projectStore, hnone]
  have hfun : (fun n => ((Imperative.projectStore ρ.store ρ_inner.store) n).isSome)
      = (fun n => (ρ.store n).isSome) := funext hstore
  have hfac : ρ.factory = ρ_inner.factory := Imperative.starE_preserves_factory hrun
  have hproj : Imperative.WellFormedStore (Imperative.projectStore ρ.store ρ_inner.store)
      ρ_inner.factory := by
    have hpres : ∀ {f : Core.Expression.Factory} {σ σ' : Core.CoreStore} {c : Core.Command}
        {emitted : Imperative.Trace Core.Expression},
        Core.EvalCommandE π f σ c σ' emitted →
        Imperative.WellFormedStore σ f → Imperative.WellFormedStore σ' f :=
      fun hc hs => Core.evalCommandE_storeWellDefined π hc hs
    have hinner : Imperative.WellFormedStore ρ_inner.store ρ_inner.factory :=
      Imperative.Config.storeWellDefined_star_ofE (EvalCmd := Core.EvalCommandE π) hpres
        hrun h.storeWellDefined
    intro x w hx
    simp only [Imperative.projectStore] at hx
    split at hx
    · exact hinner x w hx
    · exact absurd hx (by simp)
  refine InitEnvWF.of_defUseOk (hfac ▸ h.toWellFormedSemanticEval) hproj (fun n hn => ?_)
    h.definedVarsNotReserved (fun n hn => ?_) h.exitsNotReserved ?_ h.factoryDeclared
    (hfac ▸ h.runtimeFactoryDeclared) (hfac ▸ h.initTypesInhabited) ?_ h.measuresTyped
  · have hdef := h.defsUndefined n hn
    show (Imperative.projectStore ρ.store ρ_inner.store n).isNone
    rw [Option.isNone_iff_eq_none] at hdef ⊢
    simp [Imperative.projectStore, hdef]
  · exact h.reservedFresh n (by rw [← hstore n]; exact hn)
  · show Imperative.Stmt.defUseWellFormed
      (fun n => ((Imperative.projectStore ρ.store ρ_inner.store) n).isSome) params.declaredFuncs _
        = Bool.true
    rw [hfun]; exact h.defUseOk
  · obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
    refine ⟨Γ, fun y ty hy => ?_, hw⟩
    have hsome : (ρ.store y).isSome = Bool.true := by
      obtain ⟨w, hw', _⟩ := hσ y ty hy
      simp [hw']
    obtain ⟨v, hv, hvt⟩ := Core.core_stmts_preserves_typedAtE π hrun (hσ y ty hy)
    exact ⟨v, by simp [Imperative.projectStore, hsome, hv], hvt⟩

/-- `if (*)` with the projection in each branch's postcondition. -/
theorem ite_nondet_proj {tss ess : Core.Statements} {md : Imperative.MetaData Core.Expression}
    {Pre Post : Imperative.Env Core.Expression → Prop}
    (ht : Triple π params Pre tss (Proj.projected
      (Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) tss true) Post)
      (factory := factory))
    (he : Triple π params Pre ess (Proj.projected
      (Imperative.Block.definedVars (P := Core.Expression) (C := Core.Command) ess true) Post)
      (factory := factory)) :
    Triple π params Pre [.ite .nondet tss ess md] Post (factory := factory) :=
  Imperative.Logic.Hoare.singleton (Core.EvalCommandE π)
    Core.Logic.InitEnvWF Core.Logic.BlockInitEnvWF params params
    (fun _ hb => blockInitEnvWF_singleton hb)
    (Proj.ite_nondet_proj (Core.EvalCommandE π)
      Core.Logic.InitEnvWF Core.Logic.BlockInitEnvWF params params
      (fun he hn hnd => Core.evalCommandE_preserves_none_of_not_def π he hn hnd)
      (fun _ hb => blockInitEnvWF_of_ite_then_nondet hb)
      (fun _ hb => blockInitEnvWF_of_ite_else_nondet hb)
      (fun _ hb => blockInitEnvWF_bodyDefsUndefined (blockInitEnvWF_of_ite_then_nondet hb))
      (fun _ hb => blockInitEnvWF_bodyDefsUndefined (blockInitEnvWF_of_ite_else_nondet hb))
      ht he)

/-- `while (*)`: the invariant is preserved by the body and is all that is known at the exit. -/
theorem while_nondet {measure : Option Core.Expression.Expr}
    {inv : List (String × Core.Expression.Expr)} {body : Core.Statements}
    {md : Imperative.MetaData Core.Expression} {Inv : Imperative.Env Core.Expression → Prop}
    (hbody : Triple π params Inv body Inv (factory := factory))
    (hcov : Imperative.Block.exitsCoveredByBlocks
      (P := Core.Expression) (CmdT := Core.Command) [] body)
    (hInv_proj : Imperative.Logic.Hoare.PostWF body Inv) :
    Triple π params Inv [.loop .nondet measure inv body md] Inv (factory := factory) :=
  Imperative.Logic.Hoare.singleton (Core.EvalCommandE π)
    Core.Logic.InitEnvWF Core.Logic.BlockInitEnvWF params params
    (fun _ hb => blockInitEnvWF_singleton hb)
    (Proj.while_nondet (Core.EvalCommandE π)
      Core.Logic.InitEnvWF Core.Logic.BlockInitEnvWF params params
      (fun he hn hnd => Core.evalCommandE_preserves_none_of_not_def π he hn hnd)
      (fun _ hl => blockInitEnvWF_bodyDefsUndefined (blockInitEnvWF_of_loop_body_nondet hl))
      (fun _ hl => blockInitEnvWF_of_loop_body_nondet hl)
      (fun _ _ _ hl hr => initEnvWF_loop_iterateE_nondet π hl hr)
      hbody hcov hInv_proj)

end Strata.Hoare

end -- public section
