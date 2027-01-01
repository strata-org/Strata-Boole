/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.HoareLogic.Hoare.Contract
public import Strata.Languages.Core.Logic.HoareCall
public import Strata.Languages.Core.Analysis.ProcedureCorrectnessProps
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.StatementSemanticsProps
import all Strata.DL.Lambda.LTy

/-! # Calls

`Procedure.call_of_contract` gives a triple for a call from the callee's contract. Its triple is
over the factory visible at the callee, and it asks, besides the contract, that every run of the
callee's body writes only its outputs and leaves them typed. What it gives at the callee's exit
is the `ensures` clauses that are not `free`.

`call_wp_abstract` is the rule for a callee without a body, in `wp` form and over the factory
visible at the caller. The call of such a callee does not run a body: it checks the `requires`,
havocs the outputs and assumes every `ensures`, the `free` ones included
(`EvalCmdExtE.call_abstract_sem`). So the rule gives all of them at the callee's exit
(`calleeEnsures`), and is proved from the semantics of the call. The two factories agree when
no function or datatype is declared between the callee and the caller
(`factoryBeforeProcedure_eq_of_visible`), whichever is declared first. The axioms visible to a
callee declared later are those of the caller when no axiom is declared between the two
(`axiomsBeforeProcedureDecl_callee`). -/

public section

namespace Strata.Hoare

open Core.Logic Core.Logic.Hoare

/-- Whether a declaration leaves the factory as it is: it declares no function and no
datatype. -/
@[expose] def addsNoFunction (d : Core.Decl) : Bool :=
  match d with
  | .func _ _ | .recFuncBlock _ _ => false
  | .type (.data _) _ => false
  | _ => true

/-- The factory visible at `callee` is the one visible at `caller` when `callee` is declared no
later and no declaration between them adds a function. -/
theorem factoryBeforeProcedure_eq_of_between {p : Core.Program} {caller callee : String}
    (hbefore : (p.declsBeforeProcedure callee).length ≤ (p.declsBeforeProcedure caller).length)
    (hnone : ((p.declsBeforeProcedure caller).drop (p.declsBeforeProcedure callee).length).all
      addsNoFunction) :
    p.factoryBeforeProcedure callee = p.factoryBeforeProcedure caller := by
  obtain ⟨rest, hrest⟩ : p.declsBeforeProcedure callee <+: p.declsBeforeProcedure caller :=
    List.prefix_of_prefix_length_le (List.takeWhile_prefix _) (List.takeWhile_prefix _) hbefore
  unfold Core.Program.factoryBeforeProcedure
  rw [← hrest, List.drop_left] at hnone
  rw [← hrest, List.foldl_append]
  clear hrest hbefore
  generalize (p.declsBeforeProcedure callee).foldl Core.Decl.addToRuntimeFactory Core.Factory = F
  induction rest generalizing F with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hnone
    rw [List.foldl_cons]
    have hd : Core.Decl.addToRuntimeFactory F d = F := by
      cases d with
      | func => simp [addsNoFunction] at hnone
      | recFuncBlock => simp [addsNoFunction] at hnone
      | type t =>
        cases t with
        | data => simp [addsNoFunction] at hnone
        | _ => rfl
      | _ => rfl
    rw [hd]
    exact ih hnone.2 F

/-- Whether the factory visible at `callee` is the one visible at `caller`: no function and no
datatype is declared between the two, whichever is declared first. -/
@[expose] def calleeFactoryVisible (p : Core.Program) (caller callee : String) : Bool :=
  if (p.declsBeforeProcedure callee).length ≤ (p.declsBeforeProcedure caller).length then
    ((p.declsBeforeProcedure caller).drop (p.declsBeforeProcedure callee).length).all
      addsNoFunction
  else
    ((p.declsBeforeProcedure callee).drop (p.declsBeforeProcedure caller).length).all
      addsNoFunction

theorem factoryBeforeProcedure_eq_of_visible {p : Core.Program} {caller callee : String}
    (h : calleeFactoryVisible p caller callee = true) :
    p.factoryBeforeProcedure callee = p.factoryBeforeProcedure caller := by
  unfold calleeFactoryVisible at h
  by_cases hle : (p.declsBeforeProcedure callee).length ≤ (p.declsBeforeProcedure caller).length
  · simp only [hle, ↓reduceIte] at h
    exact factoryBeforeProcedure_eq_of_between hle h
  · simp only [hle, ↓reduceIte] at h
    exact (factoryBeforeProcedure_eq_of_between (by omega) h).symm

/-- Whether the axioms declared before `callee` are among those declared before `caller`:
`callee` is declared no later, or no axiom and no `distinct` is declared between the two. -/
@[expose] def calleeAxiomsVisible (p : Core.Program) (caller callee : String) : Bool :=
  decide ((p.declsBeforeProcedure callee).length ≤ (p.declsBeforeProcedure caller).length) ||
    ((p.declsBeforeProcedure callee).drop (p.declsBeforeProcedure caller).length).all fun d =>
      match d with
      | .ax _ _ | .distinct _ _ _ => false
      | _ => true

/-- The callee's axioms at a call, from the caller's entry, for a callee declared before the
caller or after it (`calleeAxiomsVisible`). -/
theorem axiomsBeforeProcedureDecl_callee {caller callee : String} {p : Core.Program}
    {ρ ρ' : Imperative.Env Core.Expression}
    (hvis : calleeAxiomsVisible p caller callee = true)
    (htyped : Core.Specification.Analysis.Program.formulasTypedB p = true)
    (hfac : ρ.factory = ρ'.factory)
    (h : Core.Specification.AxiomsBeforeProcedureDecl caller p ρ) :
    Core.Specification.AxiomsBeforeProcedureDecl callee p ρ' := by
  by_cases hle : (p.declsBeforeProcedure callee).length ≤ (p.declsBeforeProcedure caller).length
  · exact Core.Specification.AxiomsBeforeProcedureDecl.callee hle htyped hfac h
  · refine Core.Specification.AxiomsBeforeProcedureDecl.of_closed htyped hfac ?_
    unfold calleeAxiomsVisible at hvis
    rw [decide_eq_false hle, Bool.false_or] at hvis
    obtain ⟨rest, hrest⟩ : p.declsBeforeProcedure caller <+: p.declsBeforeProcedure callee :=
      List.prefix_of_prefix_length_le (List.takeWhile_prefix _) (List.takeWhile_prefix _)
        (by omega)
    unfold Core.Specification.AxiomsBeforeProcedureDecl at h ⊢
    rw [← hrest, List.drop_left] at hvis
    rw [← hrest]
    clear hrest hle
    generalize p.declsBeforeProcedure caller = decls at h
    induction decls with
    | nil =>
      rw [List.nil_append]
      clear h
      induction rest with
      | nil => trivial
      | cons d ds ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hvis
        cases d <;> simp only [List.foldr_cons] <;> first | exact ih hvis.2 | simp at hvis
    | cons d ds ih =>
      cases d <;> simp only [List.cons_append, List.foldr_cons] at h ⊢ <;>
        first | exact ⟨h.1, ih h.2⟩ | exact ih h

/-- An abstract procedure meets its contract: it has no body to check. -/
theorem contractTriple_abstract (p : Core.Program) (params : InitEnvWFParams)
    (procName : String) (proc : Core.Procedure)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .abstract)
    (hchecksTyped : Procedure.contractChecksTyped proc)
    (hmono : proc.header.typeArgs = []) :
    Procedure.contractTriple p params procName :=
  ⟨proc, hproc, Core.Procedure.forall_instance_of_typeArgs_nil hmono
    ⟨hchecksTyped, by rw [hbody]; trivial⟩⟩

/-- Every `ensures` of a procedure, the `free` ones included, read over `factory`. A call of a
procedure without a body assumes all of them. -/
@[expose] def calleeEnsures (factory : Lambda.Factory Core.CoreLParams) (proc : Core.Procedure)
    (ρ : Imperative.Env Core.Expression) : Prop :=
  ∀ (label : Core.CoreLabel) (check : Core.Procedure.Check),
    (label, check) ∈ proc.spec.postconditions.toList →
    Procedure.checkAsPredicate factory ρ label check

/-- Weakest precondition of a call of `proc`, the procedure `procName` of `p`. At every callee
frame the call can enter with, the callee's precondition and the axioms visible to it hold; and
`Q` holds at every store the call can exit with, given every `ensures` of the callee and typed
outputs at a callee store that agrees with the entry frame outside the outputs. -/
@[expose] def wpCall (p : Core.Program) (procName : String) (proc : Core.Procedure)
    (callArgs : List (Imperative.CallArg Core.Expression)) (Q : Pred) : Pred :=
  fun ρ₀ =>
    (∀ σAO, Imperative.Calls.CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Procedure.contractPre (p.factoryBeforeProcedure procName) proc
          { store := σAO, factory := ρ₀.factory } ∧
        Core.Specification.AxiomsBeforeProcedureDecl procName p
          { store := σAO, factory := ρ₀.factory }) ∧
    (∀ (ρ' : Imperative.Env Core.Expression) (σ' σAO : Core.CoreStore),
      calleeEnsures (p.factoryBeforeProcedure procName) proc ρ' →
      Procedure.outputAsPredicate proc ρ' →
      ρ'.factory = ρ₀.factory →
      Imperative.Calls.CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Procedure.storeFrame proc σAO ρ'.store →
      Imperative.Calls.CallExit ρ₀.factory ρ₀.store proc callArgs ρ'.store σ' →
      Q { ρ₀ with store := σ' })

/-- A havoc keeps the declared sort of every variable. -/
private theorem sortAt_of_havocVars {fac : Core.Expression.Factory} {σ σ' : Core.CoreStore}
    {xs : List Core.Expression.Ident} (h : Imperative.Calls.HavocVars fac σ xs σ') :
    ∀ id ty, (∃ v, σ id = some v ∧ Procedure.valueHasType ty v) →
      ∃ v, σ' id = some v ∧ Procedure.valueHasType ty v := by
  induction h with
  | update_none => exact fun _ _ h => h
  | @update_some τ x v τ' _ _ _ hu hst _ ih =>
    intro id ty ⟨w, hw, hty⟩
    refine ih id ty ?_
    obtain ⟨_, hx', hfr⟩ := hu
    rcases Classical.em (x = id) with rfl | hne
    · obtain ⟨prev, ty', hprev, ⟨-, hp⟩, ⟨-, hv⟩⟩ := hst
      cases hprev.symm.trans hw
      exact ⟨v, hx', (Option.some.inj (hv.symm.trans hp)).trans hty⟩
    · exact ⟨w, (hfr id hne).trans hw, hty⟩

/-- A call of a procedure without a body, from inside the procedure `caller`. The call checks
the callee's `requires` at the entry frame, havocs the outputs and assumes every `ensures`. -/
theorem call_wp_abstract (p : Core.Program) (params : InitEnvWFParams) (caller procName : String)
    {tyArgs : Option (List Core.Expression.Ty)}
    (callArgs : List (Imperative.CallArg Core.Expression))
    (md : Imperative.MetaData Core.Expression) (proc : Core.Procedure) (Q : Pred)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .abstract)
    (hmono : proc.header.typeArgs = [])
    (hfactory : p.factoryBeforeProcedure procName = p.factoryBeforeProcedure caller) :
    Triple p.findProcByString? params (wpCall p procName proc callArgs Q)
      [Core.Statement.call procName tyArgs callArgs md] Q
      (factory := p.factoryBeforeProcedure caller) := by
  have hinst : ∀ proc', Imperative.Calls.typeInstantiatedCallee p.findProcByString? procName
      tyArgs = some proc' → proc' = proc := by
    intro proc' h
    simp only [Imperative.Calls.typeInstantiatedCallee, hproc, Option.bind_some] at h
    exact ((Core.Procedure.instantiateTypes_of_typeArgs_nil hmono).1 h).2
  rw [← hfactory]
  refine Core.Logic.Hoare.cmd (factory := p.factoryBeforeProcedure procName)
    p.findProcByString? params (Imperative.CmdExt.call procName tyArgs callArgs md) _ Q
    (fun ρ₀ σ' emitted hpre _ hstep => ?_)
  let I := DenoteBasedInterp (p.factoryBeforeProcedure procName)
  cases hstep with
  | @call_sem _ _ _ cproc _ _ _ _ _ _ _ hcproc hno =>
    obtain rfl := hinst cproc hcproc
    simp [hbody, Imperative.Body.isOpaque] at hno
  | @call_abstract_sem _ σO _ _ cproc _ _ _ _ σAO hcproc _ hentry hhavoc hexit =>
    obtain rfl := hinst cproc hcproc
    obtain ⟨hcontractPre, -⟩ := hpre.1 σAO hentry
    have hout : Procedure.outputAsPredicate cproc { store := σO, factory := ρ₀.factory } :=
      fun id ty hmem => sortAt_of_havocVars hhavoc id ty (hcontractPre.2.2.2.2.1 id ty hmem)
    have hvalid : Imperative.Trace.AssertionsValid Core.Expression I
        (Imperative.Calls.preconditionEvents ρ₀.factory σAO md cproc.spec.preconditions) :=
      assertionsValid_preconditionEvents I ρ₀.factory σAO md _
        (fun label check hmem _ =>
          Procedure.checkAsPredicate_of_exprEq (check' := check) label
            { check with md := check.md.setCallSiteFileRange md } hcontractPre.2.1 rfl
            (hcontractPre.1 label check hmem))
    refine ⟨Imperative.Trace.AssertionsValid.append_of_reachable_left I hvalid
      (fun _ => Imperative.Trace.AssertionsValidFrom.of_forall_assume I fun _ he => by
        simp only [Imperative.Calls.assumeEvents, List.mem_map] at he
        obtain ⟨_, -, rfl⟩ := he
        exact ⟨_, rfl⟩), fun ⟨w, hw⟩ => ?_⟩
    refine hpre.2 { store := σO, factory := ρ₀.factory } σ' σAO
      (fun label check hmem world => ?_) hout rfl hentry
      (Imperative.invStoresExceptComm
        (Core.InvStoresExceptHavocVars Core.InvStoresExceptEmpty hhavoc)) hexit
    have hmem' : Imperative.Event.assume ⟨ρ₀.factory, σO, label, check.expr,
          check.md.setCallSiteFileRange md⟩ ∈
        Imperative.Calls.assumeEvents ρ₀.factory σO
          (Imperative.Calls.checksAtCall md cproc.spec.postconditions) := by
      simp only [Imperative.Calls.assumeEvents, Imperative.Calls.checksAtCall]
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, hmem, rfl⟩, rfl⟩
    rcases hw _ (List.mem_append_right _ hmem') with h | ⟨hne, -⟩
    · exact .inl h
    · exact absurd hcontractPre.2.1 hne

/-! ## The call, one argument at a time

`wpCall` speaks of the relations of the semantics: the callee frame the call enters with
(`CallEntry`) and the store it exits with (`CallExit`). `wpCallArgs` states the same condition
over one value per argument and one store fact per formal, which is what a lifting reads:

* each input argument evaluates to a value, each `out` argument holds one;
* the callee frame binds the input formals and the output-only formals to them;
* at the frame, the callee's `requires` hold, its formals are typed and its axioms hold;
* at a callee store that agrees with the frame outside the outputs and satisfies every
  `ensures` of the callee, `free` or not, the outputs hold values, and `Q` holds once they are written to the caller's
  variables.

It covers a callee without `inout` parameters. -/

/-- `K` at the values the expressions `es` evaluate to, one expression at a time. -/
@[expose] def forallEval (f : Core.Expression.Factory) (σ : Core.CoreStore) :
    List Core.Expression.Expr → (List Core.Expression.Val → Prop) → Prop
  | [], K => K []
  | e :: es, K =>
    ∀ v, Core.Expression.eval f σ e = some v → forallEval f σ es fun vs => K (v :: vs)

theorem forallEval_elim {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {es : List Core.Expression.Expr} {vs : List Core.Expression.Val}
    (hev : Imperative.EvalExpressions (P := Core.Expression) f σ es vs) :
    ∀ {K : List Core.Expression.Val → Prop}, forallEval f σ es K → K vs := by
  induction hev with
  | eval_none => exact fun h => h
  | eval_some _ he _ ih => exact fun h => ih (h _ he)

/-- `K` at the values of `f` the variables `xs` hold, one variable at a time. -/
@[expose] def forallRead (f : Core.Expression.Factory) (σ : Core.CoreStore) :
    List Core.Expression.Ident → (List Core.Expression.Val → Prop) → Prop
  | [], K => K []
  | x :: xs, K =>
    ∀ v, σ x = some v → Imperative.HasVal.value (P := Core.Expression) f v →
      forallRead f σ xs fun vs => K (v :: vs)

theorem forallRead_elim {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {xs : List Core.Expression.Ident} {vs : List Core.Expression.Val}
    (hrd : Imperative.ReadValues (P := Core.Expression) f σ xs vs) :
    ∀ {K : List Core.Expression.Val → Prop}, forallRead f σ xs K → K vs := by
  induction hrd with
  | read_none => exact fun h => h
  | read_some hx hv _ ih => exact fun h => ih (h _ hx hv)

/-- `K` at the store after assigning `vs` to `xs`, one assignment at a time. -/
@[expose] def forallUpdates : Core.CoreStore → List Core.Expression.Ident →
    List Core.Expression.Val → (Core.CoreStore → Prop) → Prop
  | σ, [], [], K => K σ
  | σ, x :: xs, v :: vs, K =>
    ∀ σ', Imperative.UpdateState Core.Expression σ x v σ' → forallUpdates σ' xs vs K
  | _, _, _, _ => True

theorem forallUpdates_elim {σ σ' : Core.CoreStore} {xs : List Core.Expression.Ident}
    {vs : List Core.Expression.Val}
    (hup : Imperative.UpdateStates (P := Core.Expression) σ xs vs σ') :
    ∀ {K : Core.CoreStore → Prop}, forallUpdates σ xs vs K → K σ' := by
  induction hup with
  | update_none => exact fun h => h
  | update_some hu _ ih => exact fun h => ih (h _ hu)

/-- The store binds the names `xs` to the values `vs`, positionally. -/
@[expose] def binds (σ : Core.CoreStore) :
    List Core.Expression.Ident → List Core.Expression.Val → Prop
  | x :: xs, v :: vs => σ x = some v ∧ binds σ xs vs
  | _, _ => True

/-- Declaring `xs` with the values `vs` binds them, and keeps what the store bound. -/
theorem binds_of_initStates {σ σ' : Core.CoreStore} {xs : List Core.Expression.Ident}
    {vs : List Core.Expression.Val}
    (h : Imperative.InitStates (P := Core.Expression) σ xs vs σ') :
    binds σ' xs vs ∧ ∀ y w, σ y = some w → σ' y = some w := by
  induction h with
  | init_none => exact ⟨trivial, fun _ _ h => h⟩
  | @init_some σ x v σ₁ xs vs σ₂ hi _ ih =>
    cases hi with
    | init hnone hnew hoth =>
      refine ⟨⟨ih.2 x v hnew, ih.1⟩, fun y w hy => ih.2 y w ?_⟩
      have hne : x ≠ y := fun h => by rw [h, hy] at hnone; cases hnone
      rw [hoth y hne]
      exact hy

theorem binds_mono {σ σ' : Core.CoreStore} (hmono : ∀ y w, σ y = some w → σ' y = some w) :
    ∀ {xs : List Core.Expression.Ident} {vs : List Core.Expression.Val},
      binds σ xs vs → binds σ' xs vs
  | _ :: _, _ :: _, h => ⟨hmono _ _ h.1, binds_mono hmono h.2⟩
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial

/-- Weakest precondition of a call, over one value per argument and one store fact per
formal. The arguments and the formals are given as lists: the input expressions `ins`, the `out`
variables `outArgs`, the variables written `lhs`, and the callee's input, output-only and
output formals. -/
@[expose] def wpCallArgs (factory : Lambda.Factory Core.CoreLParams) (p : Core.Program)
    (procName : String) (proc : Core.Procedure) (ins : List Core.Expression.Expr)
    (outArgs lhs inF outOnlyF outF : List Core.Expression.Ident) (Q : Pred) : Pred :=
  fun ρ₀ =>
    forallEval ρ₀.factory ρ₀.store ins fun ivs =>
    forallRead ρ₀.factory ρ₀.store outArgs fun ovs =>
    ∀ σAO : Core.CoreStore, binds σAO inF ivs → binds σAO outOnlyF ovs →
      (Procedure.preAsPredicate factory proc { store := σAO, factory := ρ₀.factory } ∧
        ρ₀.factory.factory = factory ∧
        Procedure.inputAsPredicate proc { store := σAO, factory := ρ₀.factory } ∧
        Procedure.outputAsPredicate proc { store := σAO, factory := ρ₀.factory } ∧
        Core.Specification.AxiomsBeforeProcedureDecl procName p
          { store := σAO, factory := ρ₀.factory }) ∧
      ∀ σE : Core.CoreStore,
        calleeEnsures factory proc { store := σE, factory := ρ₀.factory } →
        Procedure.outputAsPredicate proc { store := σE, factory := ρ₀.factory } →
        agreeExcept outF σE σAO →
        forallRead ρ₀.factory σE outF fun outs =>
        forallUpdates ρ₀.store lhs outs fun σ' => Q { ρ₀ with store := σ' }

/-- The callee frame of a call to a procedure without `inout` parameters binds the input
formals and the output-only formals. -/
theorem binds_of_callEntry {f : Core.Expression.Factory} {σ σAO : Core.CoreStore}
    {proc : Core.Procedure} {callArgs : List (Imperative.CallArg Core.Expression)}
    (hinout : Imperative.Calls.inoutParams (P := Core.Expression) proc.header = [])
    (h : Imperative.Calls.CallEntry f σ proc callArgs σAO) :
    ∃ ivs ovs,
      Imperative.EvalExpressions (P := Core.Expression) f σ (Core.CallArg.getInputExprs callArgs)
        ivs ∧
      Imperative.ReadValues (P := Core.Expression) f σ (Imperative.CallArg.getOutArgs callArgs)
        ovs ∧
      binds σAO (ListMap.keys proc.header.inputs) ivs ∧
      binds σAO (Imperative.Calls.outputOnlyParams (P := Core.Expression) proc.header) ovs := by
  obtain ⟨ivs, ovs, hev, hrd, σA, σIO, hA, hIO, rfl⟩ := h
  have hsnap : Imperative.Calls.withOldSnapshots
      (Imperative.Calls.inoutParams (P := Core.Expression) proc.header) σIO = σIO := by
    rw [hinout]; rfl
  rw [hsnap]
  have h₁ := binds_of_initStates hA
  have h₂ := binds_of_initStates hIO
  exact ⟨ivs, ovs, hev, hrd, binds_mono h₂.2 h₁.1, h₂.1⟩

theorem wpCall_of_args {factory : Lambda.Factory Core.CoreLParams} {p : Core.Program}
    {procName : String} {proc : Core.Procedure}
    {callArgs : List (Imperative.CallArg Core.Expression)} {Q : Pred}
    (hfactory : p.factoryBeforeProcedure procName = factory)
    (hinout : Imperative.Calls.inoutParams (P := Core.Expression) proc.header = [])
    (hinout' : ListMap.keys proc.header.getInoutParams = [])
    {ρ₀ : Imperative.Env Core.Expression}
    (h : wpCallArgs factory p procName proc (Core.CallArg.getInputExprs callArgs)
      (Imperative.CallArg.getOutArgs callArgs) (Imperative.CallArg.getLhs callArgs)
      (ListMap.keys proc.header.inputs)
      (Imperative.Calls.outputOnlyParams (P := Core.Expression) proc.header)
      (ListMap.keys proc.header.outputs) Q ρ₀) :
    wpCall p procName proc callArgs Q ρ₀ := by
  subst hfactory
  refine ⟨fun σAO hentry => ?_, fun ρ' σ' σAO hpost hout hfac hentry hframe hexit => ?_⟩
  · obtain ⟨ivs, ovs, hev, hrd, hin, hoo⟩ := binds_of_callEntry hinout hentry
    obtain ⟨⟨hpre, hf, hti, hto, hax⟩, -⟩ :=
      forallRead_elim hrd (forallEval_elim hev h) σAO hin hoo
    refine ⟨⟨hpre, hf, ?_, hti, hto, Core.CallEntry.domIn_entryScope hentry⟩, hax⟩
    intro id hid
    rw [hinout'] at hid
    cases hid
  · obtain ⟨ivs, ovs, hev, hrd, hin, hoo⟩ := binds_of_callEntry hinout hentry
    obtain ⟨-, hK⟩ := forallRead_elim hrd (forallEval_elim hev h) σAO hin hoo
    obtain ⟨σE, fE⟩ := ρ'
    obtain rfl : fE = ρ₀.factory := hfac
    obtain ⟨-, outs, hro, hup, -⟩ := hexit
    have hagree : agreeExcept (ListMap.keys proc.header.outputs) σE σAO := fun x hx =>
      (hframe [x] (fun a ha hk => hx (by simpa using (List.mem_singleton.mp ha) ▸ hk)) x x
        (by simp)).symm
    exact forallUpdates_elim hup (forallRead_elim hro (hK σE hpost hout hagree))

/-- A call of a procedure without a body and without `inout` parameters, in the form a lifting
reads: over the factory visible at the caller, with the arguments and formals as lists. -/
theorem call_wp_args (p : Core.Program) (params : InitEnvWFParams) (caller procName : String)
    {tyArgs : Option (List Core.Expression.Ty)}
    (callArgs : List (Imperative.CallArg Core.Expression))
    (md : Imperative.MetaData Core.Expression) (proc : Core.Procedure) (Q : Pred)
    (ins : List Core.Expression.Expr)
    (outArgs lhs inF outOnlyF outF : List Core.Expression.Ident)
    (hproc : p.findProcByString? procName = some proc)
    (hbody : proc.body = .abstract)
    (hmono : proc.header.typeArgs = [])
    (hinout : Imperative.Calls.inoutParams (P := Core.Expression) proc.header = [])
    (hinout' : ListMap.keys proc.header.getInoutParams = [])
    (hfactory : p.factoryBeforeProcedure procName = p.factoryBeforeProcedure caller)
    (hins : Core.CallArg.getInputExprs callArgs = ins)
    (houtArgs : Imperative.CallArg.getOutArgs callArgs = outArgs)
    (hlhs : Imperative.CallArg.getLhs callArgs = lhs)
    (hinF : ListMap.keys proc.header.inputs = inF)
    (hoo : Imperative.Calls.outputOnlyParams (P := Core.Expression) proc.header = outOnlyF)
    (houtF : ListMap.keys proc.header.outputs = outF) :
    Triple p.findProcByString? params
      (wpCallArgs (p.factoryBeforeProcedure caller) p procName proc ins outArgs lhs inF
        outOnlyF outF Q)
      [Core.Statement.call procName tyArgs callArgs md] Q
      (factory := p.factoryBeforeProcedure caller) := by
  subst hins houtArgs hlhs hinF hoo houtF
  exact Core.Logic.Hoare.consequence _ params
    (call_wp_abstract p params caller procName callArgs md proc Q hproc hbody hmono hfactory)
    (fun _ h => wpCall_of_args hfactory hinout hinout' h) (fun _ h => h)

/-! ## Reading a call's condition -/

/-- `preAsPredicate` clause by clause, over the list of `requires`. -/
theorem preAsPredicate_intro {factory : Lambda.Factory Core.CoreLParams} {proc : Core.Procedure}
    {ρ : Imperative.Env Core.Expression}
    (h : ∀ lc ∈ proc.spec.preconditions.toList, ClauseHolds factory (clauseArg ρ lc.1 lc.2)) :
    Procedure.preAsPredicate factory proc ρ :=
  fun label check hmem => h (label, check) hmem

/-- An `ensures` clause of the callee, `free` or not, evaluates to `true` at the callee's
exit. -/
theorem ensures_eval {factory : Lambda.Factory Core.CoreLParams} {proc : Core.Procedure}
    {ρ : Imperative.Env Core.Expression}
    (hpost : calleeEnsures factory proc ρ) (hfac : ρ.factory.factory = factory)
    {label : Core.CoreLabel} {check : Core.Procedure.Check}
    (hmem : (label, check) ∈ proc.spec.postconditions.toList) :
    Core.Expression.eval ρ.factory ρ.store check.expr =
      some (Imperative.HasBool.ttVal ρ.factory) :=
  clause_eval (c := clauseArg ρ label check) (hpost label check hmem) hfac

/-- The value an output of the callee holds at its exit is a value of the output's type, as the
value of a declaration is. -/
theorem callee_output_valueOfTy {proc : Core.Procedure} {f : Core.Expression.Factory}
    {σE : Core.CoreStore} (hout : Procedure.outputAsPredicate proc { store := σE, factory := f })
    {id : Core.Expression.Ident} {ty : Lambda.LMonoTy}
    (hmem : (id, ty) ∈ proc.header.outputs.toList) {o : Core.Expression.Val}
    (ho : σE id = some o) (hval : Imperative.HasVal.value (P := Core.Expression) f o) :
    Imperative.HasVal.valueOfTy (P := Core.Expression) f o (Lambda.LTy.forAll [] ty) := by
  obtain ⟨v, hv, hty⟩ := hout id ty hmem
  obtain rfl : v = o := Option.some.inj (hv.symm.trans ho)
  exact ⟨hval, by rw [← hty]; rfl⟩

/-- The formals of the callee are typed at its frame, one binding at a time. -/
theorem inputAsPredicate_intro {proc : Core.Procedure} {ρ : Imperative.Env Core.Expression}
    (h : ∀ id ty, (id, ty) ∈ proc.header.inputs.toList →
      ∃ v, ρ.store id = some v ∧ Procedure.valueHasType ty v) :
    Procedure.inputAsPredicate proc ρ := h

theorem outputAsPredicate_intro {proc : Core.Procedure} {ρ : Imperative.Env Core.Expression}
    (h : ∀ id ty, (id, ty) ∈ proc.header.outputs.toList →
      ∃ v, ρ.store id = some v ∧ Procedure.valueHasType ty v) :
    Procedure.outputAsPredicate proc ρ := h

/-- A slot that holds an integer of the factory holds a value of type `int`. -/
theorem slot_typed_int {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {a : Int} (h : σ x = some (Eval.intVal f a)) :
    ∃ v, σ x = some v ∧ Procedure.valueHasType (.tcons "int" []) v :=
  ⟨_, h, rfl⟩

theorem slot_typed_bool {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {p : Bool} (h : σ x = some (Eval.boolVal f p)) :
    ∃ v, σ x = some v ∧ Procedure.valueHasType (.tcons "bool" []) v :=
  ⟨_, h, rfl⟩

theorem slot_typed_sort {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {T : Lambda.LMonoTy}
    {a : Lambda.TyDenote f.model.tcInterp f.tyVarVal T} (h : σ x = some (Eval.sortVal f T a))
    (hT : (T.substTyVars f.tyVarVal).toMonoTy = T) :
    ∃ v, σ x = some v ∧ Procedure.valueHasType T v :=
  ⟨_, h, hT⟩

end Strata.Hoare

end -- public section
