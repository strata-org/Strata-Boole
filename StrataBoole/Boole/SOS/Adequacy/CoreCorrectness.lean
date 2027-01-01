/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.ProcedureCorrectness
public import Strata.Languages.Core.Logic.ContractToHoareTriple
import Strata.Languages.Core.Analysis.ProcedureCorrectnessHoareConnection
import Strata.Languages.Core.Analysis.ProcedureCorrectnessProps
import Strata.Languages.Core.StatementSemanticsProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.Languages.Core.Typing.Soundness.Core
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.ProgramProps
import Strata.DL.Imperative.Logic.TraceInterpProps

/-! # Core facts used by Boole

The operational premise is the one used by Strata's deductive verifier.
Only the optional route from a contract triple needs checker soundness.
-/

public section
namespace Strata.Boole.SOS
open Core.Specification

abbrev ProcedureCorrect (program : Core.Program) (name : String) : Prop :=
  ProcedureAssertsValidOnTraces.denote
    (Imperative.Logic.InitEnvWFParams.default Core.Expression) name program

namespace ProcedureCorrect
variable {program : Core.Program} {name : String} {proc : Core.Procedure}
    {body : Core.Statements} {opaqueBody : Bool}

/-- Strata's bridge requires monotypes for the body's declarations. Derive
that condition from the actual checker output rather than assuming it. -/
theorem ofContractTriple {options : Core.VerifyOptions} {input : Core.Program}
    (checked : Core.typeCheck options input = .ok program)
    (found : program.findProcByString? name = some proc)
    (structured : proc.body = .structured body opaqueBody)
    (triple : Core.Logic.Hoare.Procedure.contractTriple program
      (Imperative.Logic.InitEnvWFParams.default Core.Expression) name) :
    ProcedureCorrect program name := by
  apply procedureAssertsValidOnTraces_of_contractTriple triple found structured
  have typed := (Core.typeCheck_sound_output options input program checked).1
  unfold Core.Program.findProcByString? at found
  cases h : program.find? .proc ⟨name, ()⟩ with
  | none => simp [h] at found
  | some decl =>
    have mem := Core.Program.find?_mem h
    cases decl <;> simp [h, Core.Decl.getProc?] at found
    subst proc
    obtain ⟨_, wellTyped⟩ := typed.procWellTyped mem
    exact wellTyped.initTypesMono structured

variable (correct : ProcedureCorrect program name)
    (found : program.findProcByString? name = some proc)
    (structured : proc.body = .structured body opaqueBody)
    {entry : Imperative.Env Core.Expression}
    (admitted : ProcEntryEnv (Imperative.Logic.InitEnvWFParams.default Core.Expression)
      name program proc entry)
include correct found structured admitted

/-- The simulation starts from a singleton list. Strata checks individual
assertion identifiers on prefixes of the enclosing block itself. -/
theorem prefixValid {trace final}
    (run : Core.CoreStepStarE program.findProcByString?
      (.stmts [.block "" body #[]] entry) trace final) :
    Imperative.Trace.AssertionsValid Core.Expression
      (Core.Logic.DenoteBasedInterp entry.factory.factory) trace := by
  rw [admitted.2.2]
  obtain ⟨cfg, prefixRun⟩ := Core.singleton_run_to_stmt_runE run
  apply Imperative.Trace.AssertionsValid.of_all_assertionValid
  intro id
  obtain ⟨other, ss, _, lookup, shape, valid⟩ := correct.assertsValid id
  have eq := Option.some.inj (lookup.symm.trans found)
  subst other
  rw [structured] at shape
  cases shape
  exact valid entry cfg trace admitted prefixRun

end ProcedureCorrect

/-- Evaluate the non-free postconditions in the actual return store. -/
@[expose] def PostconditionsHold (proc : Core.Procedure) (result : Imperative.Env Core.Expression) : Prop :=
  ∀ key check, (key, check) ∈ proc.spec.postconditions.toList →
    check.attr = .Default →
    Core.Expression.eval result.factory result.store check.expr =
      some (Imperative.HasBool.ttVal result.factory)

/-- Strata appends postconditions to the trace. Pick a world satisfying the
run's assumptions and read each appended check under the preserved factory. -/
theorem ProcedureCorrect.postconditions {program : Core.Program} {name : String}
    {proc : Core.Procedure} {body : Core.Statements} {opaqueBody : Bool}
    (correct : ProcedureCorrect program name)
    (found : program.findProcByString? name = some proc)
    (structured : proc.body = .structured body opaqueBody)
    {entry result : Imperative.Env Core.Expression}
    (admitted : ProcEntryEnv (Imperative.Logic.InitEnvWFParams.default Core.Expression)
      name program proc entry)
    {trace} (run : Core.CoreStepStarE program.findProcByString?
      (.stmts [.block "" body #[]] entry) trace (.terminal result))
    (reachable : Imperative.Trace.Reachable Core.Expression
      (Core.Logic.DenoteBasedInterp entry.factory.factory) trace)
    (same : result.factory = entry.factory) :
    PostconditionsHold proc result := by
  have valid := correct.contract proc body opaqueBody found structured entry result trace admitted (.inl run)
  rw [admitted.2.2] at reachable
  obtain ⟨world, feasible⟩ := reachable
  have post := ((assertionsValid_postconditionAsserts_iff _ _ _ _).mp valid).2 world feasible
  intro key check mem mandatory
  let event : Imperative.EventArg Core.Expression :=
    { factory := result.factory, store := result.store, label := key, expr := check.expr, metadata := check.md }
  have observed : Imperative.Event.assert event ∈ postconditionAsserts proc result := by
    unfold postconditionAsserts Core.defaultAssertEvents Imperative.Calls.defaultAssertEvents
    exact List.mem_filterMap.mpr ⟨(key, check), mem, by simp [mandatory, event]⟩
  have factory : event.factory.factory = program.factoryBeforeProcedure name := by
    change result.factory.factory = _
    rw [same, admitted.2.2]
  exact (Core.Logic.evalInterp_holds_iff_denoteBasedInterp world event factory).mpr (post event observed)

end Strata.Boole.SOS
