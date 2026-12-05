/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Pipeline
import StrataBooleTest.dalek_sum_of_slice
import Smt
import Smt.Real

/-! # `sum_of_slice` from dalek-lite, against `Core.Logic.Hoare`

The program is `sumofsliceTranslatedSeed` of `StrataBooleTest/dalek_sum_of_slice.lean`, the
translator's output, which that file checks with cvc5. Its trusted callee `Scalar_add` has no
body: it is lowered to an abstract procedure, which a call reads through its contract.

`Scalar_add` meets its contract by definition. `sum_of_slice` is proved, twice.

Its conditions are goals about uninterpreted types and functions: `scalars` is a value of the
type variable `Sequence_Sequence_bv8`, and `Sequence.length`, `is_canonical_scalar`, `nat.toInt`
and the other functions are function variables. The axioms declared before the procedure are
hypotheses, named after the axioms, and so are the definitions of the functions (`<name>_def`);
a sequence has a length that is not negative.

* `sum_of_slice_contract` closes every condition with `smt [*]`: cvc5 finds the proof and Lean
  replays it.
* `sum_of_slice_contract_by_hand` closes them without a solver. Two conditions are arithmetic.
  The other five follow from the axioms and the definitions by rewriting: the two axioms that
  relate `nat.toInt` and `nat.fromInt` make a `nat` the `nat` of its integer, so no reasoning
  about the remainder is needed. -/

open Strata

namespace Strata.DalekLift

boole_reflect sumofsliceTranslatedSeed

/-! The term `boole_reflect` binds is the type-checked Core program of the source: the
lowering is run again and its result compared with the bound term. -/

/-- info: true -/
#guard_msgs in
#eval match Strata.Reflect.coreProgram sumofsliceTranslatedSeed with
  | .ok cp => decide (cp = sumofsliceTranslatedSeed_ast)
  | .error _ => false

theorem Scalar_add_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple sumofsliceTranslatedSeed_ast params "Scalar_add" := by
  hoare_contract

/-- info: 'Strata.DalekLift.Scalar_add_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scalar_add_contract

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sum_of_slice_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple
      sumofsliceTranslatedSeed_ast params "sum_of_slice" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

/-- info: 'Strata.DalekLift.sum_of_slice_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_of_slice_contract

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sum_of_slice_contract_by_hand (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple
      sumofsliceTranslatedSeed_ast params "sum_of_slice" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  -- the bounds of the index, at the entry and after a step
  any_goals omega
  -- entry, `inv_6`: the sum of no scalars
  · have h0 := nat_fromInt_toInt 0 (by omega)
    rw [sum_of_scalars_unfold, ite_eq_left h0, h0]
    · exact lemma_scalar_zero_properties_ensures_0
    · rw [h0]; exact scalars_length
  -- the precondition of the call
  · rw [Scalar_add_req_def]
    exact ⟨hinv_5, hinv_3 i ⟨by omega, by omega⟩⟩
  -- step, `inv_4`
  · rw [scalar_as_nat_def]
    refine ((is_canonical_scalar_def _).mp ?_).1
    assumption
  -- step, `inv_6`: one more scalar
  · have hi := nat_fromInt_toInt (i + 1) (by omega)
    have hacc := (nat_toInt_fromInt _).symm.trans ((congrArg _ hinv_6).trans (nat_toInt_fromInt _))
    rw [sum_of_scalars_unfold, hi, ite_eq_right (show ¬ (i + 1 = 0) by omega),
      Int.add_sub_cancel, ← hacc]
    · assumption
    · rw [hi]; omega
  -- exit: the postcondition
  · have hi := Int.le_antisymm hinv_1.2 (by omega)
    subst hi
    have hacc := (nat_toInt_fromInt _).symm.trans ((congrArg _ hinv_6).trans (nat_toInt_fromInt _))
    rw [scalar_congruent_nat_def, scalar_as_canonical_def, u8_32_as_group_canonical_def,
      ← scalar_as_nat_def, hacc]

/-- info: 'Strata.DalekLift.sum_of_slice_contract_by_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_of_slice_contract_by_hand

end Strata.DalekLift
