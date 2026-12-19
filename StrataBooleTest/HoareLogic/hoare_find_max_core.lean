/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Reflect.Core
import StrataBoole.HoareLogic.Delab
import StrataBoole.HoareLogic.Hoare.Tactic
import StrataDDM.Integration.Lean.HashCommands

/-! # The maximum of a map's first `n` entries

The procedure reads `nums[0]` and `nums[i]`, applications of `select` to a map. `select` is not
an operator the lifting has a Lean operation for, so it is read as what the model of the runtime
factory interprets it as, and the goal is then generalized over the model: `select` below is a
function variable, and `nums` a value of the type variable `Map_int_int`. The conditions hold
whatever `select` is, so they are closed without a fact about maps. -/

open StrataDDM (Program)

namespace Strata.HoareTest

def findMaxPgm : Program :=
#strata
program Core;

procedure findMax(nums : Map int int, n : int, out ret : int)
spec {
  requires [nonempty]: int.gt(n, 0);
  ensures [upper]: forall __q0 : int :: int.le(0, __q0) && int.lt(__q0, n) ==> int.ge(ret, nums[__q0]);
  ensures [attained]: exists __q0 : int :: int.le(0, __q0) && int.lt(__q0, n) && ret == nums[__q0];
}
{
  var max : int := nums[0];
  var maxIndex : int := 0;
  var i : int := 1;
  while (int.lt(i, n))
    decreases int.sub(n, i)
    invariant [bounds]: int.le(1, i) && int.le(i, n)
    invariant [above]: forall __q0 : int :: int.le(0, __q0) && int.lt(__q0, i) ==> int.ge(max, nums[__q0])
    invariant [witness]: int.le(0, maxIndex) && int.lt(maxIndex, i) && max == nums[maxIndex]
  {
    if (int.gt(nums[i], max)) {
      max := nums[i];
      maxIndex := i;
    }
    i := int.add(i, 1);
  }
  assert [found]: int.le(0, maxIndex) && int.lt(maxIndex, n) && max == nums[maxIndex];
  ret := nums[maxIndex];
};
#end

core_reflect findMaxPgm

noncomputable def findMaxProg : Core.Program := { decls := [.proc findMax .empty] }

example : findMaxProg.findProcByString? "findMax" = some findMax := rfl

open Lean Elab Tactic in
/-- Fail with the goal named `tag`, as it stands. -/
elab "report_goal " tag:ident : tactic => do
  for g in ← getGoals do
    if (← g.getTag) == tag.getId then throwError "left unread:\n{g}"
  throwError "no goal named `{tag.getId}`"

set_option maxHeartbeats 2000000 in
theorem findMax_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple findMaxProg params "findMax" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals first | omega | grind

/-! The invariant `above` after an iteration that took the `then` branch, as the lifting leaves
it. -/

/--
error: left unread:
case step.then.above
Map_int_int : Type
inst : Nonempty Map_int_int
select : Map_int_int → Int → Int
nums : Map_int_int
n : Int
hnonempty : n > 0
i max maxIndex : Int
hbounds : 1 ≤ i ∧ i ≤ n
habove : ∀ (v : Int), 0 ≤ v ∧ v < i → max ≥ select nums v
hwitness : (0 ≤ maxIndex ∧ maxIndex < i) ∧ max = select nums maxIndex
hguard : i < n
hguard' : select nums i > max
⊢ ∀ (v : Int), 0 ≤ v ∧ v < i + 1 → select nums i ≥ select nums v
-/
#guard_msgs in
set_option maxHeartbeats 2000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple findMaxProg params "findMax" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  report_goal step.then.above

/-- info: 'Strata.HoareTest.findMax_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findMax_contract

end Strata.HoareTest
