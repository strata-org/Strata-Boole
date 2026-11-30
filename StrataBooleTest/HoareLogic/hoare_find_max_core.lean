/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Reflect.Core
import StrataBoole.HoareLogic.Delab
import StrataBoole.HoareLogic.Hoare.Tactic
import StrataDDM.Integration.Lean.HashCommands

/-! # The maximum of a map's first `n` entries: not read yet

The procedure reads `nums[0]` and `nums[i]`, applications of `select`. Every statement has an
execution, since the model of the runtime factory interprets `select`, so the rules apply and
the verification conditions are generated. The lifting has no lemma for `select`, though, so a
condition that reads the map stays an evaluation; the invariant `above` at the entry of the loop
is pinned below as it is left. The procedure becomes provable once the lifting reads maps. -/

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

/--
error: left unread:
case above
F : Core.Expression.Factory
n : Int
hnonempty : n > 0
σ' : Core.CoreStore
⊢ Lambda.LExpr.denoteEval F (Imperative.dropVars [] σ')
      ⟪forall __q0 : int :: 0 <= __q0 && __q0 < i ==> max >= select(nums, __q0)⟫ =
    some (Imperative.HasBool.ttVal F)
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple findMaxProg params "findMax" := by
  hoare_contract
  all_goals hoare_vcs
  -- the entry of the loop: its three invariants
  focus hoare_lift
  report_goal above

end Strata.HoareTest
