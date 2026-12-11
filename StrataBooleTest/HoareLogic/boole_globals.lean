/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Reflect.Boole
import StrataBoole.HoareLogic.Delab
import StrataBoole.HoareLogic.Hoare.Tactic

/-! # Two results, a modified global and `old` across a loop, from Boole

`returns (count: int, last: int)` gives two `out` parameters, `modifies total` makes the global
an `inout` parameter with an `old total` snapshot, and the loop writes the global. The frame
carries `old total` and `n` through the loop. -/

namespace Strata.BooleTest

def globalsPgm : StrataDDM.Program :=
#strata
program Boole;

var total : int;

procedure addAll (n: int) returns (count: int, last: int)
spec {
  modifies total;
  requires (n >= 0);
  ensures [cnt]: (count == n);
  ensures [tot]: (total == old(total) + n);
  ensures [lst]: (last == n);
}
{
  count := 0;
  last := 0;
  while (count < n)
    invariant [c]: (0 <= count && count <= n)
    invariant [t]: (total == old(total) + count)
    invariant [l]: (last == count)
  {
    total := total + 1;
    count := count + 1;
    last := count;
  }
};
#end

boole_reflect globalsPgm

theorem addAll_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple globalsPgm_ast params "addAll" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals omega

/-- info: 'Strata.BooleTest.addAll_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms addAll_contract

end Strata.BooleTest
