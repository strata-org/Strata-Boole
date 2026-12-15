/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # `exit`, from Boole

The lowering wraps a procedure body in a block named after the procedure, and `exit p` leaves
it: a `return`. The postcondition is asked at the `exit`, and the statements after it are not
run (`last`, `skipRest`). A block inside the body may end in an `exit` of its own, and other
statements may follow the block (`inner`). An `exit` inside a branch or a loop that leaves an
enclosing block is outside the fragment: Strata has no rule for a statement list that continues
after a statement that may escape (`escape`). -/

namespace Strata.BooleTest

def exitPgm : StrataDDM.Program :=
#strata
program Boole;

procedure last (x: int) returns (r: int)
spec {
  ensures [same]: (r == x);
}
{
  r := x;
  exit last;
};

procedure skipRest (x: int) returns (r: int)
spec {
  ensures [same]: (r == x);
}
{
  r := x;
  exit skipRest;
  r := x + 1;
};

procedure inner (x: int) returns (r: int)
spec {
  ensures [two]: (r == x + 2);
}
{
  r := x;
  A: {
    r := r + 1;
    exit A;
  }
  r := r + 1;
};

procedure escape (x: int) returns (r: int)
spec {
  ensures [same]: (r == x);
}
{
  r := x;
  if (x > 0) { exit escape; }
  r := x;
};
#end

boole_prove exitPgm last
boole_prove exitPgm skipRest
boole_prove exitPgm inner

/--
error: hoare: an `exit` leaves
  ⟦if (x > 0) { exit escape }⟧
Supported: an `exit` that leaves no loop body and no statement that others follow.
-/
#guard_msgs in
boole_prove exitPgm escape

/-- info: 'Strata.BooleTest.exitPgm.last_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exitPgm.last_contract

/-- info: 'Strata.BooleTest.exitPgm.skipRest_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exitPgm.skipRest_contract

/-- info: 'Strata.BooleTest.exitPgm.inner_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exitPgm.inner_contract

end Strata.BooleTest
