/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # Calls, from Boole

A Boole procedure declared without a body is lowered to an abstract procedure: its contract is
trusted, and a call of it is read through that contract. `Twice` calls `Inc` twice; the result of
the first call is the argument of the second. `Inc` itself meets its contract by definition. -/

namespace Strata.BooleTest

def callPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Inc (x : int) returns (r : int)
spec {
  requires [nonneg]: x >= 0;
  ensures [bigger]: r > x;
};

procedure Twice (n : int) returns (m : int)
spec {
  requires [pos]: n >= 0;
  ensures [res]: m > n;
}
{
  var t : int;
  call t := Inc(n);
  call m := Inc(t);
};
#end

boole_reflect callPgm

example : Inc_ast.body = .abstract := rfl

boole_prove callPgm Inc
boole_prove callPgm Twice

/-- info: 'Strata.BooleTest.Inc_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inc_contract

/-- info: 'Strata.BooleTest.Twice_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Twice_contract

end Strata.BooleTest
