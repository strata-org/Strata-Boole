/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # `free` clauses

A `free ensures` of a procedure is not checked on its body: it gives no goal, as it gives no
obligation on the solver path. `Keep` has one that its body does not meet, and its contract is
proved.

At a call the two paths differ. Strata's rule for a call asks for every `requires` of the callee
and gives every `ensures` that is not `free`. So `Use` has a goal for the `free requires` of
`Inc`, which the solver path does not check. Its own `ensures` does not follow, since the
`free ensures` of `Inc` is not a hypothesis; the solver path assumes it. -/

namespace Strata.BooleTest.Free

def freePgm : StrataDDM.Program :=
#strata
program Boole;

procedure Keep (n : int) returns (r : int)
spec {
  ensures [res]: r == n;
  free ensures [given]: r > n;
}
{
  r := n;
};

procedure Inc (x : int) returns (r : int)
spec {
  free requires [given]: x >= 0;
  requires [small]: x <= 100;
  ensures [bigger]: r > x;
  free ensures [two]: r >= 2;
};

procedure Use (n : int) returns (m : int)
spec {
  requires [lo]: n <= 5;
  ensures [res]: m >= 2;
}
{
  call m := Inc(n);
};
#end

boole_prove freePgm Keep

/--
error: unsolved goals
case given
n : Int
hlo : n ≤ 5
⊢ n ≥ 0

case small
n : Int
hlo : n ≤ 5
⊢ n ≤ 100

case res
n : Int
hlo : n ≤ 5
m : Int
hbigger : m > n
⊢ m ≥ 2
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple freePgm_ast params "Use" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

/-! The solver path: one obligation for `Keep`; for `Use`, the `requires` of `Inc` that is not
`free`, and its `ensures`, which passes. -/

/--
info:
Obligation: res
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_small_3
Property: assert
Result: ✅ pass

Obligation: res
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" freePgm (options := .quiet)

/-- info: 'Strata.BooleTest.Free.freePgm.Keep_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms freePgm.Keep_contract

end Strata.BooleTest.Free
