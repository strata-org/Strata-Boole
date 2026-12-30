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

A call of a procedure without a body assumes every `ensures` of the callee, the `free` ones
included, as the solver path does. `Twice` needs the `free ensures` of `Inc`, and its contract
is proved.

A `free requires` is where the two paths differ: the rule for a call asks for every `requires`
of the callee, so `Use` has a goal for the `free requires` of `Inc`, which the solver path does
not check. Its own `ensures` follows from the `free ensures` of `Inc` and leaves no goal. -/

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

procedure Twice (n : int) returns (m : int)
spec {
  requires [range]: 0 <= n && n <= 5;
  ensures [res]: m >= 2;
}
{
  call m := Inc(n);
};
#end

boole_prove freePgm Keep
boole_prove freePgm Twice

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
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple freePgm_ast params "Use" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

/-! The solver path: one obligation for `Keep`; for `Use` and for `Twice`, the `requires` of
`Inc` that is not `free`, and their `ensures`, which passes. -/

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

Obligation: $__callElimAssert_small_9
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

/-- info: 'Strata.BooleTest.Free.freePgm.Twice_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms freePgm.Twice_contract

end Strata.BooleTest.Free
