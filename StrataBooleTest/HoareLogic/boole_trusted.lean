/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # A procedure without a body is trusted

A Boole procedure declared without a body is lowered to an abstract procedure. Its `ensures` are
assumed at every call and never checked; its `requires` are still checked at every call.

- `Inc` has no body. `Relies` proves its own `ensures` from the one `Inc` promises.
- `Unmet` calls `Inc` without establishing `nonneg`: that goal is left, and it cannot be proved.
- `Never` promises what no body can deliver. Its contract holds all the same, and `Absurd`, which
  calls it, proves `0 == 1`.

The solver path reads the program the same way. -/

namespace Strata.BooleTest.Trusted

def trustedPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Inc (x : int) returns (r : int)
spec {
  requires [nonneg]: x >= 0;
  ensures [bigger]: r > x;
};

procedure Relies (n : int) returns (m : int)
spec {
  requires [pos]: n >= 0;
  ensures [res]: m > n;
}
{
  call m := Inc(n);
};

procedure Unmet (n : int) returns (m : int)
spec {
  ensures [res]: m > n;
}
{
  call m := Inc(n);
};

procedure Never (x : int) returns (r : int)
spec {
  ensures [impossible]: r > r;
};

procedure Absurd () returns (r : int)
spec {
  ensures [res]: 0 == 1;
}
{
  call r := Never(0);
};
#end

boole_reflect trustedPgm

example : trustedPgm.Inc_ast.body = .abstract := rfl
example : trustedPgm.Never_ast.body = .abstract := rfl

/-! ## The `ensures` of a procedure without a body are assumed -/

/--
info: boole_prove: `Inc` has no body; its contract is trusted, and the theorem holds by the definition of the triple
-/
#guard_msgs in
boole_prove trustedPgm Inc
boole_prove trustedPgm Relies
/--
info: boole_prove: `Never` has no body; its contract is trusted, and the theorem holds by the definition of the triple
-/
#guard_msgs in
boole_prove trustedPgm Never
boole_prove trustedPgm Absurd

/-- info: 'Strata.BooleTest.Trusted.trustedPgm.Absurd_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trustedPgm.Absurd_contract

/-! ## Its `requires` are checked at the call -/

/--
error: unsolved goals
case nonneg
n : Int
⊢ n ≥ 0
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple trustedPgm_ast params "Unmet" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

/-! ## The solver path

No obligation checks `bigger` or `impossible`. The call in `Unmet` fails its `requires`. -/

/--
info:
Obligation: $__callElimAssert_nonneg_2
Property: assert
Result: ✅ pass

Obligation: res
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_nonneg_6
Property: assert
Result: ❌ fail

Obligation: res
Property: assert
Result: ✅ pass

Obligation: res
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" trustedPgm (options := .quiet)

end Strata.BooleTest.Trusted
