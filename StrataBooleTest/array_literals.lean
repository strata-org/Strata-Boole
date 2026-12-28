/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

/-!
# Array Literal Lowering and Extensional Map Equality (`=~=`)

End-to-end verification tests for array literals (`#[...]`) and
interaction with map extensional equality (`=~=`).

- `Map int T` represents an unbounded, total function over all `int` with no inherent length.
- An array literal `#[e0, e1, ..., en]` lowers to a constant map filled with the **first** element `e0` at all indices, updated at indices `0` through `n - 1`
- `#[e]` lowers to a constant map returning `e` everywhere.
- `=~=` checks equality across **all** integer indices (`∀ i : int, m₁[i] == m₂[i]`), not just a bounded prefix.

- All checks run with `useArrayTheory` both `false` (axiomatized) and `true` (native SMT arrays).
-/

open Strata
/--
positive tests for `#[...]` lowering, updates and `=~=`
-/

def repeat_init_example_pass : StrataDDM.Program :=
#strata
program Boole;

type Array := Map int int;

procedure repeat_init_example_pass () returns (){
  var a : Array := #[0, 1, 2, 3, 4];
  assert [lit_elems]: ∀ i : int . i < 5 && i >= 0 ==> a[i] == i;

  assert [eq_same]: #[0, 1] =~= #[0, 1];
  assert [eq_const]: #[0] =~= #[0, 0, 0]; // passes by design, `#[e]` lowers to a constant-valued Map
  assert [eq_const2]: #[1,2] =~= #[1,2,1]; // same here, base map is constant mapping to `1`
  assert [update_lit]: #[1,2,3][1 := 9] =~= #[1,9,3];

  assert [not_eq]: #[1,2][1] != #[1,3][1];

  // constant array / map
  var a_const : Array := #[1];
  assert [const_elems]: ∀ i : int . a_const[i] == 1;
};

#end

theorem repeat_init_example_correct : Strata.smtVCsCorrectBoole repeat_init_example_pass := by
  gen_smt_vcs_boole
  all_goals (try grind)

/--
info:
Obligation: lit_elems
Property: assert
Result: ✅ pass

Obligation: eq_same
Property: assert
Result: ✅ pass

Obligation: eq_const
Property: assert
Result: ✅ pass

Obligation: eq_const2
Property: assert
Result: ✅ pass

Obligation: update_lit
Property: assert
Result: ✅ pass

Obligation: not_eq
Property: assert
Result: ✅ pass

Obligation: const_elems
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" repeat_init_example_pass (options := {Core.VerifyOptions.quiet with useArrayTheory := false})

/--
info:
Obligation: lit_elems
Property: assert
Result: ✅ pass

Obligation: eq_same
Property: assert
Result: ✅ pass

Obligation: eq_const
Property: assert
Result: ✅ pass

Obligation: eq_const2
Property: assert
Result: ✅ pass

Obligation: update_lit
Property: assert
Result: ✅ pass

Obligation: not_eq
Property: assert
Result: ✅ pass

Obligation: const_elems
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" repeat_init_example_pass (options := {Core.VerifyOptions.quiet with useArrayTheory := true})

/-!
 Negative and boundary tests for `=~=` on unconstrained (`var`) maps:
- `non_det1`, `upd_nondet`, `base_neq`: Unprovable (`fail`/`unknown`) because
  `var` maps are unconstrained outside explicitly updated indices.
- `prefix_ptwise`, `prefix_const`: Pointwise equality (`==`) at constrained indices succeeds.
-/
def nondet_map_equality : StrataDDM.Program :=
#strata
program Boole;

procedure nondet_plain () returns () {
  var c : Map int int;
  var d : Map int int;
  assert [non_det1]: c =~= d;
};

procedure nondet_updated () returns () {
  var c : Map int int;
  var d : Map int int;
  c[0] := 1;
  d[0] := 1;
  assert [upd_nondet]: c =~= d;
};

procedure base_map_incompatible () returns (){
  var c : Map int int;
  c[0] := 1;
  assert [base_neq]: c =~= #[0];
};

procedure nondet_prefix () returns () {
  var c : Map int int;
  var d : Map int int;
  c[0] := 1;
  d[0] := 1;
  assert [prefix_ptwise]: c[0] == d[0];                // provable
  assert [prefix_const]: c[0] == #[1][0];              // provable
};

#end

#eval show IO Unit from do
  let rs ← Strata.Boole.verify "cvc5" nondet_map_equality (options := {Core.VerifyOptions.quiet with useArrayTheory := false})
  for l in ["non_det1", "upd_nondet", "base_neq"] do
    unless rs.any fun r => r.obligation.label == l && (!r.isSuccess)
    do throw (IO.userError s!"{l} unexpectedly verified")
  for r in rs do
    if !(["non_det1", "upd_nondet", "base_neq"].contains r.obligation.label) && ! r.isSuccess
    then throw (IO.userError s!"{r.obligation.label} did not verify")

#eval show IO Unit from do
  let rs ← Strata.Boole.verify "cvc5" nondet_map_equality (options := {Core.VerifyOptions.quiet with useArrayTheory := true})
  for l in ["non_det1", "upd_nondet", "base_neq"] do
    unless rs.any fun r => r.obligation.label == l && (!r.isSuccess)
    do throw (IO.userError s!"{l} unexpectedly verified")
  for r in rs do
    if !(["non_det1", "upd_nondet", "base_neq"].contains r.obligation.label) && ! r.isSuccess
    then throw (IO.userError s!"{r.obligation.label} did not verify")



def typechecking_test : StrataDDM.Program :=
#strata
program Boole;

procedure bad_lit () returns () {
  var a : Map int int := #[1,  nat_fromInt(2)];
};

#end

/--
error: ❌ Type checking error.
Procedure 'bad_lit': Impossible to unify (arrow int (Map int int)) with (arrow nat _).
First mismatch: int with nat.
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" typechecking_test (options := .quiet)
