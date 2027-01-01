/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

/-!
# Array Literal Lowering and Extensional Map Equality (`=~=`)

End-to-end verification tests for array literals (`#[...]`), constant maps (`mapConst<T>(e)`) and
interaction with map extensional equality (`=~=`).

- `Map int T` represents an unbounded, total function over all `int` with no inherent length.
- An array literal `#[e0, e1, ..., en]` lowers to a fixed base map
  (an uninterpreted function with no body `$__array_base : Map int T`) updated at indices 0 through n - 1.
- `mapConst<K>(e)` lowers to a constant map returning `e` everywhere.
- `=~=` checks equality across **all** integer indices (`∀ i : int, m₁[i] == m₂[i]`), not just a bounded prefix.

- All checks run with `useArrayTheory` both `false` (axiomatized) and `true` (native SMT arrays).
-/

open Strata
/--
positive tests for `#[...]` lowering, updates and `=~=`
-/

def array_lit : StrataDDM.Program :=
#strata
program Boole;

type Array := Map int int;

procedure array_lit_pass () returns (){
  var a : Array := #[0, 1, 2, 3, 4];
  assert [lit_elems]: ∀ i : int . i < 5 && i >= 0 ==> a[i] == i;

  var b : Map int bool := #[true, false];
  assert [bool_elems]: b[0] && !(b[1]);

  var x : int := 2;
  var c : Array := #[x * 1, x + 1];
  assert [lit_mix]: c[1] == 3;

  assert [eq_same]: #[0, 1] =~= #[0, 1];
  assert [update_lit]: #[1,2,3][1 := 9] =~= #[1,9,3];

  assert [not_eq]: #[1,2][1] != #[1,3][1];
};

procedure array_const () returns (){
  // constant array / map
  var a_const : Array := mapConst<int>(1);
  assert [const_elems]: ∀ i : int . a_const[i] == 1;

  assert [const_upd]: mapConst<int>(0)[0 := 5] =~= mapConst<int>(0)[0 := 5];

  var m : Map bool int := mapConst<bool>(42);
  assert [const_bool]: m[true] == 42 && m[false] == 42;
};

procedure nested_array () {
  var grid : Map int (Map int int) := #[#[1, 2], #[3, 4]];
  assert [nested_comp]: grid[0][1] == 2;
};

#end

theorem array_lit_correct : Strata.smtVCsCorrectBoole array_lit := by
  gen_smt_vcs_boole
  all_goals grind

/--
info:
Obligation: lit_elems
Property: assert
Result: ✅ pass

Obligation: bool_elems
Property: assert
Result: ✅ pass

Obligation: lit_mix
Property: assert
Result: ✅ pass

Obligation: eq_same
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

Obligation: const_upd
Property: assert
Result: ✅ pass

Obligation: const_bool
Property: assert
Result: ✅ pass

Obligation: nested_comp
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" array_lit (options := {Core.VerifyOptions.quiet with useArrayTheory := false})

/--
info:
Obligation: lit_elems
Property: assert
Result: ✅ pass

Obligation: bool_elems
Property: assert
Result: ✅ pass

Obligation: lit_mix
Property: assert
Result: ✅ pass

Obligation: eq_same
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

Obligation: const_upd
Property: assert
Result: ✅ pass

Obligation: const_bool
Property: assert
Result: ✅ pass

Obligation: nested_comp
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" array_lit (options := {Core.VerifyOptions.quiet with useArrayTheory := true})

/-!
# Behavior of arrays modeled as maps
 `Map int T` has no length, and `=~=` compares every integer index.
  Out-of-bounds indices are provably equal across literals but concrete values are unspecified:
- `non_det1`, `upd_nondet`, `base_neq`: Unprovable (`fail`/`unknown`) because
  `var` maps are unconstrained outside explicitly updated indices
-  `eq_oob`, `neq_lit`, `neg_oob`, and `oob_unspec`: outside `0..n-1`, a literal holds the
  value of the shared, unspecified base map `$__array_base`
- `prefix_ptwise`, `prefix_const`: pointwise equality at written indices succeeds.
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
  assert [base_neq]: c =~= #[1];
};

// out of range indices of a literal hold a fixed but unspecified value
procedure array_oob_comp () returns (){
  assert [eq_oob]: #[5,6][2] == #[9][2]; // passes due to elements out of bounds mapping to the same base map
  assert [neq_lit]: #[5,6][0] != #[9][0];
  assert [neg_oob]: #[5, 6][-1] == #[9][-1];
  assert [oob_unspec]: #[0][1] == 0;     // fails, as oob elements are fixed but unspecified
};

// in a procedure of its own: an assertion is assumed by what follows it, and `oob_unspec` implies this one
procedure array_ext_len () returns (){
  assert [neq_ext_len]: #[0] =~= #[0,0];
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
  for l in ["non_det1", "upd_nondet", "base_neq", "oob_unspec", "neq_ext_len"] do
    unless rs.any fun r => r.obligation.label == l && (!r.isSuccess)
    do throw (IO.userError s!"{l} unexpectedly verified")
  for r in rs do
    if !(["non_det1", "upd_nondet", "base_neq", "oob_unspec", "neq_ext_len"].contains r.obligation.label) && ! r.isSuccess
    then throw (IO.userError s!"{r.obligation.label} did not verify")

#eval show IO Unit from do
  let rs ← Strata.Boole.verify "cvc5" nondet_map_equality (options := {Core.VerifyOptions.quiet with useArrayTheory := true})
  for l in ["non_det1", "upd_nondet", "base_neq", "oob_unspec", "neq_ext_len"] do
    unless rs.any fun r => r.obligation.label == l && (!r.isSuccess)
    do throw (IO.userError s!"{l} unexpectedly verified")
  for r in rs do
    if !(["non_det1", "upd_nondet", "base_neq", "oob_unspec", "neq_ext_len"].contains r.obligation.label) && ! r.isSuccess
    then throw (IO.userError s!"{r.obligation.label} did not verify")



def array_typing_test : StrataDDM.Program :=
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
#eval Strata.Boole.verify "cvc5" array_typing_test (options := .quiet)


/--
error: Expression has type Map int nat when Map int int expected.
-/
#guard_msgs in
def array_typing_test_swap : StrataDDM.Program :=
#strata
program Boole;

procedure bad_lit () returns () {
  var a : Map int int := #[nat_fromInt(2), 1];
};

#end

-- empty array literals with `#[]` not possible, as type is inferred from the first element
/--
error: unexpected token ']';
-/
#guard_msgs (substring := true) in
def empty_array_lit : StrataDDM.Program :=
#strata program Boole;

procedure empty_lit (){
  var a : Map int int := #[];
};

#end

def lit_in_axiom : StrataDDM.Program :=
#strata program Boole;

axiom [ax]: #[1, 2][2] == 42;

procedure a () {
  assert [t]: #[1, 2][2] == 42;
};

#end
/--info:
Obligation: t
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" lit_in_axiom (options := .quiet)

theorem lit_in_axiom_correct : Strata.smtVCsCorrectBoole lit_in_axiom := by
  gen_smt_vcs_boole
  all_goals grind
