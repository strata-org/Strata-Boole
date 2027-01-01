/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

/-!
# Sequence Literal (`[e0, e1, ... , en]`) Lowering Tests
Verifies elaboration, type inference, and SMT lowering of `[e0, ..., e{n-1}]`
into `Sequence` terms, including boundary checks.

Empty literals `[]` not possible, as type is inferred from first element
-/

open Strata

def sequence_literal : StrataDDM.Program :=
#strata program Boole;

function f() : int;

procedure seq_literal ()
{
  var l : Sequence int := [0,1,2,3];
  var l' : Sequence int := Sequence.of_int[0, 1, 2, 3];
  var l'' : Sequence int := [0];
  var x : int;
  var l_mix : Sequence int := [0 + 1, f(), x + 1];
  assert [sel_mix]: Sequence.select(l_mix, 1) == f();
  assert [sel_mix2]: Sequence.select(l_mix, 2) == x + 1;

  var l_bool : Sequence bool := [false, true, x == 2];
  assert [sel_bool]: Sequence.select(l_bool, 1);
  assert [sel_bool2]: Sequence.select(l_bool, 2) == (x == 2);

  var l_bitvec : Sequence (bv W32) := [bv{32}(1116352408), bv{32}(1899447441), bv{32}(3049323471)];
  assert [sel_bv]: Sequence.select(l_bitvec, 0) == bv{32}(1116352408);

  // workarounds for optional label syntax clash
  assert ([1] == [1]);
  assert [lbl]: [x] == [x];

  assert [sel_sing]: Sequence.select(l'', 0) == 0;
  assert [eq]: l == l';
  assert [length]: Sequence.length(l) == 4;
  assert [sel_first]: Sequence.select([0, 1, 2, 3], 0) == 0;
  assert [sel_last]: Sequence.select([0, 1, 2, 3], 3) == 3;

  // interaction with updates
  var l_updated : Sequence int := Sequence.update(l, 1, 99);
  assert [update_val]: Sequence.select(l_updated, 1) == 99;
  assert [update_unchanged]: Sequence.select(l_updated, 0) == 0;
  assert [update_length]: Sequence.length(l_updated) == 4;

  // length and elements are part of equality
  assert [neq]: [1,2] != [1,2,3];
  assert [neq2]: [1,2] != [1,3];
};


// taking the type of the Sequence from the first Sequence element enables polymorphic sequence literals
procedure typed_seq_lit <T>(elem1 : T, elem2 : T) returns (r : Sequence T)
spec{
  ensures [post_len]: Sequence.length(r) == 2;
  ensures [post_sel0]: Sequence.select(r, 0) == elem1;
  ensures [post_sel1]: Sequence.select(r, 1) == elem2;
  ensures [post_eq]: r == [elem1, elem2];
}
{
  var l : Sequence T := [elem1, elem2];
  assert [length]: Sequence.length(l) == 2;
  assert [select0]: Sequence.select(l, 0) == elem1;
  assert [select1]: Sequence.select(l, 1) == elem2;
  r := l;
};


// Nested sequences
procedure nested_seq_lit <T>(x : T, y : T)
{
  var nested : Sequence (Sequence T) := [[x], [y, x]];
  assert [outer_len]: Sequence.length(nested) == 2;
  assert [inner_len0]: Sequence.length(Sequence.select(nested, 0)) == 1;
  assert [inner_len1]: Sequence.length(Sequence.select(nested, 1)) == 2;
  assert [nested_sel]: Sequence.select(Sequence.select(nested, 1), 0) == y;
};
#end

/--
info:
Obligation: assert_sel_mix_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: sel_mix
Property: assert
Result: ✅ pass

Obligation: assert_sel_mix2_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: sel_mix2
Property: assert
Result: ✅ pass

Obligation: assert_sel_bool_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: sel_bool
Property: assert
Result: ✅ pass

Obligation: assert_sel_bool2_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: sel_bool2
Property: assert
Result: ✅ pass

Obligation: assert_sel_bv_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: sel_bv
Property: assert
Result: ✅ pass

Obligation: assert_0_1208
Property: assert
Result: ✅ pass

Obligation: lbl
Property: assert
Result: ✅ pass

Obligation: assert_sel_sing_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: sel_sing
Property: assert
Result: ✅ pass

Obligation: eq
Property: assert
Result: ✅ pass

Obligation: length
Property: assert
Result: ✅ pass

Obligation: assert_sel_first_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: sel_first
Property: assert
Result: ✅ pass

Obligation: assert_sel_last_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: sel_last
Property: assert
Result: ✅ pass

Obligation: init_calls_Sequence.update_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: assert_update_val_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: update_val
Property: assert
Result: ✅ pass

Obligation: assert_update_unchanged_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: update_unchanged
Property: assert
Result: ✅ pass

Obligation: update_length
Property: assert
Result: ✅ pass

Obligation: neq
Property: assert
Result: ✅ pass

Obligation: neq2
Property: assert
Result: ✅ pass

Obligation: typed_seq_lit_post_post_sel0_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: typed_seq_lit_post_post_sel1_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: length
Property: assert
Result: ✅ pass

Obligation: assert_select0_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: select0
Property: assert
Result: ✅ pass

Obligation: assert_select1_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: select1
Property: assert
Result: ✅ pass

Obligation: post_len
Property: assert
Result: ✅ pass

Obligation: post_sel0
Property: assert
Result: ✅ pass

Obligation: post_sel1
Property: assert
Result: ✅ pass

Obligation: post_eq
Property: assert
Result: ✅ pass

Obligation: outer_len
Property: assert
Result: ✅ pass

Obligation: assert_inner_len0_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: inner_len0
Property: assert
Result: ✅ pass

Obligation: assert_inner_len1_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: inner_len1
Property: assert
Result: ✅ pass

Obligation: assert_nested_sel_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: assert_nested_sel_calls_Sequence.select_1
Property: out-of-bounds access check
Result: ✅ pass

Obligation: nested_sel
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" sequence_literal (options := .quiet)

example : Strata.smtVCsCorrectBoole sequence_literal := by
  gen_smt_vcs_boole
  all_goals grind


def seq_literal_neg : StrataDDM.Program :=
#strata program Boole;

procedure seq_oob_fail ()
{
  var l : Sequence int := [10, 20];
  assert [oob_read]: Sequence.select(l, 2) == 0;
};

#end
#eval show IO Unit from do
  let rs ← Strata.Boole.verify "cvc5" seq_literal_neg (options :=.quiet)
  for l in ["oob_read", "assert_oob_read_calls_Sequence.select_0"] do
    unless rs.any fun r => r.obligation.label == l && (!r.isSuccess)
    do throw (IO.userError s!"{l} unexpectedly verified")
  for r in rs do
    if !(["oob_read", "assert_oob_read_calls_Sequence.select_0"].contains r.obligation.label) && ! r.isSuccess
    then throw (IO.userError s!"{r.obligation.label} did not verify")


-- type error caught by Core's type check
def typechecking_test : StrataDDM.Program :=
#strata
program Boole;

procedure bad_lit () returns () {
  var a : Sequence int := [1,  nat_fromInt(2)];
};

#end
/--
error: ❌ Type checking error.
Procedure 'bad_lit': Impossible to unify (arrow int (Sequence int)) with (arrow nat _).
First mismatch: int with nat.
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" typechecking_test (options := .quiet)


-- type error caught by DDM elaborator
/--
error: Expression has type Sequence nat when Sequence int expected.
-/
#guard_msgs in
def typechecking_test_swapped : StrataDDM.Program :=
#strata
program Boole;

procedure bad_lit2 () returns () {
  var a : Sequence int := [nat_fromInt(2), 1];
};
#end


/--
  Test that sequence literal syntax does not clash with existing array access
-/
def syntax_compat : StrataDDM.Program :=
#strata
program Boole;

procedure syntax_compatibility () returns () {
  var a : Map int int;
  a[0] := 1;
  var b : Map int int := a[1 := 2];
  assert [compat]: b[0] == Sequence.select([a[0]], 0);
};

#end

/--info:
Obligation: assert_compat_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: compat
Property: assert
Result: ✅ pass-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" syntax_compat (options := .quiet)


-- A literal cannot start a statement that has an optional label.
-- avoid this issue with `assert ([x] == [x]);`
/--
error: unexpected token ']'; expected ']:'
-/
#guard_msgs in
def syntax_incompat : StrataDDM.Program :=
#strata
program Boole;

procedure syntax_incompatibility () returns () {
  assert [x] == [x];
};

#end
