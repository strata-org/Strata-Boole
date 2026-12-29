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

procedure seq_literal ()
{
  var l : Sequence int := [0,1,2,3];
  var l' : Sequence int := Sequence.of_int[0, 1, 2, 3];
  assert [eq]: l == l';
  assert [length]: Sequence.length(l) == 4;
  assert [sel_first]: Sequence.select([0, 1, 2, 3], 3) == 3;
  assert [sel_last]: Sequence.select([0, 1, 2, 3], 0) == 0;

  // interaction with updates
  var l_updated : Sequence int := Sequence.update(l, 1, 99);
  assert [update_val]: Sequence.select(l_updated, 1) == 99;
  assert [update_unchanged]: Sequence.select(l_updated, 0) == 0;
  assert [update_length]: Sequence.length(l_updated) == 4;
};

//--
// taking the type of the Sequence from the first Sequence element enables cerating polymorphic sequence literals
//-/
procedure typed_seq_lit <T>(elem1 : T, elem2 : T) returns (r : Sequence T)
spec{
  ensures [post_len]: Sequence.length(r) == 2;
  ensures [post_sel0]: Sequence.select(r, 0) == elem1;
  ensures [post_sel1]: Sequence.select(r, 1) == elem2;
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

procedure seq_oob_fail ()
{
  var l : Sequence int := [10, 20];
  assert [oob_read]: Sequence.select(l, 2) == 0; //fails
};

#end

/--info:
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

Obligation: assert_oob_read_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ❌ fail

Obligation: oob_read
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" sequence_literal (options := .quiet)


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
