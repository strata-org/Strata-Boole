/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

open Strata

def matrix_transpose_example : StrataDDM.Program :=
#strata
program Boole;

type Matrix := Map int (Map int int);

procedure matrix_transpose (A: Matrix, m: int, n: int) returns (B: Matrix)
{
  var j: int;

  for i: int := 0 to (m - 1)
  {
    j := 0;
    while (j < n)
    {
      // Array assignment is parsed as regular assignment over recursive LHS
      // indexing (`arr[i][j]... := v`).
      // Lowering recursively nests map `select`/`update`, so any index depth works.
      B[i][j] := A[j][i];
      j := j + 1;
    }
  }
};
#end

/-- info: -/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" matrix_transpose_example (options := .quiet)

theorem matrix_transpose_smt_vcs_correct : Strata.smtVCsCorrectBoole matrix_transpose_example := by
  gen_smt_vcs_boole
  all_goals (try grind)


def repeat_init_example_pass : StrataDDM.Program :=
#strata
program Boole;

type Array := Map int int;

procedure repeat_init_example_pass () returns (){
  var a : Array := #[0, 1, 2, 3, 4];
  assert ∀ i : int . i < 5 && i >= 0 ==> a[i] == i;

  assert (#[0, 1] =~= #[0, 1]);
  assert (#[0] =~= #[0, 0, 0]);
  assert (#[1,2,3][1 := 9] =~= #[1,9,3]);

  // constant array / map
  var a_const : Array := #[1];
  assert ∀ i : int . a_const[i] == 1;


  var c : Map int int;
  c[0] := 1;
  assert c[0] == #[1][0];
};

#end

theorem repeat_init_example_correct : Strata.smtVCsCorrectBoole repeat_init_example_pass := by
  gen_smt_vcs_boole
  all_goals (try grind)

/--
info:
Obligation: assert_0_1119
Property: assert
Result: ✅ pass

Obligation: assert_1_1175
Property: assert
Result: ✅ pass

Obligation: assert_2_1207
Property: assert
Result: ✅ pass

Obligation: assert_3_1239
Property: assert
Result: ✅ pass

Obligation: assert_4_1339
Property: assert
Result: ✅ pass

Obligation: assert_5_1418
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" repeat_init_example_pass (options := {Core.VerifyOptions.quiet with useArrayTheory := false})

/--
info:
Obligation: assert_0_1119
Property: assert
Result: ✅ pass

Obligation: assert_1_1175
Property: assert
Result: ✅ pass

Obligation: assert_2_1207
Property: assert
Result: ✅ pass

Obligation: assert_3_1239
Property: assert
Result: ✅ pass

Obligation: assert_4_1339
Property: assert
Result: ✅ pass

Obligation: assert_5_1418
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" repeat_init_example_pass (options := {Core.VerifyOptions.quiet with useArrayTheory := true})

