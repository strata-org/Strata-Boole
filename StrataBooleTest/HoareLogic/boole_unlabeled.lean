/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # Clauses written without a label

The lowering labels such a clause `<kind>_<counter>_<offset>`, where the offset is the position
of the clause in the source text. A goal or a hypothesis is named after the label without the
offset, so the names below do not change when the text before a clause does. A `choose` has two
conditions: that a value exists, `choose_<counter>_exists`, and what the chosen value satisfies,
`hchoose_<counter>`.

A label the source writes is its own name, whatever its form: `boole_reflect` records the written
labels, so `lemma_2_1` and `ensures_3_4` in `writtenPgm` are not taken for generated ones. -/

namespace Strata.BooleTest.Unlabeled

def unlabeledPgm : StrataDDM.Program :=
#strata
program Boole;

function bound () : int { 100 }

axiom bound > 0;

procedure Inc (x : int) returns (r : int)
spec {
  requires x >= 0;
  ensures r > x;
};

procedure Use (n : int) returns (m : int)
spec {
  requires n >= 0;
  ensures m > n;
  ensures m > bound;
}
{
  assume n >= bound;
  call m := Inc(n);
  assert m > 0;
};

procedure Pick (x : int) returns (r : int)
spec {
  ensures r >= x;
}
{
  r := ε z : int :: z > x;
};
#end

boole_reflect unlabeledPgm

/-! The goals of `Use`: the `requires` and the first `ensures` are closed by the lifting, the
`assert` and the second `ensures` are left, each named after its clause. -/

/--
error: unsolved goals
case assert_7
bound n : Int
hUse_requires_3 : n ≥ 0
axiom_0 : bound > 0
bound_def : bound = 100
hassume_6 : n ≥ bound
m : Int
hInc_ensures_2 : m > n
⊢ m > 0

case Use_ensures_5
bound n : Int
hUse_requires_3 : n ≥ 0
axiom_0 : bound > 0
bound_def : bound = 100
hassume_6 : n ≥ bound
m : Int
hInc_ensures_2 : m > n
⊢ m > bound
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple unlabeledPgm_ast params "Use" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

boole_prove unlabeledPgm Use

/-! The goals of `Pick`. -/

/--
error: unsolved goals
case choose_9_exists
bound x : Int
axiom_0 : bound > 0
bound_def : bound = 100
⊢ ∃ v, v > x

case Pick_ensures_8
bound x : Int
axiom_0 : bound > 0
bound_def : bound = 100
r : Int
hchoose_9 : r > x
⊢ r ≥ x
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple unlabeledPgm_ast params "Pick" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

/-- info: 'Strata.BooleTest.Unlabeled.unlabeledPgm.Use_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unlabeledPgm.Use_contract

/-! ## Written labels of the generated form -/

def writtenPgm : StrataDDM.Program :=
#strata
program Boole;

function f (x : int) : int;

axiom [lemma_2_1]: f(1) == 1;
axiom [lemma_2_2]: f(2) == 2;

procedure Both (x : int) returns (r : int)
spec {
  ensures [ensures_3_4]: r == 4 + x;
}
{
  r := f(1) + f(2) + x;
};
#end

boole_reflect writtenPgm

/--
error: unsolved goals
case ensures_3_4
f : Int → Int
x : Int
lemma_2_1 : f 1 = 1
lemma_2_2 : f 2 = 2
⊢ f 1 + f 2 + x = 4 + x
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple writtenPgm_ast params "Both" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

end Strata.BooleTest.Unlabeled
