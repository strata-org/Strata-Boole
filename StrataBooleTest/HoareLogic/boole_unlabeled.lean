/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # Clauses written without a label

The lowering labels such a clause `<kind>_<counter>_<offset>`, where the offset is the position
of the clause in the source text. A goal or a hypothesis is named after the label without the
offset, so the names below do not change when the text before a clause does. -/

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
m : Int
hInc_ensures_2 : m > n
hassume_6 : n ≥ bound
⊢ m > 0

case Use_ensures_5
bound n : Int
hUse_requires_3 : n ≥ 0
axiom_0 : bound > 0
bound_def : bound = 100
m : Int
hInc_ensures_2 : m > n
hassume_6 : n ≥ bound
⊢ m > bound
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple unlabeledPgm_ast params "Use" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

boole_prove unlabeledPgm Use

/-- info: 'Strata.BooleTest.Unlabeled.unlabeledPgm.Use_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unlabeledPgm.Use_contract

end Strata.BooleTest.Unlabeled
