/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # `assert` and `check`, from Boole

Each is proved where it stands and leaves one goal, as each `ensures` does. -/

namespace Strata.BooleTest.Check

def checkPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Checked (n : int) returns (m : int)
spec {
  requires [pos]: n >= 0;
  ensures [res]: m > 0;
}
{
  check [seen]: n + 2 > 1;
  assert [kept]: n + 1 > 0;
  m := n + 1;
};
#end

boole_prove checkPgm Checked

open Lean Elab Tactic in
/-- Log the name of every goal. -/
elab "goal_names" : tactic => do
  logInfo m!"{← (← getGoals).mapM (·.getTag)}"

/-- info: [seen, kept, res] -/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple checkPgm_ast params "Checked" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  goal_names
  all_goals omega

/-- info: 'Strata.BooleTest.Check.checkPgm.Checked_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkPgm.Checked_contract

end Strata.BooleTest.Check
