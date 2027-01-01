/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Pipeline

/-! # One rule at a time

`hoare_contract` opens a contract and walks the whole body. The tactics `hoare_block`,
`hoare_ite`, `hoare_loop` and `hoare_call` apply the rule of one statement, and `hoare_wp` walks
what is left. Here each contract is opened by hand and the first steps are taken one rule at a
time. Each rule is also applied to a statement of another kind, where it fails. -/

namespace Strata.BooleTest.SingleRules

def rulesPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Inc (x : int) returns (r : int)
spec {
  ensures [bigger]: r > x;
};

procedure Abs (n : int) returns (m : int)
spec {
  ensures [nonneg]: m >= 0;
}
{
  if (n >= 0) {
    m := n;
  } else {
    m := 0 - n;
  }
};

procedure Reach (n : int) returns (m : int)
spec {
  ensures [reached]: m >= n;
}
{
  while (m < n)
  {
    m := m + 1;
  }
};

procedure Next (n : int) returns (m : int)
spec {
  ensures [res]: m > n;
}
{
  call m := Inc(n);
};
#end

boole_reflect rulesPgm

/-- Open the contract of a procedure with a body: the triple of the body, a block. -/
macro "open_contract" : tactic => `(tactic| (
  refine Strata.Hoare.contract_intro _ _ _ _ _ (by rfl) (by rfl) (by decide +kernel) (fun F => ?_)
  apply Strata.Hoare.vc_entry))

/-- `hoare_wp` alone walks the whole body. -/
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple rulesPgm_ast params "Abs" := by
  open_contract
  hoare_wp
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals omega

/-- The body is a block in a block; then the `if`, by its rule. -/
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple rulesPgm_ast params "Abs" := by
  open_contract
  hoare_block
  hoare_block
  hoare_ite
  hoare_wp
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals omega

/-- The loop, by its rule. The invariant is the typed binding of `m`, which the body writes. -/
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple rulesPgm_ast params "Reach" := by
  open_contract
  hoare_block
  hoare_block
  hoare_loop
  hoare_wp
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals omega

/-- The call, by its rule. -/
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple rulesPgm_ast params "Next" := by
  open_contract
  hoare_block
  hoare_block
  hoare_call
  hoare_wp
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals omega

/-! A rule on a statement of another kind fails, and says what it expected. -/

/-- error: hoare: not a block -/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple rulesPgm_ast params "Abs" := by
  open_contract
  hoare_block
  hoare_block
  hoare_block

/-- error: hoare: not a loop -/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple rulesPgm_ast params "Abs" := by
  open_contract
  hoare_block
  hoare_block
  hoare_loop

/-- error: hoare: not a call -/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple rulesPgm_ast params "Abs" := by
  open_contract
  hoare_block
  hoare_block
  hoare_call

/-- error: hoare: not an if -/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple rulesPgm_ast params "Reach" := by
  open_contract
  hoare_block
  hoare_block
  hoare_ite

end Strata.BooleTest.SingleRules
