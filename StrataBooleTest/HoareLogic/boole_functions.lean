/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # Functions with a body, from Boole

A function declared before a procedure is an operator of the model, and every model interprets
it as its body. `hoare_vcs` introduces that fact for each such function as the hypothesis
`<name>_def`: an equivalence for a Boolean function, an equation otherwise. The fact needs the
function the procedure's factory finds under the name, which is proved without `native_decide`:
the kernel searches the built-in functions for the names, once per procedure. -/

namespace Strata.BooleTest

def functionsPgm : StrataDDM.Program :=
#strata
program Boole;

function small (x : int) : bool { x < 10 }
function twice (x : int) : int { x + x }
function both (x : int, y : int) : bool { small(x) && small(y) }
function limit () : int { 20 }

procedure doubled (x : int) returns (r : int)
spec {
  requires [sm]: small(x);
  ensures [lt]: r < limit;
}
{
  r := twice(x);
};

procedure pair (x : int, y : int) returns (r : int)
spec {
  requires [b]: both(x, y);
  ensures [lt]: r < limit;
}
{
  r := x + y;
};
#end

boole_reflect functionsPgm

/-! The goal `doubled` leaves, with the definitions of the functions among its hypotheses. -/

/--
error: unsolved goals
case lt
small : Int → Bool
twice : Int → Int
both : Int → Int → Bool
limit x : Int
hsm : small x = true
small_def : ∀ (x : Int), small x = true ↔ x < 10
twice_def : ∀ (x : Int), twice x = x + x
both_def : ∀ (x y : Int), both x y = true ↔ small x = true ∧ small y = true
limit_def : limit = 20
⊢ twice x < limit
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple functionsPgm_ast params "doubled" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

theorem doubled_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple functionsPgm_ast params "doubled" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  rw [twice_def, limit_def]
  have := (small_def x).mp hsm
  omega

/-! `pair` through the one-command pipeline: its finisher uses the definitions. -/

boole_prove functionsPgm pair

/-- info: 'Strata.BooleTest.doubled_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms doubled_contract

/-- info: 'Strata.BooleTest.functionsPgm.pair_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms functionsPgm.pair_contract

end Strata.BooleTest
