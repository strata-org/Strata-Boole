/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline
import Smt
import Smt.Real

/-! # Closing the conditions with `smt`, from Boole

`hoare_lift` leaves each condition as a goal about uninterpreted types and functions: a type of
the program other than `int`, `bool` and the bitvectors is a type variable, and a function of
the program, or a built-in one with no Lean operation here, is a function variable named after
it. The definitions of the functions and the axioms are hypotheses. `smt [*]` sends the goal with
all its hypotheses to cvc5 and replays the proof in Lean, so the theorem depends on no axiom
beyond the three standard ones. -/

namespace Strata.BooleTest

def smtPgm : StrataDDM.Program :=
#strata
program Boole;

type Scalar := Sequence (bv W8);
function small (x : int) : bool { x < 10 }
function twice (x : int) : int { x + x }
function weight (s : Scalar, j : int) : int;
function limit () : int { 20 }

procedure bounded (x : int, s : Scalar) returns (r : int)
spec {
  requires [sm]: small(x);
  requires [len]: Sequence.length(s) == 32;
  requires [all]: forall j : int :: 0 <= j && j < Sequence.length(s) ==> weight(s, j) >= 0;
  ensures [lt]: r < limit;
  ensures [last]: r <= r + weight(s, 31);
}
{
  r := twice(x);
};
#end

boole_reflect smtPgm

/-! The goals as `hoare_lift` leaves them. -/

/--
error: unsolved goals
case lt
Sequence_bv8 : Type
inst : Nonempty Sequence_bv8
small : ℤ → Bool
Sequence.length : Sequence_bv8 → ℤ
weight : Sequence_bv8 → ℤ → ℤ
twice : ℤ → ℤ
limit x : ℤ
s : Sequence_bv8
hsm : small x = true
hlen : Sequence.length s = 32
hall : ∀ (v : ℤ), 0 ≤ v ∧ v < Sequence.length s → weight s v ≥ 0
small_def : ∀ (x : ℤ), small x = true ↔ x < 10
twice_def : ∀ (x : ℤ), twice x = x + x
limit_def : limit = 20
s_length : 0 ≤ Sequence.length s
⊢ twice x < limit
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple smtPgm_ast params "bounded" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  case last => smt [*]

theorem bounded_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple smtPgm_ast params "bounded" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

/-- info: 'Strata.BooleTest.bounded_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bounded_contract

end Strata.BooleTest
