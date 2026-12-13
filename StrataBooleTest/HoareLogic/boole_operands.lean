/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline
import Smt

/-! # Operators with three operands or more

A constructor with three fields or more, and a declared function with three parameters or more,
are lifted to the Lean function applied to all operands. The lifted goals are pinned. -/

namespace Strata.BooleTest.Operands

def operandsPgm : StrataDDM.Program :=
#strata
program Boole;

datatype Pt {
  Pt_ctor(x : int, y : int, z : int)
};

function pick (a : int, b : int, c : int, d : int) : int;

procedure Mk (a : int, b : int, q : Pt) returns (p : Pt)
spec {
  requires [given]: q == Pt_ctor(a, b, a);
  ensures [mk]: Pt_ctor(a, b, a) == p;
}
{
  p := q;
};

procedure Pick (a : int, b : int, n : int) returns (r : int)
spec {
  requires [given]: n == pick(a, b, b, a);
  ensures [picked]: pick(a, b, b, a) == r;
}
{
  r := n;
};
#end

boole_reflect operandsPgm

/--
trace: case mk
Pt : Type
inst : Nonempty Pt
Pt_ctor : Int → Int → Int → Pt
a b : Int
q : Pt
hgiven : q = Pt_ctor a b a
⊢ Pt_ctor a b a = q
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple operandsPgm_ast params "Mk" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals smt [*]

/--
trace: case picked
pick : Int → Int → Int → Int → Int
a b n : Int
hgiven : n = pick a b b a
⊢ pick a b b a = n
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple operandsPgm_ast params "Pick" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals smt [*]

end Strata.BooleTest.Operands
