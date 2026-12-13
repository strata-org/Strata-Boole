/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline
import Smt

/-! # Equality at a type other than `int` and `bool`

`a == b` between two sequences, two values of an abstract type or two values of a datatype is
lifted to the Lean equality of the two values. Each program below calls a procedure whose
contract states such an equality and passes it on. The proofs need more than the default
heartbeats. -/

namespace Strata.BooleTest.Equality

def seqEqPgm : StrataDDM.Program :=
#strata
program Boole;

procedure SeqEq (a : Sequence (bv W8), b : Sequence (bv W8)) returns (c : bool)
spec {
  ensures [eq]: c == (a == b);
};

procedure UseSeqEq (a : Sequence (bv W8), b : Sequence (bv W8)) returns (r : bool)
spec {
  ensures [res]: r == (a == b);
}
{
  call r := SeqEq(a, b);
};
#end

boole_reflect seqEqPgm

set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple seqEqPgm_ast params "UseSeqEq" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

def abstractEqPgm : StrataDDM.Program :=
#strata
program Boole;

type Flag;

procedure FlagEq (a : Flag, b : Flag) returns (c : bool)
spec {
  ensures [eq]: c == (a == b);
};

procedure UseFlagEq (a : Flag, b : Flag) returns (r : bool)
spec {
  ensures [res]: r == (a == b);
}
{
  call r := FlagEq(a, b);
};
#end

boole_reflect abstractEqPgm

set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple abstractEqPgm_ast params "UseFlagEq" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

def datatypeEqPgm : StrataDDM.Program :=
#strata
program Boole;

datatype Pt {
  Pt_ctor(x : int, y : int)
};

procedure PtEq (a : Pt, b : Pt) returns (c : bool)
spec {
  ensures [eq]: c == (a == b);
};

procedure UsePtEq (a : Pt, b : Pt) returns (r : bool)
spec {
  ensures [res]: r == (a == b);
}
{
  call r := PtEq(a, b);
};
#end

boole_reflect datatypeEqPgm

set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple datatypeEqPgm_ast params "UsePtEq" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]


/-! The same shape at `int`, where the equality is read by the built-in rule. -/

def intEqPgm : StrataDDM.Program :=
#strata
program Boole;

procedure IntEq (a : int, b : int) returns (c : bool)
spec {
  ensures [eq]: c == (a == b);
};

procedure UseIntEq (a : int, b : int) returns (r : bool)
spec {
  ensures [res]: r == (a == b);
}
{
  call r := IntEq(a, b);
};
#end

boole_reflect intEqPgm

example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple intEqPgm_ast params "UseIntEq" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

/-! ## Where the equality stands

As the guard of a conditional, under a negation, compared with a Boolean, and as an operand of
`<==>`. A guard is read as the proposition `a = b`. The function `pick` has such a guard in its
body, and its definition is a hypothesis of every procedure after it, also of one that does not
mention it (`Other`). `smt` does not prove the goal `negated`, which `grind` closes. -/

def placesPgm : StrataDDM.Program :=
#strata
program Boole;

type Flag;

function pick (a : Flag, b : Flag) : int { if a == b then 1 else 2 }

procedure Guard (a : Flag, b : Flag, n : int) returns (r : int)
spec {
  requires [given]: n == (if a == b then 1 else 2);
  ensures [guard]: (if a == b then 1 else 2) == r;
  ensures [negated]: r == (if !(a == b) then 2 else 1);
  ensures [picked]: r == pick(a, b);
}
{
  r := n;
};

procedure Compared (a : Flag, b : Flag, q : bool) returns (r : bool)
spec {
  requires [given]: q == ((a == b) == true);
  ensures [compared]: ((a == b) == true) == r;
}
{
  r := q;
};

procedure Equiv (a : Flag, b : Flag, c : Flag) returns (r : bool)
spec {
  requires [given]: (b == c) <==> (a == b);
  ensures [equiv]: (a == b) <==> (b == c);
}
{
  r := true;
};

procedure Other (x : int) returns (r : int)
spec {
  ensures [next]: r > x;
}
{
  r := x + 1;
};
#end

boole_reflect placesPgm

/--
trace: case guard
Flag : Type
inst : Nonempty Flag
pick : Flag → Flag → Int
a b : Flag
n : Int
hgiven : n = if a = b then 1 else 2
pick_def : ∀ (a b : Flag), pick a b = if a = b then 1 else 2
⊢ (if a = b then 1 else 2) = n

case negated
Flag : Type
inst : Nonempty Flag
pick : Flag → Flag → Int
a b : Flag
n : Int
hgiven : n = if a = b then 1 else 2
pick_def : ∀ (a b : Flag), pick a b = if a = b then 1 else 2
⊢ n = if ¬a = b then 2 else 1

case picked
Flag : Type
inst : Nonempty Flag
pick : Flag → Flag → Int
a b : Flag
n : Int
hgiven : n = if a = b then 1 else 2
pick_def : ∀ (a b : Flag), pick a b = if a = b then 1 else 2
⊢ n = pick a b
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple placesPgm_ast params "Guard" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals first | smt [*] | grind

/--
trace: case compared
Flag : Type
inst : Nonempty Flag
pick : Flag → Flag → Int
a b : Flag
q : Bool
hgiven : q = decide (a = b)
pick_def : ∀ (a b : Flag), pick a b = if a = b then 1 else 2
⊢ decide (a = b) = q
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple placesPgm_ast params "Compared" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals smt [*]

/--
trace: case equiv
Flag : Type
inst : Nonempty Flag
pick : Flag → Flag → Int
a b c : Flag
hgiven : b = c ↔ a = b
pick_def : ∀ (a b : Flag), pick a b = if a = b then 1 else 2
⊢ a = b ↔ b = c
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple placesPgm_ast params "Equiv" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals smt [*]

/--
trace: case next
Flag : Type
inst : Nonempty Flag
pick : Flag → Flag → Int
x : Int
pick_def : ∀ (a b : Flag), pick a b = if a = b then 1 else 2
⊢ x + 1 > x
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple placesPgm_ast params "Other" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals smt [*]

end Strata.BooleTest.Equality
