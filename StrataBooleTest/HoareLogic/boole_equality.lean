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

/-! ## Bit-vector literals

An equality between two literals has no variable to take the type of its operands from, and
neither has one whose first operand is a conditional with a literal branch. Such a condition is
read like one with a bit-vector variable, also where its only variables are integers. The
definition of `keep` is a hypothesis of `Branch`, as in a program with functions. -/

def bvLitPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Lit () returns (r : int)
spec {
  ensures [lit]: bv{64}(2) != bv{64}(0);
}
{
  assert [nonzero]: bv{64}(2) != bv{64}(0);
  r := 0;
};

procedure Mixed (n : int) returns (r : int)
spec {
  requires [given]: n == 1 || bv{8}(1) == bv{8}(2);
  ensures [res]: bv{8}(1) == bv{8}(2) || r == 1;
}
{
  r := n;
};

function keep (x : bv W8) : bv W8 { x }

procedure Branch (c : bool, x : bv W8, y : bv W8) returns (r : bool)
spec {
  requires [given]: (if c then bv{8}(1) else x) == y;
  ensures [res]: r == ((if c then bv{8}(1) else x) == y);
}
{
  r := true;
};
#end

boole_reflect bvLitPgm

/--
trace: case nonzero
F✝ : Core.Expression.Factory
⊢ ¬2#64 = 0#64

case lit
F✝ : Core.Expression.Factory
⊢ ¬2#64 = 0#64
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple bvLitPgm_ast params "Lit" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals first | smt [*] | decide +revert

/--
trace: case res
F✝ : Core.Expression.Factory
n : Int
hgiven : n = 1 ∨ 1#8 = 2#8
⊢ 1#8 = 2#8 ∨ n = 1
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple bvLitPgm_ast params "Mixed" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals smt [*]

/--
trace: case res
keep : BitVec 8 → BitVec 8
c : Bool
x y : BitVec 8
hgiven : (bif c then 1#8 else x) = y
keep_def : ∀ (x : BitVec 8), keep x = x
⊢ true = decide ((bif c then 1#8 else x) = y)
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple bvLitPgm_ast params "Branch" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals grind

/-! ## A bit-vector literal as a value

A literal that is assigned, or passed to a call, is the value the later statements read. -/

def bvValuePgm : StrataDDM.Program :=
#strata
program Boole;

procedure Same (x : bv W8) returns (y : bv W8)
spec {
  ensures [same]: y == x;
};

procedure Assigned () returns (r : bv W8)
spec {
  ensures [res]: r == bv{8}(3);
}
{
  var t : bv W8 := bv{8}(3);
  call r := Same(t);
};

procedure Passed () returns (r : bv W8)
spec {
  ensures [res]: r == bv{8}(3);
}
{
  call r := Same(bv{8}(3));
};
#end

boole_reflect bvValuePgm

set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple bvValuePgm_ast params "Assigned" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple bvValuePgm_ast params "Passed" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

end Strata.BooleTest.Equality
