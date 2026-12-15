/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # A variable a loop writes and does not read

The invariant of a loop binds every variable the loop writes to a value of its type, whether or
not an expression of the loop mentions it. `Last` assigns `last` in a loop that never reads it,
and `Called` writes it as the result of a call; in both the condition after the loop reads
`last`. The type of such a variable is the one the procedure declares it at: as a parameter, or
by a declaration at any depth, in a branch (`InBranch`) or in the body of an enclosing loop
(`Inner`).

The procedure may declare the name once per scope, at different types (`TwoTypes`): the
declaration is the one in scope where the loop stands. -/

namespace Strata.BooleTest.LoopWrites

def loopWritesPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Inc (x : int) returns (r : int)
spec {
  requires [nonneg]: x >= 0;
  ensures [bigger]: r > x;
};

procedure Last (n : int) returns (last : int)
spec {
  ensures [res]: last + 0 == last;
}
{
  var i : int := 0;
  last := 0;
  while (i < n)
    invariant [inv]: i >= 0
  {
    last := 7;
    i := i + 1;
  }
};

procedure Called (n : int) returns (last : int)
spec {
  ensures [res]: last + 0 == last;
}
{
  var i : int := 0;
  last := 0;
  while (i < n)
    invariant [inv]: i >= 0
  {
    call last := Inc(i);
    i := i + 1;
  }
};

procedure InBranch (n : int, c : bool) returns (r : int)
spec {
  ensures [res]: r + 0 == r;
}
{
  r := 0;
  if (c) {
    var t : int := 0;
    var i : int := 0;
    while (i < n)
      invariant [inv]: i >= 0
    {
      t := 7;
      i := i + 1;
    }
    r := t;
  }
};

procedure Inner (n : int) returns (r : int)
spec {
  ensures [res]: r == 0;
}
{
  var i : int := 0;
  r := 0;
  while (i < n)
    invariant [outer]: i >= 0
    invariant [zero]: r == 0
  {
    var t : int := 0;
    var j : int := 0;
    while (j < n)
      invariant [inner]: j >= 0
    {
      t := j;
      j := j + 1;
    }
    r := r + 0 * t;
    i := i + 1;
  }
};

procedure TwoTypes (n : int, c : bool) returns (r : int)
spec {
  ensures [res]: r == 0;
}
{
  r := 0;
  if (c) {
    var t : int := 0;
    r := r + 0 * t;
  } else {
    var t : bool := true;
    var i : int := 0;
    while (i < n)
      invariant [inv]: i >= 0
    {
      t := false;
      i := i + 1;
    }
    assert [known]: t || !t;
  }
};
#end

boole_reflect loopWritesPgm

/--
trace: n i last : Int
hinv : i ≥ 0
hguard : ¬i < n
⊢ last + 0 = last
-/
#guard_msgs in
theorem Last_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple loopWritesPgm_ast params "Last" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  case exit.res => trace_state; omega
  all_goals omega

boole_prove loopWritesPgm Called
boole_prove loopWritesPgm InBranch
boole_prove loopWritesPgm Inner

boole_prove loopWritesPgm TwoTypes

/-- info: 'Strata.BooleTest.LoopWrites.Last_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Last_contract

/-- info: 'Strata.BooleTest.LoopWrites.loopWritesPgm.Called_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loopWritesPgm.Called_contract

/-- info: 'Strata.BooleTest.LoopWrites.loopWritesPgm.Inner_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loopWritesPgm.Inner_contract

end Strata.BooleTest.LoopWrites
