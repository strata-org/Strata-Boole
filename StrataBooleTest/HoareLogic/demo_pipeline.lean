/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Pipeline

namespace Strata.PipelineDemo

def demoPgm : StrataDDM.Program :=
#strata
program Boole;

procedure max2 (x: int, y: int) returns (r: int)
spec {
  ensures [ge_x]: (r >= x);
  ensures [ge_y]: (r >= y);
  ensures [one_of]: (r == x || r == y);
}
{
  if (x >= y) {
    r := x;
  } else {
    r := y;
  }
};

procedure loopSimple (n: int) returns (r: int)
spec {
  requires [nonneg]: (n >= 0);
}
{
  var sum : int;
  var i : int;

  sum := 0;
  i := 0;
  while(i < n)
    invariant (i <= n && ((i * (i-1)) div 2 == sum))
  {
    sum := sum + i;
    i := i + 1;
  }
  assert [sum_assert]: ((n * (n-1)) div 2 == sum);
  assert [neg_cond]: (i == n);
  r := sum;
};

procedure max2Wrong (x: int, y: int) returns (r: int)
spec {
  ensures [strict]: (r > x);
}
{
  if (x >= y) {
    r := x;
  } else {
    r := y;
  }
};

procedure caller (x: int) returns (r: int)
spec {
  ensures [same]: (r == x);
}
{
  call r := max2(x, x);
};
#end

boole_reflect demoPgm

/--
info: def Strata.PipelineDemo.demoPgm.max2_ast : Core.Procedure :=
⟦procedure max2(x : int, y : int, out r : int)
    spec {
      ensures [ge_x]: r >= x;
      ensures [ge_y]: r >= y;
      ensures [one_of]: r == x || r == y;
    }
    {
      max2: { if (x >= y) { r := x } else { r := y } }
    }⟧
-/
#guard_msgs in
#print demoPgm.max2_ast

/--
info: def Strata.PipelineDemo.demoPgm.loopSimple_ast : Core.Procedure :=
⟦procedure loopSimple(n : int, out r : int)
    spec {
      requires [nonneg]: n >= 0;
    }
    {
      loopSimple: {
        var sum : int;
        var i : int;
        sum := 0;
        i := 0;
        while (i < n)
          invariant i <= n && i * (i - 1) / 2 == sum
        { sum := sum + i; i := i + 1 };
        assert [sum_assert]: n * (n - 1) / 2 == sum;
        assert [neg_cond]: i == n;
        r := sum
      }
    }⟧
-/
#guard_msgs in
#print demoPgm.loopSimple_ast

theorem max2_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple demoPgm_ast params "max2" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals omega

theorem loopSimple_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple demoPgm_ast params "loopSimple" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals first | omega | grind

def morePgm : StrataDDM.Program :=
#strata
program Boole;

var total : int;

procedure sumTo (n: int) returns (s: int)
spec {
  requires (n >= 0);
  ensures [total]: (2 * s == n * (n + 1));
}
{
  s := 0;
  for i : int := 1 to n
    invariant [range]: (1 <= i && i <= n + 1)
    invariant [partial]: (2 * s == (i - 1) * i)
  {
    s := s + i;
  }
};

procedure bounds (n: int) returns (r: int)
spec {
  requires (n >= 0);
  ensures [all]: (∀ i : int :: (i <= n ==> i < r));
  ensures [pairs]: (∀ i : int :: (∀ j : int :: (i <= j ==> i + r <= j + r)));
}
{
  r := n + 2;
};

procedure pick (n: int) returns (r: int)
spec {
  requires (n >= 0);
  ensures [range]: (0 <= r && r <= n);
  ensures [positive]: (r + 1 > 0);
}
{
  if * {
    r := 0;
  } else {
    r := n;
  }
  cover [reach]: (r >= 0);
  assume [extra]: (r + 1 > 0);
};

procedure addAll (n: int) returns (count: int)
spec {
  modifies total;
  requires (n >= 0);
  ensures [cnt]: (count == n);
  ensures [tot]: (total == old(total) + n);
}
{
  count := 0;
  while (count < n)
    invariant [c]: (0 <= count && count <= n)
    invariant [t]: (total == old(total) + count)
  {
    total := total + 1;
    count := count + 1;
  }
};
#end

boole_prove morePgm sumTo
boole_prove morePgm bounds
boole_prove morePgm pick
boole_prove morePgm addAll

/--
error: unsolved goals
case then.strict
x y : Int
hguard : x ≥ y
⊢ x > x
-/
#guard_msgs in
boole_prove demoPgm max2Wrong

/--
error: hoare: no rule for the call
  ⟦call max2(x, x, out r)⟧
hoare: the callee has a body; only a call of a procedure without a body is supported
-/
#guard_msgs in
boole_prove demoPgm caller

/-! `with tac` closes the conditions with `tac`. The error of `tac` on a condition it does not
close is reported next to the condition. A procedure with type parameters and a procedure the
program does not declare are refused before the triple is opened.

A clause that was read stays a hypothesis under its name, also one that is an equation
(`kept`). An `assume` is read with the run, so a division after it is read with its divisor
known to be non-zero (`quotient`). -/

def otherPgm : StrataDDM.Program :=
#strata
program Boole;

procedure square (x: int) returns (r: int)
spec {
  ensures [nonneg]: (r >= 0);
}
{
  r := x * x;
};

procedure same<T> (x: T) returns (r: T)
spec {
  ensures [res]: (r == x);
}
{
  r := x;
};

procedure kept (x: int) returns (r: int)
spec {
  requires [one]: (x == 1);
  ensures [six]: (r == 6);
}
{
  r := x + 5;
};

procedure quotient (x: int, y: int) returns (q: int)
spec {
  ensures [bounded]: (q * y <= x);
}
{
  assume [nonzero]: (y != 0);
  q := x div y;
};
#end

/--
error: Unknown identifier `no_such_lemma`
---
error: unsolved goals
case nonneg
x : Int
⊢ x * x ≥ 0
-/
#guard_msgs in
boole_prove otherPgm square with exact no_such_lemma x

/-- error: hoare: the procedure has type parameters; this is not supported yet -/
#guard_msgs in
boole_prove otherPgm same

/--
trace: case six
x : Int
hone : x = 1
⊢ x + 5 = 6
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple otherPgm_ast params "kept" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals (trace_state; omega)

boole_prove otherPgm quotient with exact Int.ediv_mul_le _ hnonzero

/-- info: 'Strata.PipelineDemo.otherPgm.quotient_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms otherPgm.quotient_contract

/--
error: hoare: the program has no procedure
  "absent"
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple otherPgm_ast params "absent" := by
  hoare_contract

/-- info: 'Strata.PipelineDemo.max2_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms max2_contract

/-- info: 'Strata.PipelineDemo.loopSimple_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loopSimple_contract

/-- info: 'Strata.PipelineDemo.morePgm.sumTo_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms morePgm.sumTo_contract

end Strata.PipelineDemo
