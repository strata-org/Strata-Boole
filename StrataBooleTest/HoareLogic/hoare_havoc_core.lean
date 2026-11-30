/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Reflect.Core
import StrataBoole.HoareLogic.Delab
import StrataBoole.HoareLogic.Hoare.Tactic
import StrataDDM.Integration.Lean.HashCommands

/-! # Values the program does not determine, against `Core.Logic.Hoare`

`var x : int;` and `havoc x` give `x` a value about which the semantics says its type: a value
of the runtime factory whose sort is the declared one, or that of the value `x` held. The lifting
reads such a value as an `Int` or a `Bool` named like the variable, so what follows is read as
for any other value. `chosen` is the shape a Boole `choose` lowers to, into a local variable: an
`assert` of an `exists`, a `havoc`, an `assume`. A Boolean parameter is read like an integer one.

`havoc` asks for the value the variable held, so its value is read only for a variable that was
declared or assigned. An output parameter that was never assigned has no type the entry knows;
`stale` pins what is left then. -/

open StrataDDM (Program)

namespace Strata.HoareTest

def havocPgm : Program :=
#strata
program Core;

procedure fresh(n : int, out r : int)
spec {
  ensures [ge]: int.ge(r, n);
}
{
  var x : int;
  assume [big]: int.ge(x, n);
  r := x;
};

procedure again(n : int, b : bool, out r : int, out q : bool)
spec {
  requires [pos]: int.gt(n, 0);
  ensures [ge]: int.gt(r, 0);
  ensures [flag]: q ==> b;
}
{
  r := n;
  havoc r;
  assume [up]: int.ge(r, n);
  q := b;
  havoc q;
  assume [down]: !q || b;
};

procedure chosen(n : int, out r : int)
spec {
  requires [nonneg]: int.ge(n, 0);
  ensures [ge]: int.ge(r, n);
  ensures [lt]: int.lt(r, int.add(n, 2));
}
{
  var z : int;
  assert [some_pick]: exists i : int :: int.ge(i, n) && int.lt(i, int.add(n, 2));
  havoc z;
  assume [pick]: int.ge(z, n) && int.lt(z, int.add(n, 2));
  r := z;
};

procedure stale(n : int, out r : int)
spec {
  ensures [ge]: int.ge(r, n);
}
{
  havoc r;
  assume [up]: int.ge(r, n);
};
#end

core_reflect havocPgm

noncomputable def havocProg : Core.Program :=
  { decls := [.proc fresh .empty, .proc again .empty, .proc chosen .empty, .proc stale .empty] }

theorem fresh_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple havocProg params "fresh" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals first | omega | grind

theorem again_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple havocProg params "again" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals first | omega | grind

theorem chosen_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple havocProg params "chosen" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals first | omega | exact ⟨n, by omega⟩

/-! The conditions of `chosen` as the lifting leaves them: `z` is the value the declaration gave,
`z'` the one the `havoc` gave. -/

/--
error: unsolved goals
case some_pick
n : Int
hnonneg : n ≥ 0
z : Int
⊢ ∃ v, v ≥ n ∧ v < n + 2

case ge
n : Int
hnonneg : n ≥ 0
z z' : Int
hpick : z' ≥ n ∧ z' < n + 2
⊢ z' ≥ n

case lt
n : Int
hnonneg : n ≥ 0
z z' : Int
hpick : z' ≥ n ∧ z' < n + 2
⊢ z' < n + 2
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple havocProg params "chosen" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

/-! `r` was never assigned, so the value `havoc r` gives it is not read, and neither is the
condition that mentions it. -/

/--
error: unsolved goals
case ge
F : Core.Expression.Factory
n : Int
σ' : Core.CoreStore
⊢ Lambda.LExpr.denoteEval F σ' ⟪r >= n⟫ = some (Imperative.HasBool.ttVal F)
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple havocProg params "stale" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

/-- info: 'Strata.HoareTest.fresh_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fresh_contract

/-- info: 'Strata.HoareTest.again_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms again_contract

/-- info: 'Strata.HoareTest.chosen_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chosen_contract

end Strata.HoareTest
