/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Reflect.Core
import StrataBoole.HoareLogic.Delab
import StrataBoole.HoareLogic.Hoare.Tactic
import StrataDDM.Integration.Lean.HashCommands

/-! # Calls, against `Core.Logic.Hoare`

A call of a procedure without a body is read through the callee's contract: the callee's
`requires` are conditions at the call, named after their labels and read at the values of the
arguments, and its `ensures` are hypotheses about the values the call writes. `Twice` calls `Inc`
twice; the result of the first call is the argument of the second. The value an `out` argument
receives is named like the variable, primed until the name is new.

A procedure without a body meets its contract by definition, so nothing is proved about `Inc`:
its contract is trusted. A callee with a body is outside the fragment (`viaBody`). -/

open StrataDDM (Program)

namespace Strata.HoareTest

def callPgm : Program :=
#strata
program Core;

procedure Inc(x : int, out r : int)
spec {
  requires [nonneg]: int.ge(x, 0);
  ensures [bigger]: int.gt(r, x);
};

procedure Twice(n : int, out m : int)
spec {
  requires [pos]: int.ge(n, 0);
  ensures [res]: int.gt(m, n);
}
{
  var t : int;
  call Inc(n, out t);
  call Inc(t, out m);
};

procedure Id(x : int, out r : int)
spec {
  ensures [same]: r == x;
}
{
  r := x;
};

procedure viaBody(n : int, out m : int)
spec {
  ensures [same]: m == n;
}
{
  call Id(n, out m);
};
#end

core_reflect callPgm

noncomputable def callProg : Core.Program :=
  { decls := [.proc Inc .empty, .proc Twice .empty, .proc Id .empty, .proc viaBody .empty] }

theorem Twice_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple callProg params "Twice" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals omega

/-! `Inc` has no body: its contract holds by definition. -/

theorem Inc_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple callProg params "Inc" := by
  hoare_contract

/-! The conditions of `Twice` as the lifting leaves them. The `requires` of the first call
follows from `pos` as it stands; that of the second call is about `t'`, the value the first call
gave `t`. -/

/--
error: unsolved goals
case nonneg
n : Int
hpos : n ≥ 0
t t' : Int
hbigger : t' > n
⊢ t' ≥ 0

case res
n : Int
hpos : n ≥ 0
t t' m : Int
hbigger✝ : t' > n
hbigger : m > t'
⊢ m > n
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple callProg params "Twice" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift

/--
error: hoare: no rule for the call
  ⟦call Id(n, out m)⟧
Supported: a call of a procedure without a body and without `inout` parameters, with no function or datatype declared between it and the caller.
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple callProg params "viaBody" := by
  hoare_contract

/-- info: 'Strata.HoareTest.Twice_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Twice_contract

end Strata.HoareTest
