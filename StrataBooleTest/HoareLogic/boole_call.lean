/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # Calls, from Boole

A Boole procedure declared without a body is lowered to an abstract procedure: its contract is
trusted, and a call of it is read through that contract. `Twice` calls `Inc` twice; the result of
the first call is the argument of the second. `Inc` itself meets its contract by definition. -/

namespace Strata.BooleTest

def callPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Inc (x : int) returns (r : int)
spec {
  requires [nonneg]: x >= 0;
  ensures [bigger]: r > x;
};

procedure Twice (n : int) returns (m : int)
spec {
  requires [pos]: n >= 0;
  ensures [res]: m > n;
}
{
  var t : int;
  call t := Inc(n);
  call m := Inc(t);
};

procedure Branch (n : int) returns (m : int)
spec {
  ensures [res]: m >= n;
}
{
  if (n >= 5) {
    call m := Inc(n);
  } else {
    m := n;
  }
};

procedure Loop (n : int) returns (m : int)
spec {
  requires [pos]: n >= 0;
  ensures [res]: m >= 0;
}
{
  var i : int := 0;
  m := 0;
  while (i < n)
    invariant [bounds]: (0 <= i && i <= n)
    invariant [grows]: (m >= i)
  {
    call m := Inc(m);
    i := i + 1;
  }
};
#end

boole_reflect callPgm

example : callPgm.Inc_ast.body = .abstract := rfl

/--
info: boole_prove: `Inc` has no body; its contract is trusted, and the theorem holds by the definition of the triple
-/
#guard_msgs in
boole_prove callPgm Inc
boole_prove callPgm Twice

/-! A call inside a branch or a loop body: the goals it leaves carry the path to the call. The
callee's precondition `nonneg` is a goal of the caller. -/

open Lean Elab Tactic in
/-- Log the name of every goal. -/
elab "goal_names" : tactic => do
  logInfo m!"{← (← getGoals).mapM (·.getTag)}"

/-- info: [then.nonneg, then.res, else.res] -/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple callPgm_ast params "Branch" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  goal_names
  all_goals omega

/-- info: [bounds, grows, step.nonneg, step.bounds, step.grows, exit.res] -/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple callPgm_ast params "Loop" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  goal_names
  all_goals omega

/-- info: 'Strata.BooleTest.callPgm.Inc_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callPgm.Inc_contract

/-- info: 'Strata.BooleTest.callPgm.Twice_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callPgm.Twice_contract

/-! ## The order of the declarations

A callee may be declared after its caller, as `Late` is after `Early`. The two must see the same
functions, so no function and no datatype may be declared between them. A callee declared later
also sees the axioms declared in between, and its contract may rely on them, so there may be
none: `BeforeAxiom` cannot call `AfterAxiom`, while `UsesLate`, declared after the axiom, can
call `Late`. A call the rule does not cover stops `hoare_contract` with the condition the call
does not meet. -/

def orderPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Early (n : int) returns (m : int)
spec {
  requires [pos]: n >= 0;
  ensures [res]: m > n;
}
{
  call m := Late(n);
};

procedure Late (x : int) returns (r : int)
spec {
  requires [nonneg]: x >= 0;
  ensures [bigger]: r > x;
};

procedure BeforeAxiom (n : int) returns (m : int)
spec {
  ensures [res]: m >= n;
}
{
  call m := AfterAxiom(n);
};

axiom [squares]: (∀ k : int . k * k >= 0);

procedure AfterAxiom (x : int) returns (r : int)
spec {
  ensures [ge]: r >= x;
};

procedure UsesLate (n : int) returns (m : int)
spec {
  requires [pos]: n >= 0;
  ensures [res]: m > n;
}
{
  call m := Late(n);
};

procedure BeforeFunction (n : int) returns (m : int)
spec {
  ensures [res]: m >= n;
}
{
  call m := AfterFunction(n);
};

function twice(x : int) : int { x + x }

procedure AfterFunction (x : int) returns (r : int)
spec {
  ensures [ge]: r >= x;
};
#end

boole_prove orderPgm Early
boole_prove orderPgm UsesLate

/--
error: hoare: no rule for the call
  ⟦call AfterAxiom(n, out m)⟧
hoare: the callee is declared after the caller, and an axiom is declared between the two
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple orderPgm_ast params "BeforeAxiom" := by
  hoare_contract

/--
error: hoare: no rule for the call
  ⟦call AfterFunction(n, out m)⟧
hoare: a function or a datatype is declared between the callee and the caller
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple orderPgm_ast params "BeforeFunction" := by
  hoare_contract

/-- info: 'Strata.BooleTest.orderPgm.Early_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms orderPgm.Early_contract

end Strata.BooleTest
