/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # Names of the program and names of the tactics

The tactics introduce hypotheses of their own and find them again by name. Those names carry a
macro scope, so no name of the program is one of them: a variable or a label may be called `F`,
`fac`, `req`, `wf`, `hold`, `hv`. The lemmas the tactics apply are named in the same way, so a
variable may also have the name of a namespace they are in: `Strata`.

A hypothesis made for the user has a plain name, derived from the program: a clause labeled
`at_entry` is `hat_entry`. No two hypotheses of a goal have the same name, and none has the name
of a variable: a name that is taken is primed. The condition of a loop is `hguard`, so a clause
labeled `guard` is `hguard'`, and one labeled `guard'` is `hguard''`. A variable keeps its
name whatever it is: the parameters of `Clash` are called `hguard` and `hlo`, so its clause
`guard` is `hguard'`, its invariant `lo` is `hlo'`, and the condition of its loop is `hguard''`.
An invariant without a label is numbered by its position among the
invariants of its loop, as a hypothesis (`hinv_2`) and as a goal (`inv_2`). -/

namespace Strata.BooleTest.Names

def namesPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Dbl (n : int) returns (fac : int)
spec {
  requires [nonneg]: n >= 0;
  ensures [res]: fac == 2 * n;
}
{
  fac := 2 * n;
};

procedure Sum (F : int, req : int, wf : int, ax : int, hfac : int)
  returns (hold : int, hv : int, v : int)
spec {
  requires [fac]: F >= 0;
  ensures [res]: hold == F + req + wf + ax + hfac;
  ensures [chosen]: hv >= v;
}
{
  hold := F + req + wf + ax + hfac;
  havoc v;
  havoc hv;
  assume [hw]: hv >= v;
};

function sq (x : int) : int;

procedure Shadow (Strata : int) returns (r : int)
spec {
  requires [above]: (∀ k : int . k >= Strata ==> sq(k) > 0);
  ensures [res]: r > 0;
}
{
  r := sq(Strata);
};

procedure Entry (n : int) returns (r : int)
spec {
  requires [at_entry]: n >= 0;
  ensures [res]: r >= 0;
}
{
  r := n;
};

procedure Clash (hguard : int, hlo : int) returns (r : int)
spec {
  requires [guard]: hguard >= 0;
  ensures [res]: r >= 0;
}
{
  var i : int := 0;
  r := 0;
  while (i < hguard)
    invariant [lo]: r >= 0
    invariant i >= 0
  {
    r := r + i + 0 * hlo;
    i := i + 1;
  }
};

procedure Count (n : int) returns (r : int)
spec {
  requires [guard]: n >= 0;
  requires [guard']: n <= 100;
  ensures [res]: r >= 0;
}
{
  var i : int := 0;
  r := 0;
  while (i < n)
    invariant [lo]: i >= 0
    invariant r >= 0
    invariant i <= n
  {
    r := r + 1;
    i := i + 1;
  }
};
#end

boole_prove namesPgm Dbl
boole_prove namesPgm Sum
boole_prove namesPgm Entry
boole_prove namesPgm Shadow with exact habove _ (Int.le_refl _)

/-! The names in the goals of `Count`: `hguard'` is the clause `guard`, `hguard''` the clause
`guard'`, `hguard` the condition of the loop, and the second invariant is `hinv_2` where it is
assumed and `inv_2` where it is proved. -/

/--
trace: n : Int
hguard' : n ≥ 0
hguard'' : n ≤ 100
i r : Int
hlo : i ≥ 0
hinv_2 : r ≥ 0
hinv_3 : i ≤ n
hguard : i < n
⊢ r + 1 ≥ 0
-/
#guard_msgs in
theorem Count_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple namesPgm_ast params "Count" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  case step.inv_2 => trace_state; omega
  all_goals omega

/-! The names in the goals of `Clash`: every hypothesis has a name of its own, and the two
parameters keep theirs. -/

/--
trace: hguard hlo : Int
hguard' : hguard ≥ 0
i r : Int
hlo' : r ≥ 0
hinv_2 : i ≥ 0
hguard'' : i < hguard
⊢ r + i + 0 * hlo ≥ 0
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple namesPgm_ast params "Clash" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  case step.lo => trace_state; omega
  all_goals omega

/-- info: 'Strata.BooleTest.Names.namesPgm.Sum_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms namesPgm.Sum_contract

/-- info: 'Strata.BooleTest.Names.Count_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Count_contract

end Strata.BooleTest.Names
