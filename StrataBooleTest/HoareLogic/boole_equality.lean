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

end Strata.BooleTest.Equality
