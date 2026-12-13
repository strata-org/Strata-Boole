/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline
import Smt

/-! # Gaps of the Hoare route, as small programs

Each program below is the smallest one found for a failure that a run of the route over the
executable functions of a Rust crate (curve25519-dalek, translated from Verus) ran into. The
messages are pinned as they are today, so a fix shows up as a changed test.

1. A call of a procedure with a type parameter has no rule.
2. A conditional of type `bool` in a contract reaches `smt` in a form it cannot read.
3. `Sequence.select` on a sequence that is a field of a parametric datatype does not type check.
-/

namespace Strata.BooleTest

/-! ## 1. A callee with a type parameter

The call rule asks for a callee without type parameters. -/

def genericCalleePgm : StrataDDM.Program :=
#strata
program Boole;

procedure Same<T> (x : T) returns (r : T)
spec {
  ensures [same]: r == x;
};

procedure UseSame (n : int) returns (m : int)
spec {
  ensures [res]: m == n;
}
{
  call m := Same(n);
};
#end

boole_reflect genericCalleePgm

/--
error: hoare: no rule for the call
  ⟦call Same(n, out m)⟧
Tactic `decide` proved that the proposition
  ⟦procedure Same(x : T, out r : T)
            spec {
              ensures [same]: r == x;
            }⟧.header.typeArgs =
    []
is false
-/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple genericCalleePgm_ast params "UseSame" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

/-! ## 2. A conditional of type `bool`

The lifted goal is `(bif r then true else false) = true`, which is true by the precondition.
`smt` stops with an internal error on a `bool`-valued conditional. -/

def boolItePgm : StrataDDM.Program :=
#strata
program Boole;

procedure BoolIte (b : bool) returns (r : bool)
spec {
  requires [pre]: b;
  ensures [res]: if r then true else false;
}
{
  r := b;
};
#end

boole_reflect boolItePgm

/-- error: incorrect number of universe levels Eq -/
#guard_msgs in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple boolItePgm_ast params "BoolIte" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt [*]

/-! ## 3. `Sequence.select` on a field of a parametric datatype

This one is rejected before the route starts, by the type check of the DDM: the type of the
selected element is not inferred when the sequence is what a selector of a parametric datatype
(or a polymorphic function) returns. The Core dialect accepts the same text because it turns
that check off. -/

/--
error: Could not infer type parameter 3 for Core.seqSelectOp
---
error: Expression has type int when .|| expected.
-/
#guard_msgs in
def selectFieldPgm : StrataDDM.Program :=
#strata
program Boole;

datatype Opt (V : Type) {
  None(),
  Some(v : V)
};

procedure First (r : Opt (Sequence int)) returns ()
spec {
  requires Opt..isSome(r) ==> Sequence.select(Opt..v(r), 0) == 1;
}
{
};
#end

end Strata.BooleTest
