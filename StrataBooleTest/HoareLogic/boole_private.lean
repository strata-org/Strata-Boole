/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # A private program

The names `boole_prove` binds are under the program, so they are private when the program is. -/

namespace Strata.BooleTest.Private

private def hiddenPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Id (n : int) returns (m : int)
spec {
  ensures [same]: m == n;
}
{
  m := n;
};
#end

boole_prove hiddenPgm Id

example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple hiddenPgm_ast params "Id" :=
  hiddenPgm.Id_contract params

/--
info: '_private.StrataBooleTest.HoareLogic.boole_private.0.Strata.BooleTest.Private.hiddenPgm.Id_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hiddenPgm.Id_contract

end Strata.BooleTest.Private
