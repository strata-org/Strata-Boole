/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBooleTest.HoareLogic.boole_imported_program

/-! # A program reflected in an imported file

`sharedPgm` is defined and reflected in `boole_imported_program.lean`. The table of reflected
programs comes with the import. So `boole_prove` finds the program and its procedures here and
reflects nothing again. -/

namespace Strata.BooleTest.Imported

example : Core.Program := sharedPgm_ast
example : Core.Procedure := sharedPgm.Twice_ast

/--
error: boole_reflect: `sharedPgm` is reflected already, as `sharedPgm_ast`
-/
#guard_msgs in
boole_reflect sharedPgm

/--
info: boole_prove: `Inc` has no body; its contract is trusted, and the theorem holds by the definition of the triple
-/
#guard_msgs in
boole_prove sharedPgm Inc

/-- error: boole_prove: `sharedPgm` declares no procedure `absent` -/
#guard_msgs in
boole_prove sharedPgm absent

#guard_msgs in
boole_prove sharedPgm Twice

/--
info: 'Strata.BooleTest.Imported.sharedPgm.Twice_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sharedPgm.Twice_contract

end Strata.BooleTest.Imported
