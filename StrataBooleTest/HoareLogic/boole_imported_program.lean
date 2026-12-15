/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # A program reflected for another file

`boole_imported.lean` imports this file and proves the procedures of `sharedPgm`. The reflection
is recorded with this module, so the importing file finds it in the table of reflected programs
and reflects nothing. -/

namespace Strata.BooleTest.Imported

def sharedPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Inc (x : int) returns (r : int)
spec {
  requires [requires_1_2]: x >= 0;
  ensures [bigger]: r > x;
};

procedure Twice (n : int) returns (m : int)
spec {
  requires [lemma_2_1]: n >= 0;
  ensures [res]: m > n;
}
{
  call m := Inc(n);
  call m := Inc(m);
};
#end

boole_reflect sharedPgm

end Strata.BooleTest.Imported
