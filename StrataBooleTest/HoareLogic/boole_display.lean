/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # The Core AST as goals display it

A procedure without a body is displayed as its declaration, without a body. The lowering of a
Boole quantifier keeps no name for the bound variable; the display calls it `x`, `x1`, … from
the outermost binder inwards, and skips a name the quantified formula uses: in `Named`, `x` is
a parameter and `x1` a function, so the bound variables are `x2` and `x3`. -/

namespace Strata.BooleTest.Display

def displayPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Above (n : int) returns (r : int)
spec {
  requires [unbounded]: (∀ k : int . (∃ j : int . j > k + n));
  ensures [res]: r > n;
};

function x1 (a : int) : int { a + a }

procedure Named (x : int) returns (r : bool)
spec {
  requires [unbounded]: (∀ k : int . (∃ j : int . j > k + x + x1(k)));
  ensures [res]: r || !r;
}
{
  r := true;
  if (x > 0) {
    r := false;
  }
};
#end

boole_reflect displayPgm

/--
info: def Strata.BooleTest.Display.displayPgm.Above_ast : Core.Procedure :=
⟦procedure Above(n : int, out r : int)
    spec {
      requires [unbounded]: forall x : int :: exists x1 : int :: x1 > x + n;
      ensures [res]: r > n;
    }⟧
-/
#guard_msgs in
#print displayPgm.Above_ast

/--
info: def Strata.BooleTest.Display.displayPgm.Named_ast : Core.Procedure :=
⟦procedure Named(x : int, out r : bool)
    spec {
      requires [unbounded]: forall x2 : int :: exists x3 : int :: x3 > x2 + x + x1(x2);
      ensures [res]: r || !r;
    }
    {
      Named: { r := true; if (x > 0) { r := false } }
    }⟧
-/
#guard_msgs in
#print displayPgm.Named_ast

end Strata.BooleTest.Display
