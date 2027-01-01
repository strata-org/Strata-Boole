/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

open Strata

/-!
# Core's printed forms read as Boole

Boole's grammar includes Core's, so a program printed by Core parses as a
Boole program. The translation reads Core's forms as Core does: an `out`
parameter is an output, `call f(a, out b)` assigns the output to `b`, and the
prefix integer operators (`int.add`, `int.le`, ...) are the integer operations.
The program below has the shape of a program printed by Core.
-/

private def coreForms :=
#strata
program Boole;

procedure inc (x : int, out r : int)
spec {
  requires [inc_pre]: int.le(0, x) && int.lt(x, 100);
  ensures [inc_post]: r == int.add(x, 1);
  } {
  r := int.mod(int.add(x, 1), 4294967296);
};
procedure twice (x : int, out r : int)
spec {
  requires [twice_pre]: int.le(0, x) && int.lt(x, 50);
  ensures [twice_post]: r == int.add(x, 2);
  } {
  var y : int;
  call inc(x, out y);
  call inc(y, out r);
};
procedure first_out (out r : bool, x : int)
spec {
  ensures [first_out_post]: r == int.gt(x, 0);
  } {
  r := int.gt(int.sub(int.mul(x, 3), x), x);
};
procedure use_first_out (x : int)
spec {
  requires [use_first_out_pre]: int.ge(x, 1);
  } {
  var b : bool;
  call first_out(out b, x);
  assert [out_first]: b;
};
procedure ops (x : int, y : int)
spec {
  requires [ops_pre]: int.ge(x, 0) && int.gt(y, 0);
  } {
  assert [neg]: int.neg(x) == 0 - x;
  assert [div_mod]: int.add(int.mul(int.div(x, y), y), int.mod(x, y)) == x;
  assert [safe]: int.safeDiv(x, y) == x div y && int.safeMod(x, y) == x mod y;
  assert [trunc]: int.divT(x, y) == x div y && int.modT(x, y) == x mod y;
  assert [safe_trunc]: int.safeDivT(x, y) == int.divT(x, y) && int.safeModT(x, y) == int.modT(x, y);
  assert [cmp]: int.lt(x, int.add(x, y)) && int.le(x, x) && int.ge(x, x);
};
#end

-- An `out` parameter declared first is still an output.
#guard match Boole.getProgram coreForms with
  | .error _ => false
  | .ok p =>
    match Boole.toCoreProgram p coreForms.globalContext with
    | .error _ => false
    | .ok cp =>
      match cp.findProcByString? "first_out" with
      | none => false
      | some proc =>
        proc.header.inputs.toList.map (·.1.name) == ["x"] &&
        proc.header.outputs.toList.map (·.1.name) == ["r"]

/--
info: Obligation: inc_post
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_inc_pre_2
Property: assert
Result: ✅ pass

Obligation: $__callElimAssert_inc_pre_6
Property: assert
Result: ✅ pass

Obligation: twice_post
Property: assert
Result: ✅ pass

Obligation: first_out_post
Property: assert
Result: ✅ pass

Obligation: out_first
Property: assert
Result: ✅ pass

Obligation: neg
Property: assert
Result: ✅ pass

Obligation: div_mod
Property: assert
Result: ✅ pass

Obligation: assert_safe_calls_Int.SafeDiv_0
Property: division by zero check
Result: ✅ pass

Obligation: assert_safe_calls_Int.SafeMod_1
Property: division by zero check
Result: ✅ pass

Obligation: safe
Property: assert
Result: ✅ pass

Obligation: trunc
Property: assert
Result: ✅ pass

Obligation: assert_safe_trunc_calls_Int.SafeDivT_0
Property: division by zero check
Result: ✅ pass

Obligation: assert_safe_trunc_calls_Int.SafeModT_1
Property: division by zero check
Result: ✅ pass

Obligation: safe_trunc
Property: assert
Result: ✅ pass

Obligation: cmp
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Boole.verify "cvc5" coreForms (options := .quiet)
