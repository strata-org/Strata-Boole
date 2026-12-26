/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

open Strata

private def structSeed : StrataDDM.Program :=
#strata
program Boole;

// -- struct declaration `struct Point {x : int, y : int}` lowers to `datatype Point {MkPoint(x : int, y : int)}`
// -- (with tester function `Point..isMkPoint(p)`and accessor functions `Point..x(p)`, `Point..y(p)` created during lowering,
// but not available as functions for the user)
struct Point { x : int, y : int }; // -- lowers to  `datatype Point {MkPoint(x : int, y : int)}`

procedure struct_declaration_seed () returns (r: Point)
{
  // -- struct literal lowers to `MkPoint(2, 3)`
  var p1 : Point := new Point {x := 1, y := 2};
  assert p1 == new Point {1, 2};                //fields assigned by position
  assert p1 == new Point {y := 2, x := 1};      //fields assigned by name, position irrelevant

  // --field selectors lowers to `Point..x(r)`
  assert p1->x:int == 1;
  assert p1->y:int == 2;

  // --field update lowers to `MkPoint(Point..x(p1), 4)`
  r := p1->(y := 4);
  assert r->y:int == 4;

  // --chained field updates
  r := r->(x := 3);
  assert r == new Point{3, 4};
  r := r->(x := 5)->(y := 6);
  assert r->y:int == 6;
  assert r->x:int == 5;
};

#end
/--
info:
Obligation: assert_0_744
Property: assert
Result: ✅ pass

Obligation: assert_1_822
Property: assert
Result: ✅ pass

Obligation: assert_2_965
Property: assert
Result: ✅ pass

Obligation: assert_3_990
Property: assert
Result: ✅ pass

Obligation: assert_4_1094
Property: assert
Result: ✅ pass

Obligation: assert_5_1168
Property: assert
Result: ✅ pass

Obligation: assert_6_1229
Property: assert
Result: ✅ pass

Obligation: assert_7_1253
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" structSeed (options := .quiet)


private def parametrizedStruct : StrataDDM.Program :=
#strata program Boole;

struct Point (T : Type) { x : T, y : T }; // -- lowers to parametrized `datatype Point (T : Type) {MkPoint(x : T, y : T)}`

procedure parametrized_struct_seed <T> (x_ : T, y_ : T) returns (r: Point T)
{
  r := new Point T {y := y_, x := x_};
  assert r == new Point T {x_, y_};

  assert r->x:T == x_;

  r := r->(x := y_);
  assert r->y:T == y_;
};
#end

/--
info:
Obligation: assert_0_2183
Property: assert
Result: ✅ pass

Obligation: assert_1_2220
Property: assert
Result: ✅ pass

Obligation: assert_2_2265
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" parametrizedStruct (options := .quiet)


private def structAccess : StrataDDM.Program :=
#strata program Boole;

struct S2 {y : int, z : int};
struct S1 {x : int, r : S2 };

procedure struct_access_seed () returns (r : S1)
{
  r := new S1{1, new S2{2, 3}};
  assert (r->r:S2)->y:int == 2;
};
#end
/--
info:
Obligation: assert_0_2797
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" structAccess (options := .quiet)



private def structEnums : StrataDDM.Program :=
#strata program Boole;

struct Enum {};

procedure struct_enum_seed () returns (e : Enum)
{
  e := new Enum {};
  assert e == new Enum{};
};
#end
/--
info:
Obligation: assert_0_3153
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" structEnums (options := .quiet)


private def structFieldQuantification : StrataDDM.Program :=
#strata program Boole;

type Array := Map int int;
struct S {field : Array};

//quantification over fixed-size field arrays (e.g. ∀ i < 5 . fe.limbs[i] < 2^51).
procedure struct_quant_seed (a:S, b:S) returns (r : S)
spec{
  ensures ∀ i : int . (i < 3 && i >= 0 ==> r->field:Array[i] == a->field:Array[i] + b->field:Array[i]);
}
{
  var arr : Array;
  arr := arr[0 := a->field:Array[0] + b->field:Array[0]];
  arr := arr[1 := a->field:Array[1] + b->field:Array[1]];
  arr := arr[2 := a->field:Array[2] + b->field:Array[2]];
  r := new S{field := arr};
};

#end

/--
info:
Obligation: struct_quant_seed_ensures_0_3628
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" structFieldQuantification (options := .quiet)


/-! ## Invalid struct expressions

These cases check that lowering rejects unknown or missing named fields,
positional literals with the wrong arity, and unknown fields in selectors and
updates.
-/

private def lower (source : StrataDDM.Program) : Except String Core.Program := do
  let program ← (Strata.Boole.getProgram source).mapError toString
  (Strata.Boole.toCoreProgram program source.globalContext).mapError fun diagnostic =>
    toString (diagnostic.format none)

private def unknownStructFieldLiteral : StrataDDM.Program :=
#strata program Boole;

struct Point {x : int, y : int};
procedure unknown_field_literal() returns (r : Point)
{
  r := new Point {x := 1, z := 2};
};
#end
#guard match lower unknownStructFieldLiteral with
  | .error message => (message.splitOn "'Point' has no field 'z'").length > 1
  | .ok _ => false


private def missingStructFieldLiteral : StrataDDM.Program :=
#strata program Boole;

struct Point {x : int, y : int};
procedure missing_field_literal() returns (r : Point)
{
  r := new Point {x := 1};
};
#end
#guard match lower missingStructFieldLiteral with
  | .error message => (message.splitOn "'Point' has 2 fields, got 1").length > 1
  | .ok _ => false


private def wrongArityStructLiteral : StrataDDM.Program :=
#strata program Boole;

struct Point {x : int, y : int};
procedure wrong_arity_literal() returns (r : Point)
{
  r := new Point {1};
};
#end
#guard match lower wrongArityStructLiteral with
  | .error message => (message.splitOn "'Point' has 2 fields, got 1").length > 1
  | .ok _ => false


private def unknownStructFieldSelector : StrataDDM.Program :=
#strata program Boole;

struct Point {x : int, y : int};
procedure unknown_field_selector(p : Point)
{
  assert p->z:int == 0;
};
#end
#guard match lower unknownStructFieldSelector with
  | .error message => (message.splitOn "Point has no field z").length > 1
  | .ok _ => false


private def unknownStructFieldUpdate : StrataDDM.Program :=
#strata program Boole;

struct Point {x : int, y : int};
procedure unknown_field_update(p : Point) returns (r : Point)
{
  r := p->(missing := 2);
};
#end
#guard match lower unknownStructFieldUpdate with
  | .error message => (message.splitOn "Point has no field missing").length > 1
  | .ok _ => false


/-!
# Constructor Name Collision with Built in Types
Regression test for false injection of built in type instead of shadowing built in type names.
Shadowing the built in type `pair` now works and a `Pair` structs constructor `MkPair` no longer
collides with the built in `pair` constructor name so both can coexist.
-/

private def shadowPairType : StrataDDM.Program :=
#strata program Boole;

struct pair { a : int, b : int };
procedure p() returns (r : pair) {
  r := new pair {1, 2};
};

#end
/--info:-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" shadowPairType (options := .quiet)


private def pairTypeDef : StrataDDM.Program :=
#strata program Boole;

struct Pair { a : int, b : int };
procedure p() returns (r : Pair) {
  r := new Pair {1, 2};
};

#end
/--info:-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" pairTypeDef (options := .quiet)


private def coexistingPairpair : StrataDDM.Program :=
#strata program Boole;

struct Pair (A : Type, B: Type) {a: A, b : B};

procedure p() returns () {
  var p_new : Pair int int := new Pair int int {1, 2};
  var p_builtin : pair int int := (1, 2);
  assert p_new->a:int == fst(p_builtin);
  assert p_new->b:int == snd(p_builtin);
};

#end
/--info:
Obligation: assert_0_7526
Property: assert
Result: ✅ pass

Obligation: assert_1_7567
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" coexistingPairpair (options := .quiet)
