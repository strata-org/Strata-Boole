/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier

open Strata

/--
Regression tests for chained and single-field struct updates.

Consecutive updates are merged into one constructor, keeping expression size
linear even after Core's beta-reduction phase.

Base expressions are evaluated once, preserving any partiality obligations

Later updates in a chain observe the original base expression's fields rather
than earlier updates in the same chain.
-/

private def lower (source : StrataDDM.Program) : Except String Core.Program := do
  let program ← (Strata.Boole.getProgram source).mapError toString
  (Strata.Boole.toCoreProgram program source.globalContext).mapError fun diagnostic =>
    toString (diagnostic.format none)

private def exprSize : Core.Expression.Expr → Nat
  | .app _ f a => 1 + exprSize f + exprSize a
  | .ite _ c t e => 1 + exprSize c + exprSize t + exprSize e
  | .eq _ a b => 1 + exprSize a + exprSize b
  | .quant _ _ _ _ tr b => 1 + exprSize tr + exprSize b
  | .abs _ _ _ b => 1 + exprSize b
  | _ => 1

private partial def findInitExpr (name : String) : Core.Statement → Option Core.Expression.Expr
  | .init id _ (.det expr) _ => if id.name == name then some expr else none
  | .block _ stmts _ => stmts.findSome? (findInitExpr name)
  | .ite _ thenStmts elseStmts _ =>
    thenStmts.findSome? (findInitExpr name) <|>
      elseStmts.findSome? (findInitExpr name)
  | .loop _ _ _ stmts _ => stmts.findSome? (findInitExpr name)
  | _ => none

private def betaReducedExprSizeOf (source : StrataDDM.Program) (expr : String) (procName : String) : Except String Nat := do
  let prog ← lower source
  let prog := Core.BetaReduce.betaReduceProgram prog
  let some proc := prog.findProcByString? procName
    | throw s!"missing {procName} procedure"
  let stmts ← proc.body.getStructured
  let some expr := stmts.findSome? (findInitExpr expr)
    | throw s!"missing initializer for {expr}"
  return exprSize expr



private def chainedUpdate : StrataDDM.Program :=
#strata
program Boole;

struct S { f1 : int, f2 : int, f3 : int, f4 : int, f5 : int };

procedure chained_updates (s : S) returns ()
{
  var u1 : S := s->(f1 := 1);
  var u2 : S := s->(f1 := 1)->(f2 := 2);
  var u4 : S := s->(f1 := 1)->(f2 := 2)->(f3 := 3)->(f4 := 4);
};

procedure chained_updates_nonatom (s : Sequence S) returns ()
{
  var u1 : S := Sequence.select(s, 0)->(f1 := 1);
  var u2 : S := Sequence.select(s, 0)->(f1 := 1)->(f2 := 2);
  var u4 : S := Sequence.select(s, 0)->(f1 := 1)->(f2 := 2)->(f3 := 3)->(f4 := 4);
};

#end
#guard match betaReducedExprSizeOf chainedUpdate "u1" "chained_updates",
    betaReducedExprSizeOf chainedUpdate "u2" "chained_updates",
    betaReducedExprSizeOf chainedUpdate "u4" "chained_updates" with
  | .ok size1, .ok size2, .ok size4 => size4 - size2 ≤ 2 * (size2 - size1) --linear growth
  | _, _, _ => false


#guard match betaReducedExprSizeOf chainedUpdate "u1" "chained_updates_nonatom",
    betaReducedExprSizeOf chainedUpdate "u2" "chained_updates_nonatom",
    betaReducedExprSizeOf chainedUpdate "u4" "chained_updates_nonatom" with
  | .ok size1, .ok size2, .ok size4 => size4 - size2 ≤ 2 * (size2 - size1) --linear growth
  | _, _, _ => false


private def scopedUpdates : StrataDDM.Program :=
#strata
program Boole;

struct S { x : int, y : int };
struct Box (A : Type) { value : A, keep : A };

procedure scoped_update (s : S) returns ()
{
  assert ∀ i : int . s->(x := i)->x:int == i;
  assert ∀ i : int . s->(x := s->(y := i)->y:int)->x:int == i;
  assert ∀ b : S . b->(x := 1)->x:int == 1;
  assert ∀ i : int . s->(x := i)->(x := i + 1)->(x := i + 2)->x:int == i + 2;
  assert ∀ i : int, j : int . s->(x := i)->(y := j)->(x := 1)->(y := 2)->x:int == 1;
};

procedure generic_update<T> (b : Box T, v1 : T, v2 : T) returns ()
{
  var updated : Box T := b->(value := v1)->(value := v2);
  assert updated->value:T == v2;
};

procedure updateDependency (s : S) returns (){
  var s' : S := s->(x := 1)->(y := s->x:int);
  assert s'->y:int == s->x:int;
  assert s'->y:int == 1; //should fail
  assert s'->x:int == 1;
};

procedure overwriteShadowed (s : S) returns () {
  var r : S := s->(x := 1)->(x := 2);
  assert r->x:int == 2;
  assert r->x:int == 1; //should fail
};

function incX(s : S) : S {
  s->(x := s->x:int + 1)->(y := 0)
}

axiom [ax_update]: ∀ s : S . s->(x := 5)->(x := 6)->x:int == 6;

procedure spec_updates(s : S) returns (r : S)
spec {
  requires s->(x := 1)->(y := 2)->x:int == 1;
  ensures r == s->(x := 1)->(y := 2);
  ensures incX(s)->x:int == s->x:int + 1;
}
{
  r := s->(x := 1)->(y := 2);
};


#end

/--
info:

Obligation assert_10_4273: failed!

Result obtained during evaluation.
---
info:
Obligation: assert_0_3470
Property: assert
Result: ✅ pass

Obligation: assert_1_3519
Property: assert
Result: ✅ pass

Obligation: assert_2_3585
Property: assert
Result: ✅ pass

Obligation: assert_3_3632
Property: assert
Result: ✅ pass

Obligation: assert_4_3713
Property: assert
Result: ✅ pass

Obligation: assert_5_3932
Property: assert
Result: ✅ pass

Obligation: assert_6_4062
Property: assert
Result: ✅ pass

Obligation: assert_7_4094
Property: assert
Result: ❌ fail

Obligation: assert_8_4133
Property: assert
Result: ✅ pass

Obligation: assert_9_4249
Property: assert
Result: ✅ pass

Obligation: assert_10_4273
Property: assert
Result: ❌ fail

Obligation: spec_updates_ensures_12_4547
Property: assert
Result: ✅ pass

Obligation: spec_updates_ensures_13_4585
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" scopedUpdates (options := .quiet)


private def structKeepFieldExpression : StrataDDM.Program :=
#strata
program Boole;

struct FE { limbs : Map int int, item : int };

procedure upd_missing_bound (s : Sequence FE, xs : Sequence int, arr : Map int int) returns ()
spec{
  requires Sequence.length(s) > 10;
  requires Sequence.length(xs) > 10;
}
{
  var t : FE := new FE {limbs := arr, item := 0};
  var u : FE := Sequence.select(s, 10)->(limbs := arr)->(item := 1);
  var seed : FE := new FE {limbs := arr, item := 0};
  var overwritten : FE :=
    seed->(item := Sequence.select(xs, 10))->(item := 1);
};

#end

/--info:
Obligation: init_calls_Sequence.select_0
Property: out-of-bounds access check
Result: ✅ pass

Obligation: init_calls_Sequence.select_0_1
Property: out-of-bounds access check
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" structKeepFieldExpression (options := .quiet)
