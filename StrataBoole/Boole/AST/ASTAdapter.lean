/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Batteries.Data.List.Basic
public import StrataBoole.Boole
public import StrataBoole.Boole.FrontendDraft.NameResolution
public import StrataDDM.Util.DecimalRat
import all StrataDDM.Util.DecimalRat

/-! Convert the generated grammar to Boole's source AST. -/

public section
namespace Strata.Boole.AST
open StrataDDM

abbrev AdapterError := ResolutionError

@[cbv_eval] private theorem decimal_toRat (d : StrataDDM.Decimal) :
    d.toRat = if d.exponent < 0 then mkRat d.mantissa (10 ^ d.exponent.natAbs)
      else Rat.ofInt (d.mantissa * 10 ^ d.exponent.natAbs) := rfl

/-- The adapter retains lexical declarations for standalone expressions and blocks. The innermost local occupies index zero. -/
structure ReadScope where
  names : GlobalContext := {}
  locals : List Binding := []
  globals : List Binding := []
  commands : List Command := []
  recursiveFunctions : List String := []
  typeParams : List String := []

mutual

/-- Resolve type variables and restore source argument order in every type position. -/
def readType (scope : ReadScope) (type : Boole.Type) :
    Except AdapterError TypeExpr := do
  match type with
  | .bvar range index =>
    let some name := scope.typeParams.reverse[index]? | throw ⟨range, "Unknown type parameter"⟩
    return .parameter name
  | .tvar _ name => return .parameter name
  | .fvar range index ⟨args⟩ =>
    let some (name, _) := scope.names.vars[index]? | throw ⟨range, "Unknown type constructor"⟩
    -- DDM stores arguments of applied types in reverse order.
    return .named name (← readTypeList scope args).reverse
  | .arrow _ domain codomain =>
    return .arrow (← readType scope domain) (← readType scope codomain)
  | .Map _ value key =>
    return .map (← readType scope key) (← readType scope value)
  | .Sequence _ element => return .sequence (← readType scope element)
  | .Set _ element => return .set (← readType scope element)
  | .pair _ second first =>
    return .pair (← readType scope first) (← readType scope second)
  | .option _ element => return .option (← readType scope element)
  | .bool _ => return .bool
  | .int _ => return .int
  | .nat _ => return .nat
  | .real _ => return .real
  | .string _ => return .string
  | .regex _ => return .regex
  | .bv range width =>
    match width with
    | .W1 _ => return .bitvec 1
    | .W8 _ => return .bitvec 8
    | .W16 _ => return .bitvec 16
    | .W32 _ => return .bitvec 32
    | .W64 _ => return .bitvec 64
    | .W128 _ => return .bitvec 128
    | _ => throw ⟨range, "Unsupported bitvector width"⟩
  | other => throw ⟨other.toAst.ann, "Expected a type, got a width marker"⟩
termination_by structural type

private def readTypeList (scope : ReadScope) : List Boole.Type → Except AdapterError (List TypeExpr)
  | [] => .ok []
  | x :: xs => do return (← readType scope x) :: (← readTypeList scope xs)
termination_by structural xs => xs

end

private def readBinding (scope : ReadScope) (binding : BooleDDM.Bind SourceRange) : Except AdapterError Binding :=
  match binding with
  | .bind_mk range name types type => do
    if types.val.isSome then throw ⟨range, "Polymorphic variable bindings are unsupported"⟩
    return ⟨name.val, ← readType scope type⟩

private def readMonoBinding (scope : ReadScope) : BooleDDM.MonoBind SourceRange → Except AdapterError Binding
  | .mono_bind_mk _ name type => do return ⟨name.val, ← readType scope type⟩

private def readLocalBinding (scope : ReadScope) (range : SourceRange) (binding : Binding) :
    Except AdapterError Binding :=
  if scope.locals.any (·.name == binding.name) then
    .error ⟨range, s!"Duplicate local name '{binding.name}'"⟩
  else .ok binding

private def readDeclList (range : SourceRange) (scope : ReadScope) :
    BooleDDM.DeclList SourceRange → Except AdapterError (List Binding × ReadScope)
  | .declAtom _ source => do
    let binding ← readLocalBinding scope range (← readBinding scope source)
    return ([binding], { scope with locals := binding :: scope.locals })
  | .declPush _ rest source => do
    let (bindings, scope) ← readDeclList range scope rest
    let binding ← readLocalBinding scope range (← readBinding scope source)
    return (bindings ++ [binding], { scope with locals := binding :: scope.locals })

/-- An expression binder may shadow an outer local. Names within the same
group must be distinct. DDM numbers the last declaration first. -/
private def readBinders (range : SourceRange) (scope : ReadScope)
    (decls : BooleDDM.DeclList SourceRange) : Except AdapterError (List Binding × ReadScope) := do
  let (bindings, inner) ← readDeclList range { scope with locals := [] } decls
  return (bindings, { scope with locals := inner.locals ++ scope.locals })

mutual

private def readPattern (scope : ReadScope) :
    BooleDDM.Pattern SourceRange → Except AdapterError Pattern
  | .pattern_wild _ => pure .wildcard
  | .pattern_none _ => pure .none
  | .pattern_var _ name type => do return .bind ⟨name.val, ← readType scope type⟩
  | .pattern_pair _ a b => do return .pair (← readPattern scope a) (← readPattern scope b)
  | .pattern_some _ p => do return .some (← readPattern scope p)
  | .pattern_ctor _ name ⟨_, ⟨args⟩⟩ => do return .ctor name.val (← readPatterns scope args)
termination_by structural pattern => pattern

private def readPatterns (scope : ReadScope) :
    List (BooleDDM.Pattern SourceRange) → Except AdapterError (List Pattern)
  | [] => pure []
  | p :: ps => do return (← readPattern scope p) :: (← readPatterns scope ps)
termination_by structural patterns => patterns

end

private def readArmPattern (scope : ReadScope) (source : BooleDDM.Pattern SourceRange) :
    Except AdapterError (Pattern × ReadScope) := do
  let pattern ← readPattern scope source
  let names := pattern.bindings.map Binding.name
  unless names.Nodup do throw ⟨source.toAst.ann, "Duplicate binding in pattern"⟩
  return (pattern, { scope with locals := pattern.bindings.reverse ++ scope.locals })

-- Lean also uses this budget to generate readSyntax's equation lemmas on demand.
set_option maxHeartbeats 1200000 in
mutual

/-- Convert the whole expression and resolve lexical names before execution. -/
private def readSyntax (scope : ReadScope) : Boole.Expr → Except AdapterError Expr
  | .natToInt range n => .ok (.literal (.int n.val) { range })
  | .btrue range => .ok (.literal (.bool true) { range })
  | .bfalse range => .ok (.literal (.bool false) { range })
  -- A string literal is now a list of code points of a carrier. A code point that is not a
  -- `Char` is read as `'\0'`.
  | .strLit range s =>
    .ok (.literal (.string (String.ofList (s.val.elems.toList.map Char.ofNat))) { range })
  | .realLit range d => .ok (.literal (.real d.val.toRat) { range })
  | .fracLit range numerator denominator =>
    if denominator.val = 0 then .error ⟨range, "fracLit: denominator must be non-zero"⟩
    else .ok (.literal (.real (mkRat (Int.ofNat numerator.val) denominator.val)) { range })
  | .bv1Lit range n => .ok (.literal (.bitvec 1 (BitVec.ofNat 1 n.val)) { range })
  | .bv8Lit range n => .ok (.literal (.bitvec 8 (BitVec.ofNat 8 n.val)) { range })
  | .bv16Lit range n => .ok (.literal (.bitvec 16 (BitVec.ofNat 16 n.val)) { range })
  | .bv32Lit range n => .ok (.literal (.bitvec 32 (BitVec.ofNat 32 n.val)) { range })
  | .bv64Lit range n => .ok (.literal (.bitvec 64 (BitVec.ofNat 64 n.val)) { range })
  | .bv128Lit range n => .ok (.literal (.bitvec 128 (BitVec.ofNat 128 n.val)) { range })
  | .bvar range index => do
    if let some binding := scope.locals[index]? then
      return .variable (.local binding.name) { range }
    let some name := scope.recursiveFunctions[index - scope.locals.length]?
      | throw ⟨range, s!"Unknown local index {index}"⟩
    return .symbol name { range }
  | .fvar range index => do
    let some (name, kind) := scope.names.vars[index]?
      | throw ⟨range, s!"Unknown global index {index}"⟩
    if scope.globals.any (·.name == name) then return .variable (.global name) { range }
    match kind with
    | .expr _ => return .symbol name { range }
    | _ => throw ⟨range, s!"Unsupported free reference '{name}'"⟩
  | .forall range ds body | .forall_unicode range ds body => do
    let (bindings, inner) ← readBinders range scope ds
    return Expr.quant.forall bindings [] (← readSyntax inner body) { range }
  | .forallT range ds ts body | .forall_unicodeT range ds ts body => do
    let (bindings, inner) ← readBinders range scope ds
    return Expr.quant.forall bindings (← readTriggers inner ts) (← readSyntax inner body) { range }
  | .exists range ds body | .exists_unicode range ds body => do
    let (bindings, inner) ← readBinders range scope ds
    return Expr.quant.exists bindings [] (← readSyntax inner body) { range }
  | .existsT range ds ts body | .exists_unicodeT range ds ts body => do
    let (bindings, inner) ← readBinders range scope ds
    return Expr.quant.exists bindings (← readTriggers inner ts) (← readSyntax inner body) { range }
  | .match_expr range _ _ e p body ⟨_, ⟨arms⟩⟩ => do
    let scrutinee ← readSyntax scope e
    let (pattern, inner) ← readArmPattern scope p
    let first := (pattern, ← readSyntax inner body)
    return .pattern_match scrutinee (first :: (← readMatchArms scope arms)) { range }
  | .matches_expr range _ e p => do
    let (pattern, _) ← readArmPattern scope p
    return .pattern_match (← readSyntax scope e)
      [(pattern, .literal (.bool true) { range }), (.wildcard, .literal (.bool false) { range })] { range }
  | .matches_expr_and range _ e p body => do
    let (pattern, inner) ← readArmPattern scope p
    return .pattern_match (← readSyntax scope e)
      [(pattern, ← readSyntax inner body), (.wildcard, .literal (.bool false) { range })] { range }
  | .matches_expr_impl range _ e p body => do
    let (pattern, inner) ← readArmPattern scope p
    return .pattern_match (← readSyntax scope e)
      [(pattern, ← readSyntax inner body), (.wildcard, .literal (.bool true) { range })] { range }
  | .lambda range _ ds body => do
    let (bindings, inner) ← readBinders range scope ds
    return .lambda bindings (← readSyntax inner body) { range }
  | .let_in_expr range source value body => do
    let binding ← readMonoBinding scope source
    let inner := { scope with locals := binding :: scope.locals }
    return .let_in binding (← readSyntax scope value) (← readSyntax inner body) { range }
  | .app range f a | .apply_expr range _ _ f a => do
    return .apply (← readSyntax scope f) (← readSyntax scope a) { range }
  | .not range a => do return .unary .not (← readSyntax scope a) { range }
  | .neg_expr range _ a => do return .unary .neg (← readSyntax scope a) { range }
  | .add_expr range _ a b => do
    return .binary .add (← readSyntax scope a) (← readSyntax scope b) { range }
  | .sub_expr range _ a b => do
    return .binary .sub (← readSyntax scope a) (← readSyntax scope b) { range }
  | .mul_expr range _ a b => do
    return .binary .mul (← readSyntax scope a) (← readSyntax scope b) { range }
  | .div_expr range _ a b => do
    return .binary .div (← readSyntax scope a) (← readSyntax scope b) { range }
  | .mod_expr range _ a b => do
    return .binary .mod (← readSyntax scope a) (← readSyntax scope b) { range }
  | .lt range _ a b => do
    return .binary .lt (← readSyntax scope a) (← readSyntax scope b) { range }
  | .le range _ a b => do
    return .binary .le (← readSyntax scope a) (← readSyntax scope b) { range }
  | .gt range _ a b => do
    return .binary .gt (← readSyntax scope a) (← readSyntax scope b) { range }
  | .ge range _ a b => do
    return .binary .ge (← readSyntax scope a) (← readSyntax scope b) { range }
  | .equal range _ a b => do
    return .binary .eq (← readSyntax scope a) (← readSyntax scope b) { range }
  | .not_equal range _ a b => do
    return .binary .ne (← readSyntax scope a) (← readSyntax scope b) { range }
  | .ext_equal range _ a b => do
    return .binary .extEq (← readSyntax scope a) (← readSyntax scope b) { range }
  | .and range a b => do return .binary .and (← readSyntax scope a) (← readSyntax scope b) { range }
  | .or range a b => do return .binary .or (← readSyntax scope a) (← readSyntax scope b) { range }
  | .implies range a b => do return .binary .implies (← readSyntax scope a) (← readSyntax scope b) { range }
  | .equiv range a b => do return .binary .iff (← readSyntax scope a) (← readSyntax scope b) { range }
  | .if range _ guard yes no => do
    return .conditional (← readSyntax scope guard)
      (← readSyntax scope yes) (← readSyntax scope no) { range }
  | .bvnot range _ a => do return .unary .bitNot (← readSyntax scope a) { range }
  | .bvand range _ a b => do
    return .binary .bitAnd (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvor range _ a b => do
    return .binary .bitOr (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvxor range _ a b => do
    return .binary .bitXor (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvshl range _ a b => do
    return .binary .shl (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvushr range _ a b => do
    return .binary .logicalShr (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvsshr range _ a b => do
    return .binary .arithmeticShr (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvsdiv range _ a b => do
    return .binary .signedDiv (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvsmod range _ a b => do
    return .binary .signedMod (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvslt range _ a b => do
    return .binary .signedLt (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvsle range _ a b => do
    return .binary .signedLe (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvsgt range _ a b => do
    return .binary .signedGt (← readSyntax scope a) (← readSyntax scope b) { range }
  | .bvsge range _ a b => do
    return .binary .signedGe (← readSyntax scope a) (← readSyntax scope b) { range }
  | .as_uint range _ a => do return .unary .asUInt (← readSyntax scope a) { range }
  | .as_sint range _ a => do return .unary .asSInt (← readSyntax scope a) { range }
  | .as_bv1 range a => do return .unary (.intToBitvec 1) (← readSyntax scope a) { range }
  | .as_bv8 range a => do return .unary (.intToBitvec 8) (← readSyntax scope a) { range }
  | .as_bv16 range a => do return .unary (.intToBitvec 16) (← readSyntax scope a) { range }
  | .as_bv32 range a => do return .unary (.intToBitvec 32) (← readSyntax scope a) { range }
  | .as_bv64 range a => do return .unary (.intToBitvec 64) (← readSyntax scope a) { range }
  | .as_bv128 range a => do return .unary (.intToBitvec 128) (← readSyntax scope a) { range }
  | .unaryArithInt range (.int_neg _) a => do return .unary .neg (← readSyntax scope a) { range }
  | .binaryArithBasicInt range f a b => do
    let op := match f with
      | .int_add _ => BinaryOp.add | .int_sub _ => BinaryOp.sub | .int_mul _ => BinaryOp.mul
    return .binary op (← readSyntax scope a) (← readSyntax scope b) { range }
  | .binaryArithDivModInt range f a b => do
    let op := match f with
      | .int_div _ => BinaryOp.div | .int_mod _ => BinaryOp.mod
    return .binary op (← readSyntax scope a) (← readSyntax scope b) { range }
  | .binaryCmpBaseInt range f a b => do
    let op := match f with
      | .int_lt _ => BinaryOp.lt | .int_le _ => BinaryOp.le
      | .int_gt _ => BinaryOp.gt | .int_ge _ => BinaryOp.ge
    return .binary op (← readSyntax scope a) (← readSyntax scope b) { range }
  | .nat_toInt range a => do return .unary .natToInt (← readSyntax scope a) { range }
  | .nat_fromInt range a => do return .unary .intToNat (← readSyntax scope a) { range }
  | .nat_add range a b => do return .binary .add (← readSyntax scope a) (← readSyntax scope b) { range }
  | .nat_sub range a b => do return .binary .sub (← readSyntax scope a) (← readSyntax scope b) { range }
  | .nat_mul range a b => do return .binary .mul (← readSyntax scope a) (← readSyntax scope b) { range }
  | .nat_div range a b => do return .binary .div (← readSyntax scope a) (← readSyntax scope b) { range }
  | .nat_mod range a b => do return .binary .mod (← readSyntax scope a) (← readSyntax scope b) { range }
  | .nat_lt range a b => do return .binary .lt (← readSyntax scope a) (← readSyntax scope b) { range }
  | .nat_le range a b => do return .binary .le (← readSyntax scope a) (← readSyntax scope b) { range }
  | .nat_gt range a b => do return .binary .gt (← readSyntax scope a) (← readSyntax scope b) { range }
  | .nat_ge range a b => do return .binary .ge (← readSyntax scope a) (← readSyntax scope b) { range }
  | .unaryArithReal range (.real_neg _) a => do return .unary .neg (← readSyntax scope a) { range }
  | .binaryArithBasicReal range f a b => do
    let op := match f with
      | .real_add _ => BinaryOp.add | .real_sub _ => BinaryOp.sub | .real_mul _ => BinaryOp.mul
    return .binary op (← readSyntax scope a) (← readSyntax scope b) { range }
  | .binaryArithDivModReal range (.real_div _) a b =>
    do return .binary .div (← readSyntax scope a) (← readSyntax scope b) { range }
  | .binaryCmpBaseReal range f a b => do
    let op := match f with
      | .real_lt _ => BinaryOp.lt | .real_le _ => BinaryOp.le
      | .real_gt _ => BinaryOp.gt | .real_ge _ => BinaryOp.ge
    return .binary op (← readSyntax scope a) (← readSyntax scope b) { range }
  | .map_const range k _ x => do
    return .unary (.mapConst (← readType scope k)) (← readSyntax scope x) { range }
  | .map_get range _ _ m i => do
    return .binary .mapGet
      (← readSyntax scope m) (← readSyntax scope i) { range }
  | .map_set range _ _ m i x => do
    return .ternary .mapSet
      (← readSyntax scope m) (← readSyntax scope i) (← readSyntax scope x) { range }
  | .seq_length range _ xs => do
    return .unary .seqLength (← readSyntax scope xs) { range }
  | .seq_drop_first range _ xs => do
    return .unary .seqDropFirst (← readSyntax scope xs) { range }
  | .seqSelectOp range _ op xs i => do
    let check := match op with
      | .seq_select _ => BoundsCheck.checked
      | .seq_select_unsafe _ => .unchecked
    return .binary (.seqSelect check) (← readSyntax scope xs) (← readSyntax scope i) { range }
  | .seqUpdateOp range _ op xs i x => do
    let check := match op with
      | .seq_update _ => BoundsCheck.checked
      | .seq_update_unsafe _ => .unchecked
    return .ternary (.seqUpdate check)
      (← readSyntax scope xs) (← readSyntax scope i) (← readSyntax scope x) { range }
  | .seqSliceOp range _ op xs n => do
    let op := match op with
      | .seq_take _ => BinaryOp.seqTake .checked
      | .seq_take_unsafe _ => .seqTake .unchecked
      | .seq_drop _ => .seqDrop .checked
      | .seq_drop_unsafe _ => .seqDrop .unchecked
    return .binary op (← readSyntax scope xs) (← readSyntax scope n) { range }
  | .seq_skip range _ xs n => do
    return .binary (.seqDrop .checked) (← readSyntax scope xs) (← readSyntax scope n) { range }
  | .seq_subrange range _ xs lo hi => do
    return .ternary .seqSubrange
      (← readSyntax scope xs) (← readSyntax scope lo) (← readSyntax scope hi) { range }
  | .seq_append range _ xs x => do
    return .binary .seqAppend (← readSyntax scope xs) (← readSyntax scope x) { range }
  | .seq_build range _ xs x => do
    return .binary .seqBuild (← readSyntax scope xs) (← readSyntax scope x) { range }
  | .seq_contains range _ xs x => do
    return .binary .seqContains (← readSyntax scope xs) (← readSyntax scope x) { range }
  | .seq_empty range t => do return .seqLiteral (← readType scope t) [] { range }
  | .seq_empty_int range => .ok (.seqLiteral .int [] { range })
  | .seq_of_int range ⟨_, ⟨xs⟩⟩ => do
    return .seqLiteral .int (← readExprList scope xs) { range }
  | .seq_empty_bv8 range => .ok (.seqLiteral (.bitvec 8) [] { range })
  | .seq_of_bv8 range ⟨_, ⟨xs⟩⟩ => do
    return .seqLiteral (.bitvec 8) (← readExprList scope xs) { range }
  | .seq_empty_bv16 range => .ok (.seqLiteral (.bitvec 16) [] { range })
  | .seq_of_bv16 range ⟨_, ⟨xs⟩⟩ => do
    return .seqLiteral (.bitvec 16) (← readExprList scope xs) { range }
  | .seq_empty_bv32 range => .ok (.seqLiteral (.bitvec 32) [] { range })
  | .seq_of_bv32 range ⟨_, ⟨xs⟩⟩ => do
    return .seqLiteral (.bitvec 32) (← readExprList scope xs) { range }
  | .seq_empty_bv64 range => .ok (.seqLiteral (.bitvec 64) [] { range })
  | .seq_of_bv64 range ⟨_, ⟨xs⟩⟩ => do
    return .seqLiteral (.bitvec 64) (← readExprList scope xs) { range }
  | .pair_mk range _ _ x y => do
    return .binary .pair
      (← readSyntax scope x) (← readSyntax scope y) { range }
  | .pair_fst range _ _ p => do
    return .unary .fst (← readSyntax scope p) { range }
  | .pair_snd range _ _ p => do
    return .unary .snd (← readSyntax scope p) { range }
  | .pair_isPair range _ _ p => do
    return .unary .isPair (← readSyntax scope p) { range }
  | .option_some range _ x => do
    return .unary .optionSome (← readSyntax scope x) { range }
  | .option_none range t => do return .optionNone (← readType scope t) { range }
  | .option_isSome range _ x => do
    return .unary .isSome (← readSyntax scope x) { range }
  | .option_isNone range _ x => do
    -- Both nodes refer to the same source test. The operand occurs exactly once.
    return .unary .not (.unary .isSome (← readSyntax scope x) { range }) { range }
  | .option_get range _ x => do
    return .unary .optionGet (← readSyntax scope x) { range }
  | .option_getOrElse range _ x d => do
    return .binary .getOrElse (← readSyntax scope x) (← readSyntax scope d) { range }
  | .old range _ a => do return .old (← readSyntax scope a) { range }
  | expr => .error ⟨expr.toAst.ann, "Unsupported source expression"⟩
termination_by structural expr => expr

private def readMatchArms (scope : ReadScope) :
    List (BooleDDM.MatchRest SourceRange) → Except AdapterError (List (Pattern × Expr))
  | [] => pure []
  | .match_tail_arm _ p body :: rest => do
    let (pattern, inner) ← readArmPattern scope p
    return (pattern, ← readSyntax inner body) :: (← readMatchArms scope rest)
termination_by structural arms => arms

private def readExprList (scope : ReadScope) : List Boole.Expr → Except AdapterError (List Expr)
  | [] => .ok []
  | x :: xs => do return (← readSyntax scope x) :: (← readExprList scope xs)
termination_by structural xs => xs

private def readTrigger (scope : ReadScope) :
    BooleDDM.TriggerGroup SourceRange → Except AdapterError (List Expr)
  | .trigger _ ⟨_, ⟨xs⟩⟩ => readExprList scope xs
termination_by structural group => group

private def readTriggers (scope : ReadScope) :
    BooleDDM.Triggers SourceRange → Except AdapterError (List (List Expr))
  | .triggersAtom _ group => do return [← readTrigger scope group]
  | .triggersPush _ rest group => do
    return (← readTriggers scope rest) ++ [← readTrigger scope group]
termination_by structural groups => groups

end

-- Generate the unfolding equation once for proofs that simplify adapted programs.
private theorem readExpr_int_add (scope : ReadScope) (r : SourceRange) (x y : Boole.Expr) :
    readSyntax scope (.binaryArithBasicInt r (.int_add r) x y) =
      readSyntax scope (.add_expr r (.int r) x y) := by
  rw [readSyntax.eq_def, readSyntax.eq_def scope (.add_expr r (.int r) x y)]

private def readTarget (scope : ReadScope) (range : SourceRange) (name : String) :
    Except AdapterError Variable :=
  if scope.locals.any (·.name == name) then .ok (.local name)
  else if scope.globals.any (·.name == name) then .ok (.global name)
  else .error ⟨range, s!"Unknown assignment target '{name}'"⟩

private def readLabel (label : Option (BooleDDM.Label SourceRange)) : Option String :=
  label.map fun | .label _ name => name.val

private def readGuard (scope : ReadScope) :
    BooleDDM.ExprOrNondet SourceRange → Except AdapterError (Option Expr)
  | .condDet _ expr => some <$> readSyntax scope expr
  | .condNondet _ => pure none

private def readMeasure (scope : ReadScope) :
    Option (BooleDDM.Measure SourceRange) → Except AdapterError (Option Expr)
  | none => pure none
  | some (.measure_mk _ expr) => some <$> readSyntax scope expr

private def readInvariants (scope : ReadScope) :
    BooleDDM.Invariants SourceRange → Except AdapterError (List Invariant)
  | .nilInvariants _ => pure []
  | .consInvariants range label expr rest => do
    return ⟨readLabel label.val, ← readSyntax scope expr, range⟩ :: (← readInvariants scope rest)

private def readAttributeKey :
    BooleDDM.MetadataAnnKey SourceRange → Option String × String
  | .mdAnnKeyBare _ name => (none, name.val)
  | .mdAnnKeyPrefixed _ qualifier name => (some qualifier.val, name.val)

private def readAttribute (scope : ReadScope) :
    BooleDDM.MetadataAnnEntry SourceRange → Except AdapterError Attribute
  | .mdAnnFlag range key =>
    let (qualifier, name) := readAttributeKey key
    pure ⟨qualifier, name, none, range⟩
  | .mdAnnKV range key value => do
    let (qualifier, name) := readAttributeKey key
    let value ← match value with
      | .mdAnnValStr _ s => pure (.text s.val)
      | .mdAnnValExpr _ e => AttributeValue.expression <$> readSyntax scope e
    return ⟨qualifier, name, some value, range⟩

private def readSource (scope : ReadScope) (range : SourceRange)
    (annotations : Option (BooleDDM.MetadataAnn SourceRange) := none) :
    Except AdapterError SourceInfo := do
  let attributes ← match annotations with
    | none => pure []
    | some (.mdAnn _ entries) => entries.val.toList.mapM (readAttribute scope)
  return ⟨range, attributes⟩

private def readCallArg (scope : ReadScope) :
    BooleDDM.CallArg SourceRange → Except AdapterError Expr
  | .callArgExpr _ expr => readSyntax scope expr
  | .callArgOut range _ | .callArgInout range _ =>
    .error ⟨range, "Use Boole returns and modifies for call outputs"⟩

mutual

private def readStatementSyntax (scope : ReadScope) (stmt : BooleDDM.Statement SourceRange) :
    Except AdapterError Statement := do
  match stmt with
  | .varStatement range ann (.declAtom _ binding) =>
    return .declare (← readLocalBinding scope range (← readBinding scope binding))
      (← readSource scope range ann.val)
  | .initStatement range ann type name rhs =>
    let binding ← readLocalBinding scope range ⟨name.val, ← readType scope type⟩
    return .initialize binding (← readSyntax scope rhs) (← readSource scope range ann.val)
  | .assign range ann _ (.lhsIdent _ name) rhs =>
    return .assign (← readTarget scope range name.val) (← readSyntax scope rhs)
      (← readSource scope range ann.val)
  | .assert range ann label expr =>
    return .assert (← readSyntax scope expr) (readLabel label.val) (← readSource scope range ann.val)
  | .assume range ann label expr =>
    return .assume (← readSyntax scope expr) (readLabel label.val) (← readSource scope range ann.val)
  | .cover range ann label expr =>
    return .cover (← readSyntax scope expr) (readLabel label.val) (← readSource scope range ann.val)
  | .if_statement range ann guard yes (.else1 _ no) =>
    return .branch (← readGuard scope guard) (← readBlockSyntax scope yes) (← readBlockSyntax scope no)
      (← readSource scope range ann.val)
  | .if_statement range ann guard yes (.else0 _) =>
    return .branch (← readGuard scope guard) (← readBlockSyntax scope yes) []
      (← readSource scope range ann.val)
  | .while_statement range ann guard measure invariants body =>
    let spec := ⟨← readInvariants scope invariants, ← readMeasure scope measure.val⟩
    return .loop (← readGuard scope guard) (← readBlockSyntax scope body) spec (← readSource scope range ann.val)
  | .block_statement range ann label body =>
    return .block (← readBlockSyntax scope body) label.val (← readSource scope range ann.val)
  | .boole_call_statement range outputs callee inputs =>
    return .call callee.val (← inputs.val.toList.mapM (readSyntax scope))
      (← outputs.val.toList.mapM (fun name => readTarget scope name.ann name.val))
      (← readSource scope range)
  | .call_statement range ann callee inputs =>
    return .call callee.val (← inputs.val.toList.mapM (readCallArg scope)) []
      (← readSource scope range ann.val)
  | .havoc_statement range ann name =>
    return .havoc (← readTarget scope range name.val) (← readSource scope range ann.val)
  | .choose_assign range lhs witness predicate =>
    let witness ← readMonoBinding scope witness
    let predicate ← readSyntax { scope with locals := witness :: scope.locals } predicate
    return .choose (← readTarget scope range lhs.val) witness predicate (← readSource scope range)
  | .exit_statement range ann label =>
    return .exit label.val (← readSource scope range ann.val)
  | _ => throw ⟨stmt.toAst.ann, "Unsupported source statement"⟩
termination_by sizeOf stmt
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Declarations extend the remainder of a block, in source order. -/
private def readStatementsSyntax (scope : ReadScope) (stmts : List (BooleDDM.Statement SourceRange)) :
    Except AdapterError (List Statement) := do
  match stmts with
  | [] => return []
  | .varStatement range ann (decls@(.declPush ..)) :: rest =>
    let (bindings, nextScope) ← readDeclList range scope decls
    let source ← readSource scope range ann.val
    return bindings.map (fun binding => .declare binding source) ++ (← readStatementsSyntax nextScope rest)
  | stmt :: rest =>
    let statement ← readStatementSyntax scope stmt
    let nextScope := match statement with
      | .declare binding _ | .initialize binding _ _ =>
        { scope with locals := binding :: scope.locals }
      | _ => scope
    return statement :: (← readStatementsSyntax nextScope rest)
termination_by sizeOf stmts

private def readBlockSyntax (scope : ReadScope) (block : BooleDDM.Block SourceRange) :
    Except AdapterError (List Statement) :=
  match block with
  | .block _ statements => readStatementsSyntax scope statements.val.toList
termination_by sizeOf block
decreasing_by
  simp_wf
  cases statements with
  | mk _ statements =>
    cases statements
    simp_all
    omega

end

private def readParameter (scope : ReadScope) : BooleDDM.Binding SourceRange → Except AdapterError Binding
  | .mkBinding _ name (.expr ty) => do return ⟨name.val, ← readType scope ty⟩
  | binding => .error ⟨binding.toAst.ann, "Unsupported Boole input parameter"⟩

private def readParameters (scope : ReadScope) : BooleDDM.Bindings SourceRange → Except AdapterError (List Binding)
  | .mkBindings _ bindings => bindings.val.toList.mapM (readParameter scope)

private def readOutputDeclarations (scope : ReadScope) : BooleDDM.MonoDeclList SourceRange → Except AdapterError (List Binding)
  | .monoDeclAtom _ binding => do return [← readMonoBinding scope binding]
  | .monoDeclPush _ rest binding => do
    return (← readOutputDeclarations scope rest) ++ [← readMonoBinding scope binding]

private def readTypeParams : BooleDDM.TypeArgs SourceRange → List String
  | .type_args _ args => args.val.toList.map fun | .type_var _ name => name.val

private def readSpecClause (scope : ReadScope) :
    BooleDDM.SpecElt SourceRange → Except AdapterError SpecClause
  | .requires_spec range label free expr => do
    return .requires (← readSyntax scope expr) (readLabel label.val) free.val.isSome range
  | .ensures_spec range label free expr => do
    return .ensures (← readSyntax scope expr) (readLabel label.val) free.val.isSome range
  | .modifies_spec range globals =>
    pure (.modifies (globals.val.toList.map (·.val)) range)

private def readSpecification (scope : ReadScope) :
    Option (BooleDDM.Spec SourceRange) → Except AdapterError (List SpecClause)
  | none => pure []
  | some (.spec_mk _ clauses) => clauses.val.toList.mapM (readSpecClause scope)
  | some (.spec_separation_mk range _ _) => .error ⟨range, "`spec separation` is unsupported in Boole"⟩

private def readProcedure (scope : ReadScope) (source : SourceInfo) (name : String)
    (types : Option (BooleDDM.TypeArgs SourceRange)) (params : BooleDDM.Bindings SourceRange)
    (returns : Option (BooleDDM.MonoDeclList SourceRange))
    (measure : Option (BooleDDM.Measure SourceRange)) (specs : Option (BooleDDM.Spec SourceRange))
    (body : Option (BooleDDM.Block SourceRange)) (opaqueBody : Bool) :
    Except AdapterError Procedure := do
  let typeParams := (types.map readTypeParams).getD []
  let scope := { scope with typeParams }
  let inputs ← readParameters scope params
  let outputs ← returns.elim (pure []) (readOutputDeclarations scope)
  let locals := ((inputs ++ outputs).map Binding.name).reverse
  if locals.eraseDups != locals then
    throw ⟨source.range, "Duplicate input or output name"⟩
  let scope := { scope with locals := (inputs ++ outputs).reverse }
  return {
    name, inputs, outputs, source, opaqueBody
    body := ← body.mapM (readBlockSyntax scope)
    specs := ← readSpecification scope specs
    decreases := ← readMeasure scope measure
    typeParams }

private def parameterName : BooleDDM.Binding SourceRange → String
  | .mkBinding _ name _ | .outBinding _ name _ | .inoutBinding _ name _ | .casesBinding _ name _ => name.val

private def parameterList : BooleDDM.Bindings SourceRange → List (BooleDDM.Binding SourceRange)
  | .mkBindings _ list => list.val.toList

private def readTypedParameter (scope : ReadScope) (types : List String) :
    BooleDDM.Binding SourceRange → Except AdapterError Parameter
  | .mkBinding _ name (.expr type) => do return ⟨name.val, ← readType { scope with typeParams := types } type, false⟩
  | .casesBinding _ name (.expr type) => do return ⟨name.val, ← readType { scope with typeParams := types } type, true⟩
  | parameter => .error ⟨parameter.toAst.ann, "Unsupported parameter mode or kind"⟩

private def readParameterDecls (scope : ReadScope) (types : List String) :
    BooleDDM.DeclList SourceRange → Except AdapterError (List Parameter)
  | .declAtom _ (.bind_mk range name typeParams type) => do
    if typeParams.val.isSome then throw ⟨range, "Unsupported polymorphic term binding"⟩
    return [⟨name.val, ← readType { scope with typeParams := types } type, false⟩]
  | .declPush _ rest (.bind_mk range name typeParams type) => do
    if typeParams.val.isSome then throw ⟨range, "Unsupported polymorphic term binding"⟩
    return (← readParameterDecls scope types rest) ++ [⟨name.val, ← readType { scope with typeParams := types } type, false⟩]

private def ReadScope.withParameters (scope : ReadScope) (parameters : List Parameter) : ReadScope :=
  { scope with locals := (parameters.map fun p => Binding.mk p.name p.type).reverse ++ scope.locals }

private def readFunctionSignature (scope : ReadScope) (source : SourceInfo) (name : String)
    (types : Option (BooleDDM.TypeArgs SourceRange)) (bindings : BooleDDM.Bindings SourceRange)
    (result : Boole.Type) : Except AdapterError Function := do
  let typeParams := (types.map readTypeParams).getD []
  return {
    name, source, typeParams
    parameters := ← (parameterList bindings).mapM (readTypedParameter scope typeParams)
    result := ← readType { scope with typeParams := typeParams } result }

private def readFunctionDefinition (scope : ReadScope) (signature : Function)
    (specs : List (BooleDDM.SpecElt SourceRange)) (measure : Option (BooleDDM.Measure SourceRange))
    (body : Boole.Expr) (inlineBody : Bool) : Except AdapterError Function := do
  let scope := { scope.withParameters signature.parameters with typeParams := signature.typeParams }
  return { signature with
    inlineBody
    specs := ← specs.mapM (readSpecClause scope)
    decreases := ← readMeasure scope measure
    body := some (.expression (← readSyntax scope body)) }

private def readRecursiveFunction (scope : ReadScope) :
    BooleDDM.RecFnDecl SourceRange → Except AdapterError Function
  | .recfn_decl range name types bindings result specs measure body => do
    let signature ← readFunctionSignature scope ⟨range, []⟩ name.val types.val bindings result
    readFunctionDefinition scope signature specs.val.toList measure.val body false

private def readDeclLabel : Option (BooleDDM.DeclLabel SourceRange) → Option String :=
  Option.map fun | .declLabel _ name => name.val

private def readProposition (scope : ReadScope) (source : SourceInfo) (label : Option String)
    (types : List String) (params : Option (BooleDDM.DeclList SourceRange))
    (triggers : Option (BooleDDM.Triggers SourceRange)) (condition : Boole.Expr) :
    Except AdapterError Proposition := do
  let parameters ← params.elim (pure []) (readParameterDecls scope types)
  let scope := { scope.withParameters parameters with typeParams := types }
  return {
    source, label, typeParams := types, parameters
    triggers := ← triggers.elim (pure []) (readTriggers scope)
    condition := ← readSyntax scope condition }

private def readDatatypeConstructor (scope : ReadScope) (types : List String) :
    BooleDDM.Constructor SourceRange → Except AdapterError DatatypeConstructor
  | .constructor_mk _ name fields => do
    let bindings := (fields.val.map (·.val.toList)).getD []
    return ⟨name.val, ← bindings.mapM (readTypedParameter scope types)⟩

private def readDatatypeConstructors (scope : ReadScope) (types : List String) :
    BooleDDM.ConstructorList SourceRange → Except AdapterError (List DatatypeConstructor)
  | .constructorListAtom _ ctor => do return [← readDatatypeConstructor scope types ctor]
  | .constructorListPush _ rest ctor => do
    return (← readDatatypeConstructors scope types rest) ++ [← readDatatypeConstructor scope types ctor]

private def readTypeParameterNames (parameters : Option (BooleDDM.Bindings SourceRange)) :
    List String :=
  ((parameters.map parameterList).getD []).map parameterName

private def readDatatype (scope : ReadScope) :
    BooleDDM.DatatypeDecl SourceRange → Except AdapterError Datatype
  | .datatype_decl _ name parameters ctors => do
    let typeParams := readTypeParameterNames parameters.val
    return ⟨name.val, typeParams, ← readDatatypeConstructors scope typeParams ctors⟩

private def readCommand (scope : ReadScope) (command : BooleDDM.Command SourceRange) :
    Except AdapterError Command := do
  match command with
  | .command_var range binding => return .global (← readBinding scope binding) range
  | .boole_procedure range name types inputs outputs decreases specs body =>
    return .procedure (← readProcedure scope (← readSource scope range) name.val types.val
      inputs outputs.val decreases.val specs.val body.val false)
  | .command_procedure range ann name types inputs specs opaqueMark body =>
    return .procedure (← readProcedure scope (← readSource scope range ann.val) name.val types.val
      inputs none none specs.val body.val opaqueMark.val.isSome)
  | .command_constdecl range ann name type =>
    return .constant name.val (← readType scope type) none false (← readSource scope range ann.val)
  | .command_constdef range ann name type value inlineMark =>
    return .constant name.val (← readType scope type) (some (← readSyntax scope value))
      inlineMark.val.isSome (← readSource scope range ann.val)
  | .command_fndecl range ann name types bindings result =>
    return .function (← readFunctionSignature scope (← readSource scope range ann.val)
      name.val types.val bindings result)
  | .command_fndef range ann name types bindings result specs body inlineMark =>
    let signature ← readFunctionSignature scope (← readSource scope range ann.val)
      name.val types.val bindings result
    return .function (← readFunctionDefinition scope signature specs.val.toList none body inlineMark.val.isSome)
  | .command_choosefndef range name types bindings result witness predicate =>
    let signature ← readFunctionSignature scope (← readSource scope range) name.val types.val bindings result
    let .mono_bind_mk _ name type := witness
    let witness : Parameter := ⟨name.val, ← readType { scope with typeParams := signature.typeParams } type, false⟩
    let predicate ← readSyntax { scope.withParameters (signature.parameters ++ [witness]) with
      typeParams := signature.typeParams } predicate
    return .function { signature with body := some (.choice witness predicate) }
  | .command_recfndefs range ann declarations =>
    let (functions, _) ← declarations.val.toList.foldlM (init := ([], scope))
      fun (functions, scope) declaration => do
        let function ← readRecursiveFunction scope declaration
        return (functions ++ [function],
          { scope with recursiveFunctions := function.name :: scope.recursiveFunctions })
    return .recursiveFunctions functions (← readSource scope range ann.val)
  | .command_typedecl range ann name parameters =>
    return .typeDeclaration name.val (readTypeParameterNames parameters.val)
      (← readSource scope range ann.val)
  | .command_typesynonym range ann name parameters types rhs =>
    let parameters := readTypeParameterNames parameters.val
    let typeParams := (types.val.map readTypeParams).getD []
    return .typeAlias name.val parameters typeParams (← readType { scope with typeParams := parameters } rhs)
      (← readSource scope range ann.val)
  | .command_datatypes range ann types =>
    return .datatypes (← types.val.toList.mapM (readDatatype scope)) (← readSource scope range ann.val)
  | .command_axiom range ann label condition =>
    return .axiom (← readProposition scope (← readSource scope range ann.val)
      (readLabel label.val) [] none none condition)
  | .command_axiom_params range ann label params triggers condition =>
    return .axiom (← readProposition scope (← readSource scope range ann.val)
      (readDeclLabel label.val) [] (some params) triggers.val condition)
  | .command_lemma range ann label condition =>
    return .lemma (← readProposition scope (← readSource scope range ann.val)
      (readLabel label.val) [] none none condition)
  | .command_lemma_params range ann label types params triggers condition =>
    return .lemma (← readProposition scope (← readSource scope range ann.val)
      (readDeclLabel label.val) ((types.val.map readTypeParams).getD []) (some params)
      triggers.val condition)
  | .command_lemma_targs range ann label types condition =>
    return .lemma (← readProposition scope (← readSource scope range ann.val)
      (readDeclLabel label.val) (readTypeParams types) none none condition)
  | .command_distinct range ann label expressions =>
    return .distinct (← expressions.val.toList.mapM (readSyntax scope)) (readLabel label.val)
      (← readSource scope range ann.val)
  | .command_block range body => return .block (← readBlockSyntax scope body) range
  | .command_cfg_procedure range .. => throw ⟨range, "CFG procedures are unsupported in Boole"⟩
  | .command_struct range .. => throw ⟨range, "Struct declarations are not read yet"⟩

/-- Resolve all bodies against the global names of this program. -/
def readProgram (program : Boole.Program) (names : GlobalContext) : Except AdapterError Program := do
  let .prog range commands := program
  let commands := commands.val.toList
  let globals ← commands.filterMapM fun
    | .command_var _ binding => some <$> readBinding { names } binding
    | _ => pure none
  let syntaxTree : Program := ⟨← commands.mapM (readCommand { names, globals }), range⟩
  syntaxTree.resolveNames

private def ReadScope.exprScope (scope : ReadScope) : ExprScope :=
  { locals := scope.locals, globals := scope.globals, commands := scope.commands }

/-- Standalone adaptation uses the same annotation pass as a whole program. -/
def readExpr (scope : ReadScope) (e : Boole.Expr) : Except AdapterError Expr := do
  resolveExpr scope.exprScope (← readSyntax scope e)

def readStatement (scope : ReadScope) (stmt : BooleDDM.Statement SourceRange) :
    Except AdapterError Statement := do
  resolveStatement scope.exprScope (← readStatementSyntax scope stmt)

def readStatements (scope : ReadScope) (stmts : List (BooleDDM.Statement SourceRange)) :
    Except AdapterError (List Statement) := do
  resolveBlock scope.exprScope (← readStatementsSyntax scope stmts)

def readBlock (scope : ReadScope) (b : BooleDDM.Block SourceRange) :
    Except AdapterError (List Statement) := do
  resolveBlock scope.exprScope (← readBlockSyntax scope b)

end Strata.Boole.AST
