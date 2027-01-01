/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole
public import Strata.Languages.Core.Program
public import Strata.Languages.Core.Statement
public import Strata.Languages.Core.Verifier
-- `Core.verify` lives here since Strata walks obligations incrementally for every front end.
public import Strata.Languages.Core.IncrementalSolve
public import Strata.DL.Lambda.LExpr
import Strata.DL.Lambda.LExprWF
public import Strata.DL.Imperative.Stmt
import Strata.Util.Tactics
import StrataDDM.Util.DecimalRat
import Strata.Languages.Core.DDMTransform.FracLit

public section

namespace Strata.Boole

open StrataDDM
open Lambda

/-- Location of the Core expressions this translation builds. -/
abbrev booleLoc : ExprSourceLoc := ExprSourceLoc.synthesized "boole"

/-- Translation state for lowering a Boole program to Core.

    Pipeline: `Strata.Program` → `BooleDDM.Program.ofAst` → `BooleDDM.Program`
    → `toCoreProgram` → `Core.Program` → `Core.verify`

    Op-vs-var classification for free variable references is derived from
    `gctx.vars` directly (populated by the DDM elaborator with exact
    per-symbol entries for datatypes, rec-fn blocks, etc.). The only
    carve-out is `command_var` globals, which are stored as `.expr` in
    `gctx` but must be emitted as `.fvar` after lowering to procedure
    parameters — see `getFVarIsOp`. -/
structure TranslateState where
  fileName : String := ""
  gctx : GlobalContext := {}
  tyBVars : Array String := #[]
  bvars : Array Core.Expression.Expr := #[]
  labelCounter : Nat := 0
  globalVarCounter : Nat := 0
  /-- Maps procedure names to their modifies variables with types,
      collected in a pre-pass so call sites can add extra args/lhs. -/
  modifiesMap : Std.HashMap String (List (Core.Expression.Ident × Lambda.LMonoTy)) := {}
  /-- Names of in-out parameters for the current procedure being translated.
      `old x` is only applied to these variables; for others `old x = x`. -/
  currentInoutNames : List String := []
  /-- Types of `command_var` globals, collected in a pre-pass.
      Invariant: a name is present here iff introduced by `command_var`.
      Dual role: (1) the *values* are used by `getGlobalParamPrefix` to
      assemble procedure parameter lists; (2) the *key set* is used by
      `getFVarIsOp` as the `command_var` carve-out for op-vs-var
      classification. -/
  globalVarTypes : Std.HashMap String Lambda.LMonoTy := {}
  ctorTypes : Std.HashMap String (Lambda.LDatatype Unit) := {}
  usesArrayLit : Bool := false

abbrev TranslateM := StateT TranslateState (Except Message)

private def mkIdent (name : String) : Core.Expression.Ident :=
  ⟨name, ()⟩

def topLevelBlockProcedureName : String := "__Boole_top"

private def throwAt (m : SourceRange) (msg : String) : TranslateM α := do
  throw (Message.withRange ⟨⟨(← get).fileName⟩, m⟩ msg)

private def defaultLabel (m : SourceRange) (pfx : String) (l? : Option (BooleDDM.Label SourceRange)) : TranslateM String := do
  match l? with
  | some (.label _ ⟨_, l⟩) => return l
  | none =>
    let i := (← get).labelCounter
    modify fun s => { s with labelCounter := i + 1 }
    return s!"{pfx}_{i}_{m.start}"

/-- `defaultLabel` for the `[name] ` label in front of a parameter list. -/
private def defaultDeclLabel (m : SourceRange) (pfx : String)
    (l? : Option (BooleDDM.DeclLabel SourceRange)) : TranslateM String := do
  match l? with
  | some (.declLabel _ ⟨_, l⟩) => return l
  | none => defaultLabel m pfx none

private def withTypeBVars (xs : List String) (k : TranslateM α) : TranslateM α := do
  let old := (← get).tyBVars
  modify fun s => { s with tyBVars := old ++ xs.toArray }
  try
    let out ← k
    modify fun s => { s with tyBVars := old }
    return out
  catch e =>
    modify fun s => { s with tyBVars := old }
    throw e

private def withBVars (xs : List String) (k : TranslateM α) : TranslateM α := do
  let old := (← get).bvars
  let fresh := xs.toArray.map (fun n => (.fvar booleLoc (mkIdent n) none : Core.Expression.Expr))
  modify fun s => { s with bvars := old ++ fresh }
  try
    let out ← k
    modify fun s => { s with bvars := old }
    return out
  catch e =>
    modify fun s => { s with bvars := old }
    throw e

private def withBVarExprs (xs : Array Core.Expression.Expr) (k : TranslateM α) : TranslateM α := do
  let old := (← get).bvars
  modify fun s => { s with bvars := old ++ xs }
  try
    let out ← k
    modify fun s => { s with bvars := old }
    return out
  catch e =>
    modify fun s => { s with bvars := old }
    throw e

private def getTypeBVarName (m : SourceRange) (i : Nat) : TranslateM String := do
  let xs := (← get).tyBVars
  if i < xs.size then
    match xs[(xs.size - i - 1)]? with
    | some n => return n
    | none => throwAt m s!"Unknown bound type variable with index {i}"
  else
    throwAt m s!"Unknown bound type variable with index {i}"

private def getFVarName (m : SourceRange) (i : Nat) : TranslateM String := do
  match (← get).gctx.nameOf? i with
  | some n => return n
  | none => throwAt m s!"Unknown free variable with index {i}"

/-- A name is a `command_var` global iff it appears in `globalVarTypes`.
    Maintained by the pre-pass in `toCoreProgram`. -/
private def TranslateState.isGlobalVar (st : TranslateState) (name : String) : Bool :=
  st.globalVarTypes.contains name

/-- Classify `gctx.vars[i]` as op (`true`) or term (`false`).

    `gctx.vars` entries per command kind:
    - `datatype`:          1 (type) + #ctors + #testers + #selectors
    - `command_recfndefs`: #functions
    - `typedecl` / `typesynonym` / `constdecl` / `fndecl` / `fndef`: 1
    - `command_var`:       1 (carved out via `globalVarTypes`)
    - `procedure` / `block` / `axiom` / `distinct`: 0
-/
private def getFVarIsOp (m : SourceRange) (i : Nat) : TranslateM Bool := do
  let st ← get
  match st.gctx.vars[i]? with
  -- Classification is derived from `gctx.vars` (the single source of truth
  -- populated by the DDM elaborator). Only carve-out: names introduced by
  -- `command_var` are stored in `gctx` as `.expr` but lowered to procedure
  -- parameters, so they must be emitted as `.fvar`. The carve-out relies on
  -- the invariant that a name appears in `globalVarTypes` iff it was
  -- introduced by a `command_var`.
  | some (name, .expr _) => return !st.isGlobalVar name
  | some (_, .type _ _) => return false
  | none => throwAt m s!"Unknown free variable with index {i}"

/-- `getFVarIsOp` agrees with `gctx.vars` classification, with `command_var`
    names carved out as terms. -/
private theorem getFVarIsOp_spec (st : TranslateState) (m : SourceRange) (i : Nat) :
    match (getFVarIsOp m i).run st with
    | .ok (b, st') =>
        st' = st ∧
        match st.gctx.vars[i]? with
        | some (name, .expr _) => b = !st.globalVarTypes.contains name
        | some (_,    .type _ _) => b = false
        | none => False
    | .error _ => st.gctx.vars[i]?.isNone := by
  cases h : st.gctx.vars[i]? with
  | none =>
    simp [getFVarIsOp, throwAt, TranslateState.isGlobalVar, h]
    exact True.intro
  | some p =>
    obtain ⟨name, k⟩ := p
    cases k with
    | expr _ =>
      simp [getFVarIsOp, throwAt, TranslateState.isGlobalVar, h]
      exact ⟨rfl, rfl⟩
    | type _ _ =>
      simp [getFVarIsOp, throwAt, TranslateState.isGlobalVar, h]
      exact ⟨rfl, rfl⟩

private def getBVarExpr (m : SourceRange) (i : Nat) : TranslateM Core.Expression.Expr := do
  let xs := (← get).bvars
  if i < xs.size then
    let binders := (xs.extract (xs.size - i) xs.size).foldl
      (fun n e => match e with | .bvar _ _ => n + 1 | _ => n) 0
    match xs[(xs.size - i - 1)]? with
    | some (.bvar _ _) => return (.bvar booleLoc binders)
    | some e => return Lambda.LExpr.liftBVars binders e
    | none => throwAt m s!"Unknown bound variable with index {i}"
  else
    throwAt m s!"Unknown bound variable with index {i}"

private def typeArgsToList : BooleDDM.TypeArgs SourceRange → List String
  | .type_args _ ⟨_, xs⟩ =>
    xs.toList.map fun
      | .type_var _ ⟨_, n⟩ => n

private def bindingsToList : BooleDDM.Bindings SourceRange → List (BooleDDM.Binding SourceRange)
  | .mkBindings _ ⟨_, xs⟩ => xs.toList

private def declListToListRev : BooleDDM.DeclList SourceRange → List (BooleDDM.Bind SourceRange) → List (BooleDDM.Bind SourceRange)
  | .declAtom _ b, acc => b :: acc
  | .declPush _ bs b, acc => declListToListRev bs (b :: acc)

private def declListToList : BooleDDM.DeclList SourceRange → List (BooleDDM.Bind SourceRange)
  | ds => declListToListRev ds []

private def monoDeclListToListRev : BooleDDM.MonoDeclList SourceRange → List (BooleDDM.MonoBind SourceRange) → List (BooleDDM.MonoBind SourceRange)
  | .monoDeclAtom _ b, acc => b :: acc
  | .monoDeclPush _ bs b, acc => monoDeclListToListRev bs (b :: acc)

private def monoDeclListToList : BooleDDM.MonoDeclList SourceRange → List (BooleDDM.MonoBind SourceRange)
  | ds => monoDeclListToListRev ds []

private def constructorListToListRev : BooleDDM.ConstructorList SourceRange → List (BooleDDM.Constructor SourceRange) → List (BooleDDM.Constructor SourceRange)
  | .constructorListAtom _ c, acc => c :: acc
  | .constructorListPush _ cs c, acc => constructorListToListRev cs (c :: acc)

private def constructorListToList : BooleDDM.ConstructorList SourceRange → List (BooleDDM.Constructor SourceRange)
  | cs => constructorListToListRev cs []

private def toCoreMetaData (sr : SourceRange) : TranslateM (Imperative.MetaData Core.Expression) := do
  let file := (← get).fileName
  return Imperative.MetaData.ofSourceRange (.file file) sr

private def mkCoreApp (op : Core.Expression.Expr) (args : List Core.Expression.Expr) : Core.Expression.Expr :=
  Lambda.LExpr.mkApp booleLoc op args

private def typeRange : Boole.Type → SourceRange
  | .bvar m _ => m
  | .tvar m _ => m
  | .fvar m _ _ => m
  | .arrow m _ _ => m
  | .bool m => m
  | .int m => m
  | .real m => m
  | .string m => m
  | .smtString m | .cpString m | .u16String m | .u8String m | .u32String m => m
  | .regex m => m
  | .bv m _ => m
  | .W1 m | .W8 m | .W16 m | .W32 m | .W64 m | .W128 m => m
  | .Map m _ _ => m
  | .Sequence m _ => m
  | .Set m _ => m
  | .nat m => m
  | .pair m _ _ => m
  | .option m _ => m

private def toCoreMonoType (t : Boole.Type) : TranslateM Lambda.LMonoTy := do
  match t with
  | .bvar m n => return .ftvar (← getTypeBVarName m n)
  | .tvar _ n => return .ftvar n
  | .fvar m i args =>
    -- DDM stores a type application's arguments in reverse order — `Tuple A B`
    -- arrives as `#[B, A]` — so restore the declared parameter order here, as
    -- Core's `translateLMonoTy` (DDMTransform/Translate.lean) does.
    return .tcons (← getFVarName m i) (← args.mapM toCoreMonoType).toList.reverse
  | .arrow _ a b => return .arrow (← toCoreMonoType a) (← toCoreMonoType b)
  | .bool _ => return .bool
  | .int _ => return .int
  | .real _ => return .real
  | .string _ | .smtString _ => return .string
  -- The other carriers' string types, named as Core names them.
  | .cpString _ => return .tcons "cpString" []
  | .u16String _ => return .tcons "u16String" []
  | .u8String _ => return .tcons "u8String" []
  | .u32String _ => return .tcons "u32String" []
  | .bv _ (.W1 _)   => return .bitvec 1
  | .bv _ (.W8 _)   => return .bitvec 8
  | .bv _ (.W16 _)  => return .bitvec 16
  | .bv _ (.W32 _)  => return .bitvec 32
  | .bv _ (.W64 _)  => return .bitvec 64
  | .bv _ (.W128 _) => return .bitvec 128
  | .Map _ v k => return .tcons "Map" [← toCoreMonoType k, ← toCoreMonoType v]
  | .Sequence _ elem => return .tcons "Sequence" [← toCoreMonoType elem]
  -- Grammar-level binary nat types (injected into SMT by verify when no user decl exists)
  | .nat _ => return .tcons "nat" []
  | .pair _ a b => return .tcons "pair" [← toCoreMonoType b, ← toCoreMonoType a]
  | .option _ t => return .tcons "option" [← toCoreMonoType t]
  | _ => throwAt (typeRange t) s!"Unsupported Boole type: {repr t}"

private def toCoreType (t : Boole.Type) : TranslateM Core.Expression.Ty := do
  return .forAll [] (← toCoreMonoType t)

private def toCoreBinding (b : BooleDDM.Binding SourceRange) : TranslateM (Core.Expression.Ident × Lambda.LMonoTy) := do
  match b with
  | .mkBinding _ ⟨_, n⟩ tp | .outBinding _ ⟨_, n⟩ tp
  | .inoutBinding _ ⟨_, n⟩ tp | .casesBinding _ ⟨_, n⟩ tp =>
    match tp with
    | .expr ty => return (mkIdent n, ← toCoreMonoType ty)
    | .type m => throwAt m "Unexpected Type parameter in term binding"

private def bindingName : BooleDDM.Binding SourceRange → String
  | .mkBinding _ ⟨_, n⟩ _ | .outBinding _ ⟨_, n⟩ _
  | .inoutBinding _ ⟨_, n⟩ _ | .casesBinding _ ⟨_, n⟩ _ => n

/-- The first `inout` parameter, if any. -/
private def inoutBinding? (bs : BooleDDM.Bindings SourceRange) : Option String :=
  (bindingsToList bs).findSome? fun b =>
    match b with
    | .inoutBinding _ ⟨_, n⟩ _ => some n
    | _ => none

private def toCoreBind (b : BooleDDM.Bind SourceRange) : TranslateM (Core.Expression.Ident × Core.Expression.Ty) := do
  match b with
  | .bind_mk _ ⟨_, n⟩ _ ty => return (mkIdent n, ← toCoreType ty)

private def toCoreMonoBind (b : BooleDDM.MonoBind SourceRange) : TranslateM (Core.Expression.Ident × Lambda.LMonoTy) := do
  match b with
  | .mono_bind_mk _ ⟨_, n⟩ ty => return (mkIdent n, ← toCoreMonoType ty)

private def bvWidth? : Boole.Type → Option Nat
  | .bv _ (.W1 _)   => some 1
  | .bv _ (.W8 _)   => some 8
  | .bv _ (.W16 _)  => some 16
  | .bv _ (.W32 _)  => some 32
  | .bv _ (.W64 _)  => some 64
  | .bv _ (.W128 _) => some 128
  | _               => none

private def bvWidth (m : SourceRange) (ty : Boole.Type) : TranslateM Nat :=
  match bvWidth? ty with
  | some n => return n
  | none   => throwAt m s!"Expected bitvector type, got: {repr ty}"

private def toCoreBvUn (m : SourceRange) (ty : Boole.Type) (op : String) (a : Core.Expression.Expr) : TranslateM Core.Expression.Expr := do
  let n ← bvWidth m ty
  return .app booleLoc (.op booleLoc ⟨s!"Bv{n}.{op}", ()⟩ none) a

private def toCoreBvBin (m : SourceRange) (ty : Boole.Type) (op : String) (a b : Core.Expression.Expr) : TranslateM Core.Expression.Expr := do
  let n ← bvWidth m ty
  return mkCoreApp (.op booleLoc ⟨s!"Bv{n}.{op}", ()⟩ none) [a, b]

private def toCoreTypedUn (m : SourceRange) (ty : Boole.Type) (op : String) (a : Core.Expression.Expr) : TranslateM Core.Expression.Expr := do
  match ty with
  | .int _ =>
    let iop : Core.Expression.Expr := .op booleLoc ⟨s!"Int.{op}", ()⟩ none
    return .app booleLoc iop a
  | .nat _ => throwAt m s!"'nat' does not support unary negation"
  | .real _ =>
    match op with
    | "Neg" => return .app booleLoc Core.realNegOp a
    | _ => throwAt m s!"Unsupported real operation: {op}"
  | _ => toCoreBvUn m ty op a

-- Bitvector comparison operators use unsigned variants by default (Le→ULe, etc.).
-- Signed variants use the explicit bvslt/bvsle nodes.
private def toBvCmpOp (op : String) : String :=
  match op with
  | "Le" => "ULe" | "Lt" => "ULt" | "Ge" => "UGe" | "Gt" => "UGt"
  | "Div" => "UDiv" | "Mod" => "UMod" | other => other

private def toCoreTypedBin (m : SourceRange) (ty : Boole.Type) (op : String) (a b : Core.Expression.Expr) : TranslateM Core.Expression.Expr := do
  match ty with
  | .int _ =>
    let iop : Core.Expression.Expr := .op booleLoc ⟨s!"Int.{op}", ()⟩ none
    return mkCoreApp iop [a, b]
  | .nat _ =>
    return mkCoreApp (.op booleLoc ⟨s!"nat.{op.toLower}", ()⟩ none) [a, b]
  | .real _ =>
    let realOp ← match op with
      | "Add" => pure Core.realAddOp
      | "Sub" => pure Core.realSubOp
      | "Mul" => pure Core.realMulOp
      | "Div" => pure Core.realDivOp
      | "Le"  => pure Core.realLeOp
      | "Lt"  => pure Core.realLtOp
      | "Ge"  => pure Core.realGeOp
      | "Gt"  => pure Core.realGtOp
      | _ => throwAt m s!"Unsupported real operation: {op}"
    return mkCoreApp realOp [a, b]
  | _ => toCoreBvBin m ty (toBvCmpOp op) a b

private def toCoreExtensionalEq
    (m : SourceRange)
    (ty : Boole.Type)
    (a b : Core.Expression.Expr) : TranslateM Core.Expression.Expr := do
  match ty with
  | .Map _ _ keyTy =>
      let keyTy' ← toCoreMonoType keyTy
      let idx : Core.Expression.Expr := .bvar booleLoc 0
      let a := Lambda.LExpr.liftBVars 1 a
      let b := Lambda.LExpr.liftBVars 1 b
      let lhs := mkCoreApp Core.mapSelectOp [a, idx]
      let rhs := mkCoreApp Core.mapSelectOp [b, idx]
      let trigger := lhs
      return .quant booleLoc .all "" (some keyTy') trigger (.eq booleLoc lhs rhs)
  | _ =>
      throwAt m s!"Extensional equality is currently only supported for Map types, got: {repr ty}"

private def oldifyExpr (inoutNames : List String) : Core.Expression.Expr → Core.Expression.Expr
  | .fvar m ident ty =>
      if Core.CoreIdent.isOldIdent ident then .fvar m ident ty
      else if inoutNames.contains ident.name then .fvar m (Core.CoreIdent.mkOld ident.name) ty
      else .fvar m ident ty
  | .app m f a => .app m (oldifyExpr inoutNames f) (oldifyExpr inoutNames a)
  | .eq m a b => .eq m (oldifyExpr inoutNames a) (oldifyExpr inoutNames b)
  | .ite m c t f => .ite m (oldifyExpr inoutNames c) (oldifyExpr inoutNames t) (oldifyExpr inoutNames f)
  | .quant m k n ty trig body => .quant m k n ty (oldifyExpr inoutNames trig) (oldifyExpr inoutNames body)
  | .abs m n ty body => .abs m n ty (oldifyExpr inoutNames body)
  | e => e


private inductive Pattern where
  | wild (ty : Lambda.LMonoTy)
  | none (ty : Lambda.LMonoTy)
  | var (ty : Lambda.LMonoTy)
  | pair (a : Pattern) (b : Pattern)
  | some (v : Pattern)
  | ctor (tester: String) (accs : List String) (args: List Pattern)
  deriving Inhabited

/-- Instantiate type parameters in a type -/
private def substTy (m : List (String × Lambda.LMonoTy)) : Lambda.LMonoTy → Lambda.LMonoTy
  | .ftvar n    => (m.lookup n).getD (.ftvar n)
  | .tcons c as => .tcons c (as.map (substTy m))
  | t           => t

/--
  Elaborate surface pattern into a `Pattern`
  recursively checks the pattern against the exprected Core Type `exTy`
  throws error on mismatch

    .pattern_ctor looks up the constructor name `c` in `ctorTypes`
-/
private partial def patOfAst(exTy : LMonoTy) : BooleDDM.Pattern SourceRange → TranslateM Pattern
  | .pattern_wild _ => return .wild exTy
  | .pattern_none m =>
    match exTy with
      | .tcons "option" [ty] => return .none ty
      | _ => throwAt m s!"Pattern variable type mismatch: expected {repr exTy}"
  | .pattern_var m _ decTy => do
    let actualCore ← toCoreMonoType decTy
    if exTy != actualCore then
      throwAt m s!"Pattern variable type mismatch: expected {repr exTy}, got {repr decTy}"
    else
      return .var (← toCoreMonoType decTy)
  | .pattern_pair m a b =>
    match exTy with
      | .tcons "pair" [leftTy, rightTy] =>
        return .pair (← patOfAst leftTy a) (← patOfAst rightTy b)
      | _ =>
        throwAt m s!"Pair pattern expects a matching Pair type, got {repr exTy}"
  | .pattern_some m v   =>
    match exTy with
      | .tcons "option" [ty] => return .some (← patOfAst ty v)
      | _ => throwAt m s!"Option pattern expects a matching Option type, got {repr exTy}"
  | .pattern_ctor m ⟨_, c⟩ ⟨_, args⟩ => do
    -- get type of pattern from existing constructor types
    let some dt := (← get).ctorTypes[c]?
      | throwAt m s!"Unknown constructor '{c}' in pattern"
    let some ctor := dt.constrs.find? (·.name.name == c)
      | throwAt m s!"Constructor '{c}' not found in constructor list of datatype '{dt.name}'"
    -- get type of expr
    let .tcons tyName tyArgs := exTy
      | throwAt m s!"Pattern for constructor '{c}' requires a datatype value, got {repr exTy}"
    unless tyName == dt.name do throwAt m s!"Constructor '{c}' belongs to '{dt.name}' but the expected type is '{tyName}'"
    unless dt.typeArgs.length == tyArgs.length && ctor.args.length == args.size do throwAt m s!"Constructor '{c}' expects '{ctor.args.length}' arguments"

    let sub := dt.typeArgs.zip tyArgs
    let patternType := args.toList.zip (ctor.args.map (·.2))
    let pats ← patternType.mapM fun (p, fty) => patOfAst (substTy sub fty) p
    let accs := ctor.args.map fun (id, _) => s!"{dt.name}..{id.name}"
    return .ctor ctor.testerName accs pats

/--
  `p.lower s` matches the pattern `p` against the target expression `e` and
  returns a list of testers and variable bindings per Pattern
  `tests` : constructor testers recursively applied to e
  `binds` : selector paths of named variables in `p`
-/
private partial def Pattern.lower (e: Core.Expression.Expr) :
  Pattern → List Core.Expression.Expr × List Core.Expression.Expr
  | .wild _ => ([], [])
  | .var _  => ([], [e])
  | .none _ => ([mkCoreApp (.op booleLoc (mkIdent "option..isNone") Option.none) [e]], [])
  | .some v =>
    let (tests, binds) := v.lower (mkCoreApp (.op booleLoc (mkIdent "option..val") Option.none) [e])
    (mkCoreApp (.op booleLoc (mkIdent "option..isSome") Option.none) [e] :: tests, binds)
  | .pair a b =>
    let (tests1, binds1) := a.lower (mkCoreApp (.op booleLoc (mkIdent "pair..fst") Option.none) [e])
    let (tests2, binds2) := b.lower (mkCoreApp (.op booleLoc (mkIdent "pair..snd") Option.none) [e])
    (tests1 ++ tests2, binds1 ++ binds2)
  | .ctor tester accs args =>
    let rs  := (accs.zip args).map fun (acc, p) =>
      p.lower (mkCoreApp (.op booleLoc (mkIdent acc) Option.none) [e])
    (mkCoreApp (.op booleLoc (mkIdent tester) Option.none) [e] :: rs.flatMap (·.1), rs.flatMap (·.2))


private def conj : List Core.Expression.Expr → Core.Expression.Expr
  | [] => .true booleLoc
  | [e] => e
  | e :: es => mkCoreApp Core.boolAndOp [e, conj es]

private def lowerArms (e: Core.Expression.Expr) : List (Pattern × TranslateM Core.Expression.Expr) → TranslateM Core.Expression.Expr
  | [] => throw (Message.fromString "match: no arms")
  | [(p, b)] =>
    let (_, binds) := p.lower e
    withBVarExprs binds.toArray b
  | (p, b) :: rest =>
    let (tests, binds) := p.lower e
    return .ite booleLoc (conj tests) (← withBVarExprs binds.toArray b) (← lowerArms e rest)

private def getTypeName : Lambda.LMonoTy → String
  | .tcons name _ => name
  | .ftvar name => name
  | .bitvec _ => "bitvector"

/--
  checks whether pattern matches any possible value
-/
private def Pattern.isIrrefutable : Pattern → Bool
| .wild _ => true
| .var _ => true
| .pair a b => isIrrefutable a && isIrrefutable b
| _ => false

/--
  pattern matching is exhaustive if
  - any pattern in `pats` is irrefutable e.g. wildcard `_`,
  - the scrutinees type `ty` is an `option` and `pats` contains `none` and
    `some(p)` with `p` irrefutable, or
  - `ty` is a user datatype and every constructor has at least one pattern
    naming it whose arguments are all irrefutable

  throws an error otherwise

  missing: recursive exhaustiveness check for nested constructors
   (check is currently sound but incomplete)
-/
private def checkExhaustiveness
  (m : SourceRange)
  (ty : LMonoTy)
  (pats : List Pattern)
: TranslateM Unit := do
  if (pats.any (·.isIrrefutable)) then return

  let hasSomeAndNone := pats.any (fun | .some v => v.isIrrefutable | _ => false)
                     && pats.any (fun | .none _ => true | _ => false)

  let state ← get
  let expCtors : Option (LDatatype Unit) :=
   match ty with
    | .tcons typeName _ =>
        (state.ctorTypes.toList.find? fun (_, dt) => dt.name == typeName).map (·.2)
    | _ => none

  let hasAllCtors :=
    match expCtors with
    | some dt => dt.constrs.all fun ctor =>
        pats.any fun
          | .ctor tester _ args =>
              tester == ctor.testerName && args.all (·.isIrrefutable)
          | _ => false
    | none => false

  unless hasSomeAndNone || hasAllCtors do
    throwAt m s!"Pattern match on {getTypeName ty} was not exhaustive, add _ => ..."

def checkStructType (m : SourceRange) (sty : BooleDDM.BooleType SourceRange) : TranslateM (LConstr Unit × LDatatype Unit) := do
  let .tcons n _ ← toCoreMonoType sty | throwAt m s!"struct accessor expects a struct type"
  let some (_, dt) := (← get).ctorTypes.toList.find? fun (_, dt) => dt.name == n | throwAt m s!"'{n}' is not a datatype"
  if dt.constrs.length != 1 then
          throwAt m s!"{n} is not a struct literal, it has {dt.constrs.length} constructors"
  let some c := dt.constrs[0]? | throwAt m s!"struct literal expects a struct type"
  return (c, dt)

-- Termination: the size of the argument, then a rank. The rank only matters for the two
-- calls on an argument of the same size: `toCoreExpr e` asks `toCoreQuantExpr? e`
-- (rank 3 to 1), and `toCoreQuant` lowers its `body` with `toCoreExpr` (rank 4 to 3).
mutual

private def structLitToCore : BooleDDM.FieldInit SourceRange → TranslateM (List (String × Core.Expression.Expr))
  | .field_init _ ⟨_, f⟩ e => do return [(f, ← toCoreExpr e)]
  | .field_init_list _ ⟨_, f⟩ e r => do return (f, ← toCoreExpr e) :: (← structLitToCore r)
  termination_by fi => (SizeOf.sizeOf fi, 0)

private def addFieldUpdate
  (m : SourceRange)
  (sty : Boole.Type)
  (field : String)
  (value : Core.Expression.Expr)
  (chain : (Core.Expression.Expr ×
            Std.HashMap String (Lambda.LMonoTy × Core.Expression.Expr) ×
            List (Lambda.LMonoTy × Core.Expression.Expr))) :
 TranslateM (Core.Expression.Expr ×
              Std.HashMap String (Lambda.LMonoTy × Core.Expression.Expr) ×
              List (Lambda.LMonoTy × Core.Expression.Expr)) := do
  let (⟨_, c_args, _⟩, dt) ← checkStructType m sty
  let some (_, fieldType) := c_args.find? (·.1.name == field)
    | throwAt m s!"{dt.name} has no field {field}"
  let coreTy ← toCoreMonoType sty
  let .tcons _ tyArgs := coreTy
    | throwAt m "struct update expects a struct type"
  let sub := dt.typeArgs.zip tyArgs
  let (base, values, overwritten) := chain
  let overwritten := match values[field]? with
    | some oldValue => oldValue :: overwritten
    | none => overwritten
  return (base, values.insert field (substTy sub fieldType, value), overwritten)

private def lowerFieldUpdateChain (e : Boole.Expr) :
    TranslateM (Core.Expression.Expr ×
      Std.HashMap String (Lambda.LMonoTy × Core.Expression.Expr) ×
      List (Lambda.LMonoTy × Core.Expression.Expr)) := do
  match e with
  | .field_update m sty base _ value ⟨_, field⟩ => do
      let initChain ← lowerFieldUpdateChain base
      let coreVal ← toCoreExpr value
      addFieldUpdate m sty field coreVal initChain
  | base => return (← toCoreExpr base, {}, [])
  termination_by (SizeOf.sizeOf e, 4)


private def toCoreQuant
    (isForall : Bool)
    (ds : BooleDDM.DeclList SourceRange)
    (body : Boole.Expr) : TranslateM Core.Expression.Expr := do
  let decls := declListToList ds
  let tys ← decls.mapM fun (.bind_mk _ _ _ ty) => toCoreMonoType ty
  let qBVars : Array Core.Expression.Expr := (decls.toArray.mapIdx fun i _ => .bvar booleLoc i)
  let body' ← withBVarExprs qBVars (toCoreExpr body)
  let q := if isForall then Lambda.QuantifierKind.all else Lambda.QuantifierKind.exist
  return tys.foldr (fun ty acc => .quant booleLoc q "" (some ty) (.bvar booleLoc 0) acc) body'
  termination_by (SizeOf.sizeOf body, 4)

/--
Normalize Boole quantifier surface-syntax variants to a single lowering path.

The DDM grammar accepts both ASCII (`forall`, `exists`) and Unicode (`∀`, `∃`)
spellings, with and without trigger lists. The generated Boole AST keeps those
spellings as distinct constructors, so the frontend merges them here before
lowering into Core. Legacy dotted Unicode separators are normalized earlier in
`Strata.DDM.Elab`, so this helper only needs to collapse the remaining AST
constructor variants.
-/
private def toCoreQuantExpr? (e : Boole.Expr) : Option (TranslateM Core.Expression.Expr) :=
  match e with
  | .forall _ ds body
  | .forall_unicode _ ds body
  | .forallT _ ds _ body
  | .forall_unicodeT _ ds _ body =>
      some (toCoreQuant true ds body)
  | .exists _ ds body
  | .exists_unicode _ ds body
  | .existsT _ ds _ body
  | .exists_unicodeT _ ds _ body =>
      some (toCoreQuant false ds body)
  | _ => none
  termination_by (SizeOf.sizeOf e, 1)

/-- Lower a `Sequence.of_<ty>[v0, ..., vn]` literal to a left-fold of
    `seq_build` over a typed `seq_empty`. The element type is required on
    the seed so that empty literals retain their type and the
    bounds-precondition pass does not emit polymorphic obligations. -/
def seqLitToCore (elemTy : Lambda.LMonoTy) (vs : Array Boole.Expr)
    : TranslateM Core.Expression.Expr := do
  let vals ← vs.attach.toList.mapM fun ⟨v, _⟩ => toCoreExpr v
  return vals.foldl (fun acc v => mkCoreApp Core.seqBuildOp [acc, v])
                    (Core.seqEmptyOp (some elemTy))
  termination_by (SizeOf.sizeOf vs, 0)

private def toCoreExpr (e : Boole.Expr) : TranslateM Core.Expression.Expr := do
  if let some q := toCoreQuantExpr? e then
    return ← q
  match e with
  | .fvar m i =>
    let id := mkIdent (← getFVarName m i)
    if (← getFVarIsOp m i) then
      return .op booleLoc id none
    else
      return .fvar booleLoc id none
  | .bvar m i => getBVarExpr m i
  | .let_in_expr _ _bind value body =>
    -- Assumption: `value` contains no free variables that share names with
    -- binders in `body`.  Capture is not guarded against; all current seeds
    -- are pure arithmetic with no name collisions.
    let value' ← toCoreExpr value
    withBVarExprs #[value'] (toCoreExpr body)
  | .app _ f a => return .app booleLoc (← toCoreExpr f) (← toCoreExpr a)
  | .not _ a => return .app booleLoc Core.boolNotOp (← toCoreExpr a)
  | .bv1Lit _ ⟨_, n⟩ => return .bitvecConst booleLoc 1 n
  | .bv8Lit _ ⟨_, n⟩ => return .bitvecConst booleLoc 8 n
  | .bv16Lit _ ⟨_, n⟩ => return .bitvecConst booleLoc 16 n
  | .bv32Lit _ ⟨_, n⟩ => return .bitvecConst booleLoc 32 n
  | .bv64Lit _ ⟨_, n⟩ => return .bitvecConst booleLoc 64 n
  | .bv128Lit _ ⟨_, n⟩ => return .bitvecConst booleLoc 128 n
  | .realLit _ ⟨_, d⟩ =>
    return .rationalConst booleLoc (StrataDDM.Decimal.toRat d)
  | .fracLit m ⟨_, num⟩ ⟨_, den⟩ =>
    if den == 0 then
      throwAt m "fracLit: denominator must be non-zero"
    return .rationalConst booleLoc (Core.FracLit.fracDecode num den)
  | .natToInt _ ⟨_, n⟩ => return .intConst booleLoc (Int.ofNat n)
  | .if _ _ c t f => return .ite booleLoc (← toCoreExpr c) (← toCoreExpr t) (← toCoreExpr f)
  | .map_get _ _ _ a i => return mkCoreApp Core.mapSelectOp [← toCoreExpr a, ← toCoreExpr i]
  | .map_set _ _ _ a i v => return mkCoreApp Core.mapUpdateOp [← toCoreExpr a, ← toCoreExpr i, ← toCoreExpr v]
  | .btrue _ => return .true booleLoc
  | .bfalse _ => return .false booleLoc
  | .and _ a b => return mkCoreApp Core.boolAndOp [← toCoreExpr a, ← toCoreExpr b]
  | .or _ a b => return mkCoreApp Core.boolOrOp [← toCoreExpr a, ← toCoreExpr b]
  | .equiv _ a b => return mkCoreApp Core.boolEquivOp [← toCoreExpr a, ← toCoreExpr b]
  | .implies _ a b => return mkCoreApp Core.boolImpliesOp [← toCoreExpr a, ← toCoreExpr b]
  | .ext_equal m ty a b => return ← toCoreExtensionalEq m ty (← toCoreExpr a) (← toCoreExpr b)
  | .equal _ _ a b => return .eq booleLoc (← toCoreExpr a) (← toCoreExpr b)
  | .not_equal _ _ a b => return .app booleLoc Core.boolNotOp (.eq booleLoc (← toCoreExpr a) (← toCoreExpr b))
  | .le m ty a b => toCoreTypedBin m ty "Le" (← toCoreExpr a) (← toCoreExpr b)
  | .lt m ty a b => toCoreTypedBin m ty "Lt" (← toCoreExpr a) (← toCoreExpr b)
  | .ge m ty a b => toCoreTypedBin m ty "Ge" (← toCoreExpr a) (← toCoreExpr b)
  | .gt m ty a b => toCoreTypedBin m ty "Gt" (← toCoreExpr a) (← toCoreExpr b)
  | .neg_expr m ty a => toCoreTypedUn m ty "Neg" (← toCoreExpr a)
  | .add_expr m ty a b => toCoreTypedBin m ty "Add" (← toCoreExpr a) (← toCoreExpr b)
  | .sub_expr m ty a b => toCoreTypedBin m ty "Sub" (← toCoreExpr a) (← toCoreExpr b)
  | .mul_expr m ty a b => toCoreTypedBin m ty "Mul" (← toCoreExpr a) (← toCoreExpr b)
  | .div_expr m ty a b => toCoreTypedBin m ty "Div" (← toCoreExpr a) (← toCoreExpr b)
  | .mod_expr m ty a b => toCoreTypedBin m ty "Mod" (← toCoreExpr a) (← toCoreExpr b)
  | .bvnot  m ty a   => toCoreBvUn  m ty "Not"  (← toCoreExpr a)
  | .bvand  m ty a b => toCoreBvBin m ty "And"  (← toCoreExpr a) (← toCoreExpr b)
  | .bvor   m ty a b => toCoreBvBin m ty "Or"   (← toCoreExpr a) (← toCoreExpr b)
  | .bvxor  m ty a b => toCoreBvBin m ty "Xor"  (← toCoreExpr a) (← toCoreExpr b)
  | .bvshl  m ty a b => toCoreBvBin m ty "Shl"  (← toCoreExpr a) (← toCoreExpr b)
  | .bvushr m ty a b => toCoreBvBin m ty "UShr" (← toCoreExpr a) (← toCoreExpr b)
  | .bvsshr m ty a b => toCoreBvBin m ty "SShr" (← toCoreExpr a) (← toCoreExpr b)
  | .bvslt  m ty a b => toCoreBvBin m ty "SLt"  (← toCoreExpr a) (← toCoreExpr b)
  | .bvsle  m ty a b => toCoreBvBin m ty "SLe"  (← toCoreExpr a) (← toCoreExpr b)
  | .bvsgt  m ty a b => toCoreBvBin m ty "SGt"  (← toCoreExpr a) (← toCoreExpr b)
  | .bvsge  m ty a b => toCoreBvBin m ty "SGe"  (← toCoreExpr a) (← toCoreExpr b)
  | .bvsdiv m ty a b => toCoreBvBin m ty "SDiv" (← toCoreExpr a) (← toCoreExpr b)
  | .bvsmod m ty a b => toCoreBvBin m ty "SMod" (← toCoreExpr a) (← toCoreExpr b)
  | .old _ _ a =>
      return oldifyExpr (← get).currentInoutNames (← toCoreExpr a)
  -- Sequence operations (Core Grammar, inherited by Boole). Core groups each checked
  -- operation with its total twin under one production whose first argument names the
  -- operator; the twin has no bounds precondition and is unconstrained out of range.
  | .seq_length _ _ s       => return mkCoreApp Core.seqLengthOp  [← toCoreExpr s]
  | .seqSelectOp _ _ f s i  =>
      let op := match f with
        | .seq_select _ => Core.seqSelectOp
        | .seq_select_unsafe _ => Core.seqSelectUnsafeOp
      return mkCoreApp op [← toCoreExpr s, ← toCoreExpr i]
  | .seqSliceOp _ _ f s n   =>
      let op := match f with
        | .seq_take _ => Core.seqTakeOp
        | .seq_take_unsafe _ => Core.seqTakeUnsafeOp
        | .seq_drop _ => Core.seqDropOp
        | .seq_drop_unsafe _ => Core.seqDropUnsafeOp
      return mkCoreApp op [← toCoreExpr s, ← toCoreExpr n]
  | .seq_append  _ _ s1 s2  => return mkCoreApp Core.seqAppendOp  [← toCoreExpr s1, ← toCoreExpr s2]
  | .seq_build   _ _ s v    => return mkCoreApp Core.seqBuildOp   [← toCoreExpr s, ← toCoreExpr v]
  | .seqUpdateOp _ _ f s i v =>
      let op := match f with
        | .seq_update _ => Core.seqUpdateOp
        | .seq_update_unsafe _ => Core.seqUpdateUnsafeOp
      return mkCoreApp op [← toCoreExpr s, ← toCoreExpr i, ← toCoreExpr v]
  | .seq_contains _ _ s v   => return mkCoreApp Core.seqContainsOp [← toCoreExpr s, ← toCoreExpr v]
  -- Sequence operations (Boole Verus-style additions — not in Core Grammar)
  -- Sequence.skip(s, n)      = drop first n elements
  -- Sequence.dropFirst(s)    = drop first element
  -- Sequence.subrange(s,lo,hi) = take(drop(s,lo), hi-lo)
  | .seq_skip      _ _ s n     => return mkCoreApp Core.seqDropOp   [← toCoreExpr s, ← toCoreExpr n]
  | .seq_drop_first _ _ s      => return mkCoreApp Core.seqDropOp   [← toCoreExpr s, .intConst booleLoc 1]
  | .seq_subrange  _ _ s lo hi => do
      let s'  ← toCoreExpr s
      let lo' ← toCoreExpr lo
      let hi' ← toCoreExpr hi
      let intSub : Core.Expression.Expr := .op booleLoc ⟨"Int.Sub", ()⟩ none
      return mkCoreApp Core.seqTakeOp
        [mkCoreApp Core.seqDropOp [s', lo'], mkCoreApp intSub [hi', lo']]
  | .seq_empty_bv8 _  => return Core.seqEmptyOp (some (.bitvec 8))
  | .seq_empty_bv16 _ => return Core.seqEmptyOp (some (.bitvec 16))
  | .seq_empty_bv32 _ => return Core.seqEmptyOp (some (.bitvec 32))
  | .seq_empty_bv64 _ => return Core.seqEmptyOp (some (.bitvec 64))
  | .seq_empty_int _  => return Core.seqEmptyOp (some .int)
  -- Polymorphic form `Sequence.empty<T>()`: the element type is explicit in the syntax.
  | .seq_empty _ ty   => return Core.seqEmptyOp (some (← toCoreMonoType ty))
  -- Sequence literals: Sequence.of_<ty>[v0, v1, ..., vn]
  -- Lowers to a left-fold of seq_build over a typed seq_empty seed. The
  -- element type must be threaded onto the seed: for vs = [] it is the only
  -- place the type lives, and the bounds-precondition pass otherwise emits
  -- polymorphic obligations like `0 < Sequence.length (Sequence.empty)`.
  | .seq_of_bv8  _ ⟨_, vs⟩ => seqLitToCore (.bitvec 8)  vs
  | .seq_of_bv16 _ ⟨_, vs⟩ => seqLitToCore (.bitvec 16) vs
  | .seq_of_bv32 _ ⟨_, vs⟩ => seqLitToCore (.bitvec 32) vs
  | .seq_of_bv64 _ ⟨_, vs⟩ => seqLitToCore (.bitvec 64) vs
  | .seq_of_int  _ ⟨_, vs⟩ => seqLitToCore .int         vs
  -- Lambda abstraction: `fun x : T => body`  →  Core .abs
  | .lambda _ _ decls body => do
      let declsList := declListToList decls
      let tys ← declsList.mapM fun (.bind_mk _ _ _ ty) => toCoreMonoType ty
      let bvars : Array Core.Expression.Expr := declsList.toArray.mapIdx fun i _ => .bvar booleLoc i
      let body' ← withBVarExprs bvars (toCoreExpr body)
      return tys.foldr (fun ty acc => .abs booleLoc "" (some ty) acc) body'
  -- Function application: `(f)(x)`  →  Core .app
  | .apply_expr _ _ _ f x => return .app booleLoc (← toCoreExpr f) (← toCoreExpr x)
  -- Core built-in function syntax: as_uint(e), as_sint(e), as_bv{n}(e)
  | .as_uint m ty e =>
    if let some n := bvWidth? ty then
      return mkCoreApp (.op booleLoc (mkIdent s!"Bv{n}.ToUInt") none) [← toCoreExpr e]
    else match ty with
    | .int _ => toCoreExpr e
    | _ => throwAt m s!"'as_uint' requires a bitvector source type, got: {repr ty}"
  | .as_sint m ty e =>
    if let some n := bvWidth? ty then
      return mkCoreApp (.op booleLoc (mkIdent s!"Bv{n}.ToInt") none) [← toCoreExpr e]
    else match ty with
    | .int _ => toCoreExpr e
    | _ => throwAt m s!"'as_sint' requires a bitvector source type, got: {repr ty}"
  | .as_bv1   _ e => return mkCoreApp (.op booleLoc (mkIdent "Int.ToBv1")   none) [← toCoreExpr e]
  | .as_bv8   _ e => return mkCoreApp (.op booleLoc (mkIdent "Int.ToBv8")   none) [← toCoreExpr e]
  | .as_bv16  _ e => return mkCoreApp (.op booleLoc (mkIdent "Int.ToBv16")  none) [← toCoreExpr e]
  | .as_bv32  _ e => return mkCoreApp (.op booleLoc (mkIdent "Int.ToBv32")  none) [← toCoreExpr e]
  | .as_bv64  _ e => return mkCoreApp (.op booleLoc (mkIdent "Int.ToBv64")  none) [← toCoreExpr e]
  | .as_bv128 _ e => return mkCoreApp (.op booleLoc (mkIdent "Int.ToBv128") none) [← toCoreExpr e]
  | .nat_toInt   _ n => return mkCoreApp (.op booleLoc (mkIdent "nat.toInt")   none) [← toCoreExpr n]
  | .nat_fromInt _ x => return mkCoreApp (.op booleLoc (mkIdent "nat.fromInt") none) [← toCoreExpr x]
  | .nat_add _ a b => return mkCoreApp (.op booleLoc (mkIdent "nat.add") none) [← toCoreExpr a, ← toCoreExpr b]
  | .nat_sub _ a b => return mkCoreApp (.op booleLoc (mkIdent "nat.sub") none) [← toCoreExpr a, ← toCoreExpr b]
  | .nat_mul _ a b => return mkCoreApp (.op booleLoc (mkIdent "nat.mul") none) [← toCoreExpr a, ← toCoreExpr b]
  | .nat_div _ a b => return mkCoreApp (.op booleLoc (mkIdent "nat.div") none) [← toCoreExpr a, ← toCoreExpr b]
  | .nat_mod _ a b => return mkCoreApp (.op booleLoc (mkIdent "nat.mod") none) [← toCoreExpr a, ← toCoreExpr b]
  | .nat_lt  _ a b => return mkCoreApp (.op booleLoc (mkIdent "nat.lt")  none) [← toCoreExpr a, ← toCoreExpr b]
  | .nat_le  _ a b => return mkCoreApp (.op booleLoc (mkIdent "nat.le")  none) [← toCoreExpr a, ← toCoreExpr b]
  | .nat_gt  _ a b => return mkCoreApp (.op booleLoc (mkIdent "nat.gt")  none) [← toCoreExpr a, ← toCoreExpr b]
  | .nat_ge  _ a b => return mkCoreApp (.op booleLoc (mkIdent "nat.ge")  none) [← toCoreExpr a, ← toCoreExpr b]
  | .pair_mk _ _ _ a b   => return mkCoreApp (.op booleLoc (mkIdent "Mkpair") none) [← toCoreExpr a, ← toCoreExpr b]
  | .pair_fst _ _ _ t    => return mkCoreApp (.op booleLoc (mkIdent "pair..fst") none) [← toCoreExpr t]
  | .pair_snd _ _ _ t    => return mkCoreApp (.op booleLoc (mkIdent "pair..snd") none) [← toCoreExpr t]
  | .pair_isPair _ _ _ p => return mkCoreApp (.op booleLoc (mkIdent "pair..isMkpair") none) [← toCoreExpr p]
  | .option_some _ _ e   => return mkCoreApp (.op booleLoc (mkIdent "some") none) [← toCoreExpr e]
  | .option_none _ t     => return mkCoreApp (.op booleLoc (mkIdent "none") (some (.tcons "option" [← toCoreMonoType t]))) []
  | .option_isSome _ _ o => return mkCoreApp (.op booleLoc (mkIdent "option..isSome") none) [← toCoreExpr o]
  | .option_isNone _ _ o => return mkCoreApp (.op booleLoc (mkIdent "option..isNone") none) [← toCoreExpr o]
  | .option_get _ _ o    => return mkCoreApp (.op booleLoc (mkIdent "option.get") none) [← toCoreExpr o]
  | .option_getOrElse _ _ o d => return mkCoreApp (.op booleLoc (mkIdent "option.getOrElse") none) [← toCoreExpr o, ← toCoreExpr d]
  /-  Lowering of `matches`
        e matches P(x : T)            ==>  isP(e)
        e matches P(x : T) && body    ==>  isP(e) ∧ body[x := sel_P(e)]
        e matches P(x : T) ==> body   ==>  isP(e) ==> body[x := sel_P(e)]
    `patOfAst` type-checks the pattern against the type of `e`-/
  | .matches_expr_and _ matchTy e p body => do
    let pat ← patOfAst (← toCoreMonoType matchTy) p
    let (tests, binds) := pat.lower (← toCoreExpr e)
    let body' ←  withBVarExprs binds.toArray (toCoreExpr body)
    return conj (tests ++ [body'])
  | .matches_expr_impl _ matchTy e p body => do
    let pat ← patOfAst (← toCoreMonoType matchTy) p
    let (tests, binds) := pat.lower (← toCoreExpr e)
    let body' ←  withBVarExprs binds.toArray (toCoreExpr body)
      return mkCoreApp Core.boolImpliesOp [conj tests, body']
  | .matches_expr _ matchTy e p => do
    let pat ← patOfAst (← toCoreMonoType matchTy) p
    let (tests, _) := pat.lower (← toCoreExpr e)
    return conj tests
  /-
  Lowering of `match`
    match e { P1(x : T) => b1, ..., Pn => bn, _ => b }
    lowers to
    `ite(is_P1(e), b1[x := sel_P1(e)], ...  ite tests_Pn(e), bn[binds_Pn(e)], b))`

    `tests` list of testers joined with `∧`
    `binds` list of selectors
    last arm becomes else
    `checkExhaustive` checks exhaustiveness of patterns and throws error on violation
    `patOfAst`typechecks `e` against each Pattern `Pi`
    Core's `resolve` checks that result type of each arm is the same
  -/
  | .match_expr m _ matchTy e p b ⟨_, r⟩  => do
    let arms := (p , b) :: r.toList.map (fun | .match_tail_arm _ p b =>(p, b))
    let exTy ← toCoreMonoType matchTy
    let pats ← arms.mapM fun (p, _) => patOfAst exTy p
    let bodys := toCoreBodies b r
    checkExhaustiveness m exTy pats
    let arms' := pats.zip bodys
    let e' ← toCoreExpr e
    lowerArms e' arms'
  | .unaryArithReal _ (.real_neg _) a =>
    return .app booleLoc Core.realNegOp (← toCoreExpr a)
  | .binaryArithBasicReal _ f a b =>
    let op := match f with
      | .real_add _ => Core.realAddOp
      | .real_sub _ => Core.realSubOp
      | .real_mul _ => Core.realMulOp
    return mkCoreApp op [← toCoreExpr a, ← toCoreExpr b]
  | .binaryArithDivModReal _ (.real_div _) a b =>
    return mkCoreApp Core.realDivOp [← toCoreExpr a, ← toCoreExpr b]
  | .binaryCmpBaseReal _ f a b =>
    let op := match f with
      | .real_le _ => Core.realLeOp
      | .real_lt _ => Core.realLtOp
      | .real_ge _ => Core.realGeOp
      | .real_gt _ => Core.realGtOp
    return mkCoreApp op [← toCoreExpr a, ← toCoreExpr b]
  -- Core's prefix integer operators (`int.le(a, b)`, ...), read as Core reads them,
  -- so that a program printed by Core reads as Boole.
  | .unaryArithInt _ (.int_neg _) a =>
    return .app booleLoc Core.intNegOp (← toCoreExpr a)
  | .binaryArithBasicInt _ f a b =>
    let op := match f with
      | .int_add _ => Core.intAddOp
      | .int_sub _ => Core.intSubOp
      | .int_mul _ => Core.intMulOp
    return mkCoreApp op [← toCoreExpr a, ← toCoreExpr b]
  | .binaryArithDivModInt _ f a b =>
    let op := match f with
      | .int_div _ => Core.intDivOp
      | .int_mod _ => Core.intModOp
    return mkCoreApp op [← toCoreExpr a, ← toCoreExpr b]
  | .binarySafeInt _ f a b =>
    let op := match f with
      | .int_safeDiv _ => Core.intSafeDivOp
      | .int_safeMod _ => Core.intSafeModOp
    return mkCoreApp op [← toCoreExpr a, ← toCoreExpr b]
  | .binaryTruncInt _ f a b =>
    let op := match f with
      | .int_divT _ => Core.intDivTOp
      | .int_modT _ => Core.intModTOp
      | .int_safeDivT _ => Core.intSafeDivTOp
      | .int_safeModT _ => Core.intSafeModTOp
    return mkCoreApp op [← toCoreExpr a, ← toCoreExpr b]
  | .binaryCmpBaseInt _ f a b =>
    let op := match f with
      | .int_le _ => Core.intLeOp
      | .int_lt _ => Core.intLtOp
      | .int_ge _ => Core.intGeOp
      | .int_gt _ => Core.intGtOp
    return mkCoreApp op [← toCoreExpr a, ← toCoreExpr b]
  | .struct_literal m tp fields => do
    let (⟨c_n, c_args, _⟩, dt) ← checkStructType m tp
    let inits ← structLitToCore fields
    if inits.length != c_args.length then
      throwAt m s!"'{dt.name}' has {c_args.length} fields, got {inits.length}"
    let args ← c_args.mapM fun (id, _) =>
      match inits.lookup id.name with
      | some e => pure e
      | none =>
        let declared := c_args.map (·.1.name)
        let undecl := inits.filter (!declared.contains ·.1)
        match undecl with
        | u :: _ => throwAt m s!"'{dt.name}' has no field '{u.1}'"
        | [] => throwAt m s!"missing field '{id.name}' in '{dt.name}' literal"
    return mkCoreApp (.op booleLoc c_n none) args
  | .struct_literal_pos m tp ⟨_, vals⟩ => do
    let (⟨c_n, c_args, _⟩, dt) ← checkStructType m tp
    if vals.size != c_args.length then
      throwAt m s!"'{dt.name}' has {c_args.length} fields, got {vals.size}"
    let args ← vals.attach.toList.mapM fun ⟨v, _⟩ => toCoreExpr v
    return mkCoreApp (.op booleLoc c_n none) args
  | .field_selector m _ sty s ⟨_, field⟩ =>
    -- field determines the result type and is checked by Core's resolve at the use site
    let (⟨_, c_args, _⟩, dt) ← checkStructType m sty
    let struct ← toCoreExpr s
    let some (fid, _) := c_args.find? (·.1.name == field)
      | throwAt m s!"{dt.name} has no field {field}"
    return mkCoreApp (.op booleLoc (mkIdent (Lambda.destructorFuncName dt fid)) none) [struct]
  | .field_update m sty struct _ expr ⟨_, field⟩ =>
    let (⟨c_n, c_args, _⟩, dt) ← checkStructType m sty
    let init_chain ← lowerFieldUpdateChain struct
    let expr ← toCoreExpr expr
    -- overwritten values kept for their obligations
    let (base, values, overwritten) ← addFieldUpdate m sty field expr init_chain
    let coreSty ← toCoreMonoType sty

    let args := c_args.map fun (id, _) =>
      match values[id.name]? with
      | some (_, value) => (Lambda.LExpr.liftBVars 1 value)
      | none => (mkCoreApp (.op booleLoc (mkIdent (Lambda.destructorFuncName dt id)) none)
          [.bvar booleLoc 0])
    let initBody := mkCoreApp (.op booleLoc c_n none) args
    let body := overwritten.foldl (init := initBody) fun acc (valueTy, value) =>
      .app booleLoc (.abs booleLoc "" (some valueTy) (Lambda.LExpr.liftBVars 1 acc)) (Lambda.LExpr.liftBVars 1 value)

    return .app booleLoc (.abs booleLoc "" (some coreSty) body) base
  | .seq_lit _ ty first rest =>
    let empty := Core.seqEmptyOp (some (← toCoreMonoType ty))
    let base := mkCoreApp Core.seqBuildOp [empty, ← (toCoreExpr first)]
    match rest with
    | ⟨_, none⟩  => return base
    | ⟨_, some (.lit_rest _ ⟨_, tail⟩)⟩  =>
      let vals ← tail.attach.toList.mapM fun ⟨v, _⟩ => toCoreExpr v
      return vals.foldl (fun acc v => mkCoreApp Core.seqBuildOp [acc, v]) base
  | .map_const _ kTy vTy v =>
    let vTy ← toCoreMonoType vTy
    let kTy ← toCoreMonoType kTy
    let mapConstTy := LMonoTy.mkArrow vTy [Core.mapTy kTy vTy]
    return mkCoreApp (Core.coreOpExpr (.map .Const) (some mapConstTy)) [← toCoreExpr v]
  | .array_lit _ ty first rest  =>
    modify fun s => { s with usesArrayLit := true }
    let baseTy := Core.mapTy .int (← toCoreMonoType ty)
    let base := .op booleLoc (mkIdent "$__array_base") (some baseTy)
    let base' := mkCoreApp Core.mapUpdateOp [base, .intConst booleLoc 0, ← toCoreExpr first]
    match rest with
    | ⟨_, none⟩  => return base'
    | ⟨_, some (.lit_rest _ ⟨_, tail⟩)⟩  =>
      let es ← tail.attach.toList.mapM fun ⟨v, _⟩ => toCoreExpr v
      return (es.zipIdx 1).foldl (fun map (e, i) => mkCoreApp Core.mapUpdateOp [map, .intConst booleLoc (Int.ofNat i), e]) base'
  | _ => throw (Message.fromString s!"Unsupported expression: {repr e}")
  termination_by (SizeOf.sizeOf e, 3)

private def toCoreBodies (b : Boole.Expr) (r : Array (BooleDDM.MatchRest SourceRange)) :
    List (TranslateM Core.Expression.Expr) :=
  match r with
  | ⟨[]⟩ => [toCoreExpr b]
  | ⟨.match_tail_arm _ _ b' :: rest⟩ => toCoreExpr b :: toCoreBodies b' ⟨rest⟩
  termination_by (SizeOf.sizeOf b + SizeOf.sizeOf r, 0)

end

private def nestMapSet (base : Core.Expression.Expr) (idxs : List Core.Expression.Expr) (rhs : Core.Expression.Expr) : Core.Expression.Expr :=
  match idxs with
  | [] => rhs
  | [i] => mkCoreApp Core.mapUpdateOp [base, i, rhs]
  | i :: rest =>
    let innerMap := mkCoreApp Core.mapSelectOp [base, i]
    let updatedInner := nestMapSet innerMap rest rhs
    mkCoreApp Core.mapUpdateOp [base, i, updatedInner]

private def toCoreInvariants (is : BooleDDM.Invariants SourceRange) :
    TranslateM (List (String × Core.Expression.Expr)) := do
  match is with
  | .nilInvariants _ => return []
  | .consInvariants _ lbl? e rest => do
    let lbl := match lbl?.val with
      | some (.label _ ⟨_, l⟩) => l
      | none => ""
    let e' ← toCoreExpr e
    return (lbl, e') :: (← toCoreInvariants rest)

-- Return (leOp, addOp, subOp, one) appropriate for the loop variable type.
-- TODO: add a front-end type-compat check in `lowerFor` that verifies the
-- init/limit/step expressions all have the same bitvector width as `ty`.
-- Without it, a mismatch (e.g. `bv32` loop variable with a `bv16` limit)
-- emits ill-typed `Bv32.ULe`/`Bv32.Add` ops that fail the SMT encoder's
-- type check with a low-level error far from the source location.
-- Use `toCoreMonoType` + `LMonoTy` equality to check; throw at the `for`
-- source range (`m`) so the diagnostic points at the user's code.
private def forArithOps (ty : Lambda.LMonoTy) :
    Core.Expression.Expr × Core.Expression.Expr × Core.Expression.Expr × Core.Expression.Expr :=
  match ty with
  | .bitvec n =>
    (.op booleLoc ⟨s!"Bv{n}.ULe", ()⟩ none,
     .op booleLoc ⟨s!"Bv{n}.Add", ()⟩ none,
     .op booleLoc ⟨s!"Bv{n}.Sub", ()⟩ none,
     .bitvecConst booleLoc n 1)
  | _ => (Core.intLeOp, Core.intAddOp, Core.intSubOp, .intConst booleLoc 1)

private def lowerFor
    (m : SourceRange)
    (id : Core.Expression.Ident)
    (ty : Lambda.LMonoTy)
    (initExpr guardExpr stepExpr : Core.Expression.Expr)
    (measure : Option Core.Expression.Expr)
    (invs : List (String × Core.Expression.Expr))
    (body : List Core.Statement) : TranslateM Core.Statement := do
  let blockLabel ← defaultLabel m "for" none
  let initStmt : Core.Statement := Core.Statement.init id (.forAll [] ty) (.det initExpr) (← toCoreMetaData m)
  let stepStmt : Core.Statement := Core.Statement.set id stepExpr (← toCoreMetaData m)
  let loopBody := body ++ [stepStmt]
  return .block blockLabel [initStmt, .loop (.det guardExpr) measure invs loopBody (← toCoreMetaData m)] (← toCoreMetaData m)

private def lowerVarStatement (m : SourceRange) (ds : BooleDDM.DeclList SourceRange) : TranslateM (List Core.Statement) := do
  let mut outRev : List Core.Statement := []
  let mut newBVarsRev : List Core.Expression.Expr := []
  for d in declListToList ds do
    let (id, ty) ← toCoreBind d
    newBVarsRev := (.fvar booleLoc id none : Core.Expression.Expr) :: newBVarsRev
    outRev := Core.Statement.init id ty .nondet (← toCoreMetaData m) :: outRev
  modify fun st => { st with bvars := st.bvars ++ newBVarsRev.reverse.toArray }
  return outRev.reverse

mutual

private def toCoreBlock (b : BooleDDM.Block SourceRange) : TranslateM (List Core.Statement) := do
  match b with
  | .block _ ⟨_, ss⟩ =>
    let parts ← ss.toList.mapM fun s =>
      match s with
      | .varStatement m _ ds => lowerVarStatement m ds
      | _ => return [← toCoreStmt s]
    return parts.flatten
  termination_by SizeOf.sizeOf b
  decreasing_by simp_all; term_by_mem

/-- Compute the sorted typed-parameter prefix that both procedure headers and
    call sites must agree on.  Returns `(modifiesTyped, readOnlyGlobals)`, each
    sorted by name for deterministic ordering across HashMap iterations. -/
private def getGlobalParamPrefix (n : String)
    : TranslateM (ListMap Core.CoreIdent Lambda.LMonoTy × ListMap Core.CoreIdent Lambda.LMonoTy) := do
  let modifiesTyped : ListMap Core.CoreIdent Lambda.LMonoTy :=
    ((← get).modifiesMap.getD n []).mergeSort (·.1.name < ·.1.name)
  let modifiesNames := modifiesTyped.map (·.fst.name)
  let readOnlyGlobals : ListMap Core.CoreIdent Lambda.LMonoTy :=
    ((← get).globalVarTypes.toList.filterMap fun (name, ty) =>
      if modifiesNames.contains name then none
      else some (mkIdent name, ty)).mergeSort (·.1.name < ·.1.name)
  return (modifiesTyped, readOnlyGlobals)

/-- Build `CallArg` prefix for a call site from `getGlobalParamPrefix`.
    Modified globals become `inoutArg`; read-only globals become `inArg`. -/
private def constructProcArgsPrefix (n : String)
    : TranslateM (List (Imperative.CallArg Core.Expression)) := do
  let (modifiesTyped, readOnlyGlobals) ← getGlobalParamPrefix n
  let modifiesArgs := modifiesTyped.map fun (id, _) => Imperative.CallArg.inoutArg id
  let readOnlyArgs := readOnlyGlobals.map
    fun (id, _) => Imperative.CallArg.inArg (Lambda.LExpr.fvar booleLoc id none : Core.Expression.Expr)
  return modifiesArgs ++ readOnlyArgs

/-- Returns `true` when the annotation contains a bare `@[reachCheck]` flag,
    indicating that this `assert`/`cover` is a reachability check. -/
private def hasReachCheckAnn
    (ann : Ann (Option (BooleDDM.MetadataAnn SourceRange)) SourceRange) : Bool :=
  match ann.val with
  | none => false
  | some (.mdAnn _ ⟨_, entries⟩) =>
    entries.toList.any fun entry => match entry with
      | .mdAnnFlag _ (.mdAnnKeyBare _ ⟨_, "reachCheck"⟩) => true
      | _ => false

private def toCoreStmt (s : BooleDDM.Statement SourceRange) : TranslateM Core.Statement := do
  match s with
  | .varStatement m _ ds =>
    let out ← lowerVarStatement m ds
    let some first := out.head?
      | throwAt m "Empty var declaration list"
    match ds with
    | .declAtom _ _ => return first
    | _ => return .block "var" out (← toCoreMetaData m)
  | .initStatement m _ ty ⟨_, n⟩ e =>
    let rhs ← toCoreExpr e
    modify fun st => { st with bvars := st.bvars.push (.fvar booleLoc (mkIdent n) none) }
    return Core.Statement.init (mkIdent n) (← toCoreType ty) (.det rhs) (← toCoreMetaData m)
  | .assign m _ _ lhs rhs =>
    let rec lhsParts (lhs : BooleDDM.Lhs SourceRange) : TranslateM (String × List Core.Expression.Expr) := do
      match lhs with
      | .lhsIdent _ ⟨_, n⟩ => return (n, [])
      | .lhsArray _ _ l i =>
        let (n, isRev) ← lhsParts l
        return (n, (← toCoreExpr i) :: isRev)
    let (n, idxsRev) ← lhsParts lhs
    let idxs := idxsRev.reverse
    let base := .fvar booleLoc (mkIdent n) none
    return Core.Statement.set (mkIdent n) (nestMapSet base idxs (← toCoreExpr rhs)) (← toCoreMetaData m)
  | .assume m _ ⟨_, l?⟩ e =>
    return Core.Statement.assume (← defaultLabel m "assume" l?) (← toCoreExpr e) (← toCoreMetaData m)
  | .assert m rc? ⟨_, l?⟩ e =>
    let md ← toCoreMetaData m
    let md := if hasReachCheckAnn rc? then md.pushElem Imperative.MetaData.reachCheck (.switch true) else md
    return Core.Statement.assert (← defaultLabel m "assert" l?) (← toCoreExpr e) md
  | .cover m rc? ⟨_, l?⟩ e =>
    let md ← toCoreMetaData m
    let md := if hasReachCheckAnn rc? then md.pushElem Imperative.MetaData.reachCheck (.switch true) else md
    return Core.Statement.cover (← defaultLabel m "cover" l?) (← toCoreExpr e) md
  | .if_statement m _ c t e =>
    let thenb ← withBVars [] (toCoreBlock t)
    let elseb ← withBVars [] <| match e with
      | .else0 _ => pure []
      | .else1 _ b => toCoreBlock b
    let cond ← match c with
      | .condDet _ expr => pure (.det (← toCoreExpr expr))
      | .condNondet _ => pure .nondet
    return .ite cond thenb elseb (← toCoreMetaData m)
  | .choose_assign m ⟨_, lhs⟩ v pred =>
    let lhsExpr : Core.Expression.Expr := .fvar booleLoc (mkIdent lhs) none
    let predExpr ← withBVarExprs #[lhsExpr] (toCoreExpr pred)
    let md ← toCoreMetaData m
    let label ← defaultLabel m "choose" none
    -- Existence obligation: assert ∃ z : T . pred(z) before havocing.
    -- Without this, `havoc w; assume pred(w)` silently becomes
    -- `assume false` when pred is unsatisfiable, making every subsequent
    -- obligation verify as a false positive.
    let .mono_bind_mk _ _ vTy := v
    let vMonoTy ← toCoreMonoType vTy
    let existsBody ← withBVarExprs #[.bvar booleLoc 0] (toCoreExpr pred)
    let existsExpr : Core.Expression.Expr :=
      .quant booleLoc .exist "" (some vMonoTy) (.bvar booleLoc 0) existsBody
    let existenceAssert := Core.Statement.assert s!"{label}_exists" existsExpr md
    let havocStmt := Core.Statement.havoc (mkIdent lhs) md
    let assumeStmt := Core.Statement.assume label predExpr md
    return .block label [existenceAssert, havocStmt, assumeStmt] md
  | .havoc_statement m _ ⟨_, n⟩ =>
    return Core.Statement.havoc (mkIdent n) (← toCoreMetaData m)
  | .while_statement m _ g ⟨_, decr?⟩ invs b =>
    let guard ← match g with
      | .condDet _ expr => pure (.det (← toCoreExpr expr))
      | .condNondet _ => pure .nondet
    let measureExpr ← (match decr? with
      | none => pure none
      | some (.measure_mk _ e) => return some (← toCoreExpr e))
    return .loop guard measureExpr (← toCoreInvariants invs) (← withBVars [] (toCoreBlock b)) (← toCoreMetaData m)
  | .boole_call_statement m ⟨_, lhs⟩ ⟨_, n⟩ ⟨_, args⟩ => do
    let globalsPrefix ← constructProcArgsPrefix n
    let userIn := (← args.toList.mapM toCoreExpr).map Imperative.CallArg.inArg
    let userOut := (lhs.toList.map (mkIdent ·.val)).map Imperative.CallArg.outArg
    return Core.Statement.call n none (globalsPrefix ++ userIn ++ userOut) (← toCoreMetaData m)
  | .call_statement m _ ⟨_, n⟩ ⟨_, callArgs⟩ => do
    -- Core's form: `call f(a, out b)` is the call `call b := f(a)`. An `inout`
    -- argument is rejected, as the globals a procedure modifies are passed
    -- `inout` by `constructProcArgsPrefix`.
    let globalsPrefix ← constructProcArgsPrefix n
    let userArgs ← callArgs.toList.mapM fun ca =>
      match ca with
      | .callArgExpr _ e => return Imperative.CallArg.inArg (← toCoreExpr e)
      | .callArgOut _ ⟨_, v⟩ => return Imperative.CallArg.outArg (mkIdent v)
      | .callArgInout _ ⟨_, v⟩ =>
        throwAt m s!"'inout' argument '{v}' in call to '{n}' is not supported in Boole. Use 'modifies' clauses for mutable globals instead."
    return Core.Statement.call n none (globalsPrefix ++ userArgs) (← toCoreMetaData m)
  | .block_statement m _ ⟨_, l⟩ b =>
    return .block l (← withBVars [] (toCoreBlock b)) (← toCoreMetaData m)
  | .exit_statement m _ ⟨_, l⟩ =>
    return .exit l (← toCoreMetaData m)
  | .typeDecl_statement m _ ⟨_, n⟩ ⟨_, args?⟩ =>
    let params := match args? with
      | none => []
      | some bs => (bindingsToList bs).map bindingName
    return Core.Statement.typeDecl { name := n, params := params } (← toCoreMetaData m)
  | .funcDecl_statement m _ ⟨_, n⟩ ⟨_, targs?⟩ bs ret ⟨_, pres⟩ body _ =>
    -- A local function is a local variable initialized with a Lambda
    -- abstraction, as in Core: its parameters are de Bruijn-bound in
    -- declaration order, and outer locals are captured as free variables.
    if !(match targs? with | none => [] | some ts => typeArgsToList ts).isEmpty then
      throwAt m s!"local function '{n}': polymorphism in local functions is not supported"
    if pres.toList.any (fun | .requires_spec .. => true | _ => false) then
      throwAt m s!"local function '{n}': preconditions are not supported"
    let bsList := bindingsToList bs
    let inputsMono ← bsList.mapM toCoreBinding
    let outputMono ← toCoreMonoType ret
    let k := bsList.length
    let paramBVars : Array Core.Expression.Expr :=
      bsList.toArray.mapIdx fun i _ => .bvar booleLoc (k - 1 - i)
    let bodyExpr ← withBVarExprs paramBVars (toCoreExpr body)
    let lambda := inputsMono.foldr
      (fun (id, ty) acc => .abs booleLoc id.name (some ty) acc) bodyExpr
    let funcTy := Lambda.LMonoTy.mkArrow' outputMono (inputsMono.map (·.2))
    -- Keep function name in local scope for subsequent statements.
    modify fun st => { st with bvars := st.bvars.push (.fvar booleLoc (mkIdent n) (some funcTy)) }
    return .init (mkIdent n) (.forAll [] funcTy) (.det lambda) (← toCoreMetaData m)
  | .for_statement m v init guard step invs body =>
    let (id, ty) ← toCoreMonoBind v
    let initExpr ← toCoreExpr init
    withBVars [id.name] do
      let body ← withBVars [] (toCoreBlock body)
      lowerFor
        m id ty
        initExpr
        (← toCoreExpr guard)
        (← toCoreExpr step)
        none
        (← toCoreInvariants invs)
        body
  | .for_to_by_statement m v init limit ⟨_, step?⟩ ⟨_, decr?⟩ invs body =>
    let (id, ty) ← toCoreMonoBind v
    let (leOp, addOp, _, one) := forArithOps ty
    let initExpr ← toCoreExpr init
    let limitExpr ← toCoreExpr limit
    withBVars [id.name] do
      let guard := mkCoreApp leOp [.fvar booleLoc id none, limitExpr]
      let stepExpr ← ((match step? with
        | none => pure one
        | some (.step _ e) => toCoreExpr e) : TranslateM Core.Expression.Expr)
      let measureExpr ← (match decr? with
        | none => pure none
        | some (.measure_mk _ e) => return some (← toCoreExpr e))
      let body ← withBVars [] (toCoreBlock body)
      lowerFor m id ty initExpr guard
        (mkCoreApp addOp [.fvar booleLoc id none, stepExpr])
        measureExpr (← toCoreInvariants invs) body
  | .for_down_to_by_statement m v init limit ⟨_, step?⟩ ⟨_, decr?⟩ invs body =>
    let (id, ty) ← toCoreMonoBind v
    let (leOp, _, subOp, one) := forArithOps ty
    let initExpr ← toCoreExpr init
    let limitExpr ← toCoreExpr limit
    withBVars [id.name] do
      let guard := mkCoreApp leOp [limitExpr, .fvar booleLoc id none]
      let stepExpr ← ((match step? with
        | none => pure one
        | some (.step _ e) => toCoreExpr e) : TranslateM Core.Expression.Expr)
      let measureExpr ← (match decr? with
        | none => pure none
        | some (.measure_mk _ e) => return some (← toCoreExpr e))
      let body ← withBVars [] (toCoreBlock body)
      lowerFor m id ty initExpr guard
        (mkCoreApp subOp [.fvar booleLoc id none, stepExpr])
        measureExpr (← toCoreInvariants invs) body
  termination_by SizeOf.sizeOf s

end

private def checkAttrOf (f? : Option (BooleDDM.Free SourceRange)) : Core.Procedure.CheckAttr :=
  match f? with
  | some _ => .Free
  | none => .Default

private def toCoreDatatypeConstr
    (dtypeName : String)
    (c : BooleDDM.Constructor SourceRange) : TranslateM (Lambda.LConstr Unit) := do
  match c with
  | .constructor_mk _ ⟨_, cname⟩ ⟨_, fields?⟩ =>
    let args ← ((match fields? with
      | none => pure []
      | some ⟨_, fs⟩ => fs.toList.mapM toCoreBinding) : TranslateM (List (Core.Expression.Ident × Lambda.LMonoTy)))
    return { name := mkIdent cname
             args := args
             testerName := s!"{dtypeName}..is{cname}" }

private def toCoreDatatype
    (m : SourceRange)
    (dtypeName : String)
    (typeParams : List String)
    (ctors : BooleDDM.ConstructorList SourceRange) : TranslateM (Lambda.LDatatype Unit) := do
  let ctorList := constructorListToList ctors
  match ctorList with
  | [] => throwAt m s!"Datatype {dtypeName} must have at least one constructor"
  | ctor :: rest =>
    let first ← toCoreDatatypeConstr dtypeName ctor
    let restConstrs ← rest.mapM (toCoreDatatypeConstr dtypeName)
    let constrs := first :: restConstrs
    return { name := dtypeName
             typeArgs := typeParams
             constrs := constrs
             constrs_ne := by simp }

private def toCoreDatatypeDecl (decl : BooleDDM.DatatypeDecl SourceRange) : TranslateM (Lambda.LDatatype Unit) := do
  match decl with
  | .datatype_decl m ⟨_, dtypeName⟩ ⟨_, typeParams?⟩ ctors =>
    let typeParams := match typeParams? with
      | none => []
      | some bs => (bindingsToList bs).map bindingName
    withTypeBVars typeParams do
      toCoreDatatype m dtypeName typeParams ctors

private def toCoreStructDecl
    (dtypeName : String)
    (typeParams? : Option (BooleDDM.Bindings SourceRange))
    (fields : BooleDDM.StructFields SourceRange) : TranslateM (Lambda.LDatatype Unit) := do
  let typeParams := match typeParams? with
    | none => []
    | some bs => (bindingsToList bs).map bindingName
  withTypeBVars typeParams do
    let fields' := match fields with
    | .struct_fields _ ⟨_, fields⟩ => fields.toList
    let args ← fields'.mapM fun field =>
      match field with
      | .struct_field _ ⟨_, fieldName⟩ ty =>
        return (mkIdent fieldName, ← toCoreMonoType ty)
    let cname := s!"Mk{dtypeName}"
    return {
      name := dtypeName
      typeArgs := typeParams
      constrs := [{
        name := mkIdent cname
        args := args
        testerName := s!"{dtypeName}..is{cname}"
      }]
      constrs_ne := by simp }

private def toCoreSpecElts (_m : SourceRange) (pname : String) (elts : Array (BooleDDM.SpecElt SourceRange)) : TranslateM Core.Procedure.Spec := do
  let mut reqs : List (Core.CoreLabel × Core.Procedure.Check) := []
  let mut enss : List (Core.CoreLabel × Core.Procedure.Check) := []
  for e in elts.toList do
    match e with
    | .modifies_spec _ _ => pure ()
    | .requires_spec em ⟨_, l?⟩ ⟨_, free?⟩ cond =>
      let md ← toCoreMetaData em
      reqs := (← defaultLabel em s!"{pname}_requires" l?, { expr := ← toCoreExpr cond, attr := checkAttrOf free?, md := md }) :: reqs
    | .ensures_spec em ⟨_, l?⟩ ⟨_, free?⟩ cond =>
      let md ← toCoreMetaData em
      enss := (← defaultLabel em s!"{pname}_ensures" l?, { expr := ← toCoreExpr cond, attr := checkAttrOf free?, md := md }) :: enss
  return { preconditions := reqs.reverse, postconditions := enss.reverse }

private def toCoreSpec (m : SourceRange) (pname : String) (spec? : Option (BooleDDM.Spec SourceRange)) : TranslateM Core.Procedure.Spec := do
  match spec? with
  | none => return { preconditions := [], postconditions := [] }
  | some (.spec_mk _ ⟨_, elts⟩) =>
    toCoreSpecElts m pname elts
  | some (.spec_separation_mk sm _ _) =>
    throwAt sm s!"procedure '{pname}': `spec separation` is not supported in Boole"

private def lowerPureFuncDef
    (m : SourceRange)
    (n : String)
    (tys : List String)
    (bs : BooleDDM.Bindings SourceRange)
    (ret : Boole.Type)
    (pres : Array (BooleDDM.SpecElt SourceRange))
    (body : Boole.Expr)
    (inline : Bool)
    (measure? : Option Boole.Expr := none) : TranslateM Core.Function := do
  withTypeBVars tys do
    let bsList := bindingsToList bs
    let inputs ← bsList.mapM toCoreBinding
    let inputNames := bsList.map bindingName
    -- Propagate @[cases] to FuncAttr.inlineIfConstr so the Core verifier
    -- accepts the structural recursion argument for rec functions.
    let casesIdx := bsList.findIdx? fun
      | .casesBinding _ _ _ => true
      | _ => false
    let pres ← withBVars inputNames (toCoreSpecElts m n pres)
    let pres := pres.preconditions.map (fun (_, c) => ⟨c.expr, booleLoc⟩)
    let body ← withBVars inputNames (toCoreExpr body)
    let measure ← withBVars inputNames (measure?.mapM toCoreExpr)
    let attr :=
      if inline then #[.inline]
      else match casesIdx with
        | some i => #[Strata.DL.Util.FuncAttr.inlineIfConstr i]
        | none   => #[]
    return {
      name := mkIdent n
      typeArgs := tys
      inputs := inputs
      output := ← toCoreMonoType ret
      body := some body
      attr := attr
      axioms := []
      preconditions := pres
      measure := measure
    }

private def collectModifiesFromSpec
    (fileName : String)
    (pname : String)
    (spec? : Option (BooleDDM.Spec SourceRange))
    (varTypes : Std.HashMap String Lambda.LMonoTy)
    : Except Message (List (Core.Expression.Ident × Lambda.LMonoTy)) := do
  match spec? with
  | none => return []
  | some (.spec_mk _ ⟨_, elts⟩) =>
    let mut mods : List (Core.Expression.Ident × Lambda.LMonoTy) := []
    for e in elts.toList do
      match e with
      | .modifies_spec m ⟨_, names⟩ =>
        for ⟨_, vname⟩ in names.toList do
          match varTypes.get? vname with
          | some ty => mods := (mkIdent vname, ty) :: mods
          | none =>
            throw (Message.withRange ⟨⟨fileName⟩, m⟩
              f!"modifies variable '{vname}' in procedure '{pname}' not found in global variable declarations")
      | _ => pure ()
    return mods.reverse
  | some (.spec_separation_mk sm _ _) =>
    throw (Message.withRange ⟨⟨fileName⟩, sm⟩
      f!"procedure '{pname}': `spec separation` is not supported in Boole")

private def translateProcedureDecl
    (m : SourceRange) (n : String) (tys : List String)
    (inputs : ListMap Core.CoreIdent Lambda.LMonoTy)
    (outputs : ListMap Core.CoreIdent Lambda.LMonoTy)
    (spec? : Option (BooleDDM.Spec SourceRange))
    (body? : Option (BooleDDM.Block SourceRange))
    (isOpaque : Bool := false)
    (scope : Option (List String) := none)
    : TranslateM (List Core.Decl) := do
  let (modifiesTyped, readOnlyGlobals) ← getGlobalParamPrefix n
  let allInputs := modifiesTyped ++ readOnlyGlobals ++ inputs
  let allOutputs := modifiesTyped ++ outputs
  -- Only user-declared names need bvar scoping; globals are resolved as fvars.
  -- `scope` is the order the parameters are bound in, when it is not the
  -- inputs followed by the outputs.
  let paramNames := scope.getD (inputs.map (·.fst.name) ++ outputs.map (·.fst.name))
  -- Set inout names so `old` is only applied to modifies-converted parameters.
  let inoutNames := modifiesTyped.map (·.fst.name)
  let savedInoutNames := (← get).currentInoutNames
  modify fun s => { s with currentInoutNames := inoutNames }
  let spec ← withBVars paramNames (toCoreSpec m n spec?)
  -- Wrap body in a labeled block so `exit procName;` implements early return.
  let bodyStmts ← match body? with
    | none => pure []
    | some b => withBVars paramNames (toCoreBlock b)
  modify fun s => { s with currentInoutNames := savedInoutNames }
  let body : List Core.Statement := match bodyStmts with
    | [] => []
    | stmts => [.block n stmts .empty]
  return [.proc {
    header := { name := mkIdent n, typeArgs := tys, inputs := allInputs, outputs := allOutputs }
    spec := spec
    body := if body?.isSome then .structured body isOpaque else .abstract
  } .empty]

private def toCoreDecls (cmd : BooleDDM.Command SourceRange) : TranslateM (List Core.Decl) := do
  match cmd with
  | .boole_procedure m nameAnn targsAnn ins outsAnn _ specAnn bodyAnn =>
    let n := nameAnn.val
    let tys := match targsAnn.val with | none => [] | some ts => typeArgsToList ts
    withTypeBVars tys do
      let inputs ← (bindingsToList ins).mapM toCoreBinding
      let outputs ← match outsAnn.val with
        | none => pure []
        | some os => (monoDeclListToList os).mapM toCoreMonoBind
      translateProcedureDecl m n tys inputs outputs specAnn.val bodyAnn.val
  | .command_procedure m _ nameAnn targsAnn ins specAnn opqAnn bodyAnn =>
    -- Core's form: an `out` parameter is an output, as one declared with
    -- `returns`. An `inout` parameter is rejected, as the globals a procedure
    -- modifies are its `inout` parameters (`getGlobalParamPrefix`).
    let n := nameAnn.val
    if let some param := inoutBinding? ins then
      throwAt m s!"Boole procedure '{n}': 'inout' modifier on parameter '{param}' is not supported. Use 'modifies' clauses for mutable globals instead."
    let tys := match targsAnn.val with | none => [] | some ts => typeArgsToList ts
    withTypeBVars tys do
      let bs := bindingsToList ins
      let isOut := fun (b : BooleDDM.Binding SourceRange) => match b with
        | .outBinding .. => true
        | _ => false
      let inputs ← (bs.filter (!isOut ·)).mapM toCoreBinding
      let outputs ← (bs.filter isOut).mapM toCoreBinding
      -- The body refers to the parameters in the order they are declared.
      translateProcedureDecl m n tys inputs outputs specAnn.val bodyAnn.val opqAnn.val.isSome
        (scope := bs.map bindingName)
  | .command_cfg_procedure m _ nameAnn _ _ _ _ _ =>
    throwAt m s!"Boole procedure '{nameAnn.val}': CFG-form procedure bodies (`cfg ENTRY \{ ... }`) are not supported in Boole; use a structured body."
  | .command_typedecl _ _ ⟨_, n⟩ ⟨_, args?⟩ =>
    let params := match args? with
      | none => []
      | some bs => (bindingsToList bs).map bindingName
    return [.type (.con { name := n, params := params }) .empty]
  | .command_typesynonym _ _ ⟨_, n⟩ ⟨_, args?⟩ _ rhs =>
    let tys := match args? with
      | none => []
      | some bs => (bindingsToList bs).map bindingName
    withTypeBVars tys do
      return [.type (.syn { name := n, typeArgs := tys, type := ← toCoreMonoType rhs }) .empty]
  | .command_constdecl _ _ ⟨_, n⟩ ret =>
    return [.func { name := mkIdent n, typeArgs := [], inputs := [], output := ← toCoreMonoType ret, body := none, attr := #[], axioms := [] } .empty]
  | .command_constdef _m _ ⟨_, n⟩ retTy value ⟨_, inline?⟩ =>
    let body ← toCoreExpr value
    let attr : Array Strata.DL.Util.FuncAttr := if inline?.isSome then #[.inline] else #[]
    return [.func { name := mkIdent n, typeArgs := [], inputs := [], output := ← toCoreMonoType retTy, body := some body, attr := attr, axioms := [] } .empty]
  | .command_fndecl _ _ ⟨_, n⟩ ⟨_, targs?⟩ bs ret =>
    let tys := match targs? with | none => [] | some ts => typeArgsToList ts
    withTypeBVars tys do
      return [
        .func { name := mkIdent n, typeArgs := tys, inputs := ← (bindingsToList bs).mapM toCoreBinding, output := ← toCoreMonoType ret, body := none, attr := #[], axioms := [] }
           .empty]
  | .command_fndef m _ ⟨_, n⟩ ⟨_, targs?⟩ bs ret ⟨_, pres⟩ body ⟨_, inline?⟩ =>
    let tys := match targs? with | none => [] | some ts => typeArgsToList ts
    return [.func (← lowerPureFuncDef m n tys bs ret pres body inline?.isSome) .empty]
  | .command_choosefndef _ ⟨_, n⟩ ⟨_, targs?⟩ bs ret v pred =>
    -- `function f(params) : R := ε z :: pred(z, params)`
    -- Emits: uninterpreted function declaration + axiom
    --   ∀ params, (∃ z, pred(z, params)) → (∀ z, z = f(params) → pred(z, params))
    -- The function is total; its result satisfies pred only when a witness exists.
    -- An unsatisfiable predicate imposes no guarantee on the result.
    -- De Bruijn context for pred (from @[scope(b)] v + @[scope(v)] pred):
    --   bvar 0 = z, bvar 1 = pn (innermost param), ..., bvar n = p1 (outermost param)
    -- Both the existential and universal bind z innermost, with params outermost.
    let tys := match targs? with | none => [] | some ts => typeArgsToList ts
    withTypeBVars tys do
      let bsList := bindingsToList bs
      let inputs ← bsList.mapM toCoreBinding
      let retTy ← toCoreMonoType ret
      let (_, vTy) ← toCoreMonoBind v
      let numParams := bsList.length
      let funcDecl : Core.Decl :=
        .func { name := mkIdent n, typeArgs := tys, inputs := inputs, output := retTy,
                body := none, attr := #[], axioms := [] } .empty
      -- Push n+1 passthrough bvar entries (for z=bvar0, pn=bvar1, ..., p1=bvar n) so that
      -- getBVarExpr doesn't throw. Passthrough entries return the original index unchanged,
      -- so pred's natural de Bruijn indices are preserved in both branches of the guard.
      let bvarPassthroughs := Array.range (numParams + 1) |>.map (.bvar booleLoc ·)
      let predCore ← withBVarExprs bvarPassthroughs (toCoreExpr pred)
      -- f(p1,...,pn): p1 = bvar n (outermost), p2 = bvar n-1, ..., pn = bvar 1 (innermost param)
      let funcCallBvar : Core.Expression.Expr :=
        (List.range numParams).foldl (fun acc i =>
          .app booleLoc acc (.bvar booleLoc (numParams - i)))
          (.op booleLoc (mkIdent n) none)
      let zEqF : Core.Expression.Expr := .eq booleLoc (.bvar booleLoc 0) funcCallBvar
      let axiomInner := mkCoreApp Core.boolImpliesOp [zEqF, predCore]
      -- Both branches bind their own z; parameter indices stay unchanged.
      let existsExpr : Core.Expression.Expr :=
        .quant booleLoc .exist "" (some vTy) (.bvar booleLoc 0) predCore
      let choiceExpr : Core.Expression.Expr :=
        .quant booleLoc .all "" (some vTy) (.bvar booleLoc 0) axiomInner
      let guardedChoice := mkCoreApp Core.boolImpliesOp [existsExpr, choiceExpr]
      let axiomExpr := (inputs.map Prod.snd).foldr (fun ty acc =>
        .quant booleLoc .all "" (some ty) (.bvar booleLoc 0) acc) guardedChoice
      let axiomDecl : Core.Decl :=
        .ax { name := s!"{n}_choose_axiom", e := axiomExpr } .empty
      return [funcDecl, axiomDecl]
  | .command_recfndefs _ _ ⟨_, funcs⟩ =>
    -- Mirror the DDM elaborator's @[declareFn] sibling-bvar accumulation:
    -- the i-th function's body sees the i preceding siblings as bvars.
    let funcList := funcs.toList
    let (fsRev, _) ← funcList.foldlM (init := ([], [])) fun (acc, prevNames) func =>
      match func with
      | .recfn_decl m ⟨_, n⟩ ⟨_, targs?⟩ bs ret ⟨_, pres⟩ ⟨_, decr?⟩ body => do
        let tys := match targs? with | none => [] | some ts => typeArgsToList ts
        let measureExpr? := match decr? with
          | some (.measure_mk _ e) => some e
          | _ => none
        let siblingBvars := prevNames.map fun sn =>
          (.op booleLoc (mkIdent sn) none : Core.Expression.Expr)
        let f ← withBVarExprs siblingBvars.toArray
          (lowerPureFuncDef m n tys bs ret pres body false measureExpr?)
        return ({ f with isRecursive := true } :: acc, prevNames ++ [n])
    return [.recFuncBlock fsRev.reverse .empty]
  | .command_var _m _b =>
    return []
  | .command_axiom m _ ⟨_, l?⟩ e =>
    return [.ax { name := ← defaultLabel m "axiom" l?, e := ← toCoreExpr e } .empty]
  -- `axiom`/`lemma [name] (x : T, ...) { triggers }: e` stand for a `forall` over
  -- the parameters; triggers are dropped, as for `forall` expressions.
  | .command_axiom_params m _ ⟨_, l?⟩ ds _ e =>
    return [.ax { name := ← defaultDeclLabel m "axiom" l?, e := ← toCoreQuant true ds e } .empty]
  | .command_lemma m _ ⟨_, l?⟩ e =>
    return [.lemma { name := ← defaultLabel m "lemma" l?, e := ← toCoreExpr e } .empty]
  | .command_lemma_targs m _ ⟨_, l?⟩ targs e =>
    let tys := typeArgsToList targs
    withTypeBVars tys do
      return [.lemma { name := ← defaultDeclLabel m "lemma" l?, typeArgs := tys,
                       e := ← toCoreExpr e } .empty]
  | .command_lemma_params m _ ⟨_, l?⟩ ⟨_, targs?⟩ ds _ e =>
    let tys := match targs? with | none => [] | some ts => typeArgsToList ts
    withTypeBVars tys do
      return [.lemma { name := ← defaultDeclLabel m "lemma" l?, typeArgs := tys,
                       e := ← toCoreQuant true ds e } .empty]
  | .command_distinct m _ ⟨_, l?⟩ ⟨_, es⟩ =>
    return [.distinct (mkIdent (← defaultLabel m "distinct" l?)) (← es.toList.mapM toCoreExpr) .empty]
  | .command_block _ b =>
    -- Core decls do not have a standalone "top-level block" form, so a Boole
    -- command-level block is wrapped as a synthetic procedure declaration.
    return [.proc {
      header := { name := mkIdent topLevelBlockProcedureName, typeArgs := [], inputs := [], outputs := [] }
      spec := { preconditions := [], postconditions := [] }
      body := .structured (← toCoreBlock b) false
    } .empty]
  | .command_datatypes _ _ ⟨_, decls⟩ =>
    let datatypes ← decls.toList.mapM toCoreDatatypeDecl
    return [.type (.data datatypes) .empty]
  | .command_struct _ ⟨_, n⟩ ⟨_, params?⟩ fields =>
    -- lowers struct declaration with `struct Name {field : type, ...}` to Core Datatype `datatype Name () {mkName(field : type, ...)}`
    -- tester and selector functions created but not registered
    let dt ← toCoreStructDecl n params? fields
    return [.type (.data [dt]) .empty]

/-- Render a `Boole.Program` to a format object using the provided `GlobalContext` and
`DialectMap`. These should come from the originating `Strata.Program` (i.e. `env.globalContext`
and `env.dialects`), since fvar indices in `prog` are relative to that context.

This mirrors `Core.formatProgram`: both functions accept an external context rather than
recomputing one from the program structure, because the container operation (`Boole.prog`)
carries no binding specs and therefore produces an empty `GlobalContext` when processed alone.
-/
def formatProgram (prog : Boole.Program) (gctx : GlobalContext) (dialects : DialectMap) : Std.Format :=
  let ctx := FormatContext.ofDialects dialects gctx {}
  let state : FormatState := {
    openDialects := dialects.toList.foldl (init := {}) fun a d => a.insert d.name
  }
  (mformat (ArgF.op prog.toAst) ctx state).format

-- Uninterpreted polymorphic base map `array_base<T>() : Map int T` used as the
-- base map when lowering array literals `#[e0, e1, ..., en-1]`
def arrayBaseFunc : List Core.Decl := [.func {
  name := "$__array_base"
  typeArgs := ["T"]
  inputs := []
  output := Core.mapTy .int (.ftvar "T")
  body := none
} .empty]


def toCoreProgram (p : Boole.Program) (gctx : GlobalContext := {}) (fileName : String := "") : Except Message Core.Program := do
  match p with
  | .prog _ ⟨_, cmds⟩ =>
    -- Pre-pass: collect global variable types, constructor types and modifies info.
    let mut varTypes : Std.HashMap String Lambda.LMonoTy := {}
    let mut ctorTypes : Std.HashMap String (Lambda.LDatatype Unit) := {}
    let mut modMap : Std.HashMap String (List (Core.Expression.Ident × Lambda.LMonoTy)) := {}
    for cmd in cmds do
      match cmd with
      | .command_var _ (.bind_mk _ ⟨_, n⟩ _ ty) =>
          let mty ← (toCoreMonoType ty).run' { fileName := fileName, gctx := gctx }
          varTypes := varTypes.insert n mty
      | .boole_procedure _ nameAnn _ _ _ _ specAnn _ =>
        let mods ← collectModifiesFromSpec fileName nameAnn.val specAnn.val varTypes
        if !mods.isEmpty then modMap := modMap.insert nameAnn.val mods
      | .command_procedure _ _ nameAnn _ _ specAnn _ _ =>
        let mods ← collectModifiesFromSpec fileName nameAnn.val specAnn.val varTypes
        if !mods.isEmpty then modMap := modMap.insert nameAnn.val mods
      | .command_datatypes _ _ ⟨_, decls⟩ =>
        ctorTypes := decls.foldl (init := ctorTypes) fun acc d =>
        match (toCoreDatatypeDecl d).run' { gctx := gctx } with
        | .ok dt => dt.constrs.foldl (init := acc) fun acc c => acc.insert c.name.name dt
        | .error _ => acc
      | .command_struct m ⟨_, n⟩ ⟨_, params?⟩ fields =>
        let dt ← (toCoreStructDecl n params? fields).run' { fileName := fileName, gctx := gctx }
        let (dup, ctorTypes') := ctorTypes.containsThenInsert s!"Mk{n}" dt
        if dup then throw (Message.withRange ⟨⟨fileName⟩, m⟩ s!"'Mk{n}' clashes with an existing constructor name - rename '{n}'")
        else ctorTypes := ctorTypes'
      | _ => pure ()
    let init : TranslateState := {
      fileName := fileName
      gctx := gctx
      modifiesMap := modMap
      globalVarTypes := varTypes
      ctorTypes := ctorTypes
    }
    let act : TranslateM Core.Program := do
      let decls := (← cmds.mapM toCoreDecls).toList.flatten
      let decls := if (← get).usesArrayLit then arrayBaseFunc ++ decls else decls
      return { decls := decls }
    act.run' init

open Lean.Parser in

/-- Parse Boole syntax using generated `BooleDDM.Program.ofAst`. -/
def getProgram (p : StrataDDM.Program) : Except Message Boole.Program := do
  let cmds : Array Arg := p.commands.map ArgF.op
  let progOp : Operation :=
    { ann := default
      name := q`Boole.prog
      args := #[.seq default .spacePrefix cmds] }
  match BooleDDM.Program.ofAst progOp with
  | .ok prog => return prog
  | .error e => throw (Message.fromString e)


-- ── Programmatic binary-nat preamble ─────────────────────────────────────────
-- Builds the binary-nat library (pos/nat datatypes + arithmetic functions +
-- bridge axioms) as Core.Decl values directly without DDM/Boole parsing.

private def natCorePreamble : List Core.Decl :=
  let posTy  : LMonoTy := .tcons "pos"  []
  let natTy  : LMonoTy := .tcons "nat"  []
  let intTy  : LMonoTy := .tcons "int"  []
  let boolTy : LMonoTy := .tcons "bool" []
  let op' (n : String) : Core.Expression.Expr := .op   booleLoc ⟨n, ()⟩ none
  let fv' (n : String) : Core.Expression.Expr := .fvar booleLoc ⟨n, ()⟩ none
  let int' (n : Int) : Core.Expression.Expr := .intConst booleLoc n
  let app1 (f a   : Core.Expression.Expr) : Core.Expression.Expr := .app booleLoc f a
  let app2 (f a b : Core.Expression.Expr) : Core.Expression.Expr := .app booleLoc (.app booleLoc f a) b
  let ite' (c t el : Core.Expression.Expr) : Core.Expression.Expr := .ite booleLoc c t el
  let eq'  (a b    : Core.Expression.Expr) : Core.Expression.Expr := .eq  booleLoc a b
  let bv0 : Core.Expression.Expr := .bvar booleLoc 0
  let constr (dt cname : String) (args : List (Core.Expression.Ident × LMonoTy)) : LConstr Unit :=
    { name := ⟨cname, ()⟩, args := args, testerName := s!"{dt}..is{cname}" }
  let mkFunc (name : String) (inputs : List (Core.Expression.Ident × LMonoTy))
      (output : LMonoTy) (body : Core.Expression.Expr) : Core.Decl :=
    .func { name := ⟨name, ()⟩, typeArgs := [], inputs := inputs, output := output,
            body := some body, attr := #[], axioms := [],
            preconditions := [], measure := none }
           .empty
  -- Uninterpreted function: no body, so the SMT encoder emits `declare-fun`
  -- instead of a `define-fun` macro.  Meaning comes from separate axioms.
  let mkFuncNoBody (name : String) (inputs : List (Core.Expression.Ident × LMonoTy))
      (output : LMonoTy)
      (pres : List (DL.Util.FuncPrecondition Core.Expression.Expr Core.ExpressionMetadata) := []) : Core.Decl :=
    .func { name := ⟨name, ()⟩, typeArgs := [], inputs := inputs, output := output,
            body := none, attr := #[], axioms := [],
            preconditions := pres, measure := none }
           .empty
  let mkRec (name : String) (inputs : List (Core.Expression.Ident × LMonoTy))
      (output : LMonoTy) (body : Core.Expression.Expr)
      (attr : Array Strata.DL.Util.FuncAttr)
      (measure : Option Core.Expression.Expr) : Core.Decl :=
    .recFuncBlock [{ name := ⟨name, ()⟩, typeArgs := [], inputs := inputs, output := output,
                     body := some body, isRecursive := true, attr := attr,
                     axioms := [], preconditions := [], measure := measure }] .empty

  -- pos datatype: xH, xO(xO_h: pos), xI(xI_h: pos)
  let posDecl : LDatatype Unit :=
    { name := "pos", typeArgs := [],
      constrs := [ constr "pos" "xH" []
                 , constr "pos" "xO" [(⟨"xO_h", ()⟩, posTy)]
                 , constr "pos" "xI" [(⟨"xI_h", ()⟩, posTy)] ],
      constrs_ne := by simp }
  -- nat datatype: N0, Npos(val: pos)
  let natDecl : LDatatype Unit :=
    { name := "nat", typeArgs := [],
      constrs := [ constr "nat" "N0"   []
                 , constr "nat" "Npos" [(⟨"val", ()⟩, posTy)] ],
      constrs_ne := by simp }

  -- pos.toInt: @[cases] p : pos → int
  let p := fv' "p"
  let posToInt :=
    mkRec "pos.toInt" [(⟨"p", ()⟩, posTy)] intTy
      (ite' (app1 (op' "pos..isxH") p) (int' 1)
        (ite' (app1 (op' "pos..isxO") p)
          (app2 (op' "Int.Mul") (int' 2)
            (app1 (op' "pos.toInt") (app1 (op' "pos..xO_h") p)))
          (app2 (op' "Int.Add")
            (app2 (op' "Int.Mul") (int' 2)
              (app1 (op' "pos.toInt") (app1 (op' "pos..xI_h") p)))
            (int' 1))))
      #[Strata.DL.Util.FuncAttr.inlineIfConstr 0] none

  -- nat.toInt: n : nat → int
  -- Uninterpreted; defined constructor-wise below (`nat_toInt_N0`/`nat_toInt_Npos`),
  -- like `pos.toInt`.  A body would be inlined as an SMT macro applying `nat..val`
  -- to opaque nats, forcing a constructor split at every use (Strata-Boole #14).
  let natToInt := mkFuncNoBody "nat.toInt" [(⟨"n", ()⟩, natTy)] intTy

  -- pos.fromInt: x : int → pos, decreases x
  let x := fv' "x"
  let posFromInt :=
    mkRec "pos.fromInt" [(⟨"x", ()⟩, intTy)] posTy
      (ite' (app2 (op' "Int.Le") x (int' 1))
        (op' "xH")
        (ite' (eq' (app2 (op' "Int.Mod") x (int' 2)) (int' 0))
          (app1 (op' "xO") (app1 (op' "pos.fromInt") (app2 (op' "Int.Div") x (int' 2))))
          (app1 (op' "xI") (app1 (op' "pos.fromInt") (app2 (op' "Int.Div") x (int' 2))))))
      #[] (some x)

  -- nat.fromInt: x : int → nat
  -- Uninterpreted; defined below.  Must stay a symbol: inlined, the bridge
  -- axiom `nat_fromInt_toInt` no longer matches `nat.toInt(nat.fromInt(x))`.
  let natFromInt := mkFuncNoBody "nat.fromInt" [(⟨"x", ()⟩, intTy)] natTy

  -- Bridge axioms
  let axNonneg : Core.Decl := .ax
    { name := "nat_nonneg"
      e := .quant booleLoc .all "" (some natTy) bv0
             (app2 (op' "Int.Le") (int' 0) (app1 (op' "nat.toInt") bv0)) }
    .empty
  let axFromIntToInt : Core.Decl := .ax
    { name := "nat_fromInt_toInt"
      e := .quant booleLoc .all "" (some intTy) bv0
             (mkCoreApp Core.boolImpliesOp
               [ app2 (op' "Int.Le") (int' 0) bv0
               , eq' (app1 (op' "nat.toInt") (app1 (op' "nat.fromInt") bv0)) bv0 ]) }
    .empty
  let axToIntFromInt : Core.Decl := .ax
    { name := "nat_toInt_fromInt"
      e := .quant booleLoc .all "" (some natTy) bv0
             (eq' (app1 (op' "nat.fromInt") (app1 (op' "nat.toInt") bv0)) bv0) }
    .empty

  -- Defining axioms for nat.toInt / nat.fromInt (constructor-wise: they fire
  -- on `N0()`/`Npos(p)` or on a known sign, never forcing a constructor split).
  let axToIntN0 : Core.Decl := .ax
    { name := "nat_toInt_N0"
      e := eq' (app1 (op' "nat.toInt") (op' "N0")) (int' 0) }
    .empty
  let axToIntNpos : Core.Decl := .ax
    { name := "nat_toInt_Npos"
      e := .quant booleLoc .all "" (some posTy) bv0
             (eq' (app1 (op' "nat.toInt") (app1 (op' "Npos") bv0))
                  (app1 (op' "pos.toInt") bv0)) }
    .empty
  let axFromIntNonpos : Core.Decl := .ax
    { name := "nat_fromInt_nonpos"
      e := .quant booleLoc .all "" (some intTy) bv0
             (mkCoreApp Core.boolImpliesOp
               [ app2 (op' "Int.Le") bv0 (int' 0)
               , eq' (app1 (op' "nat.fromInt") bv0) (op' "N0") ]) }
    .empty
  let axFromIntPos : Core.Decl := .ax
    { name := "nat_fromInt_pos"
      e := .quant booleLoc .all "" (some intTy) bv0
             (mkCoreApp Core.boolImpliesOp
               [ app2 (op' "Int.Lt") (int' 0) bv0
               , eq' (app1 (op' "nat.fromInt") bv0)
                     (app1 (op' "Npos") (app1 (op' "pos.fromInt") bv0)) ]) }
    .empty

  -- Arithmetic operators (a : nat, b : nat)
  let a := fv' "a"; let b := fv' "b"
  let toIntA := app1 (op' "nat.toInt") a
  let toIntB := app1 (op' "nat.toInt") b
  let ab : List (Core.Expression.Ident × LMonoTy) := [(⟨"a", ()⟩, natTy), (⟨"b", ()⟩, natTy)]

  -- The operators are uninterpreted, one distribution axiom each:
  -- `nat.toInt(op(a,b)) == nat.toInt(a) <op> nat.toInt(b)`, guarded where the
  -- int result could be negative or the divisor zero.  As bodies they were
  -- `fromInt(toInt a <op> toInt b)` macros: a bridge round trip per arithmetic
  -- node, which E-matching does not find on large terms (Strata-Boole #14).
  -- `bvar 1` is the outer binder (a), `bvar 0` the inner (b).
  let bv1 : Core.Expression.Expr := .bvar booleLoc 1
  let tA := app1 (op' "nat.toInt") bv1
  let tB := app1 (op' "nat.toInt") bv0
  let distrib (nm op intOp : String) (guard : Option Core.Expression.Expr) : Core.Decl :=
    let body := eq' (app1 (op' "nat.toInt") (app2 (op' op) bv1 bv0)) (app2 (op' intOp) tA tB)
    let body := match guard with
      | some g => mkCoreApp Core.boolImpliesOp [g, body]
      | none => body
    .ax { name := nm, e := .quant booleLoc .all "" (some natTy) bv0 (.quant booleLoc .all "" (some natTy) bv0 body) }
        .empty
  let axAdd := distrib "nat_toInt_add" "nat.add" "Int.Add" none
  let axSub := distrib "nat_toInt_sub" "nat.sub" "Int.Sub" (some (app2 (op' "Int.Le") tB tA))
  let axMul := distrib "nat_toInt_mul" "nat.mul" "Int.Mul" none
  let axDiv := distrib "nat_toInt_div" "nat.div" "Int.Div" (some (app2 (op' "Int.Lt") (int' 0) tB))
  let axMod := distrib "nat_toInt_mod" "nat.mod" "Int.Mod" (some (app2 (op' "Int.Lt") (int' 0) tB))

  [ .type (.data [posDecl]) .empty
  , .type (.data [natDecl]) .empty
  , posToInt, natToInt, posFromInt, natFromInt
  , axToIntN0, axToIntNpos, axFromIntNonpos, axFromIntPos
  , axNonneg, axFromIntToInt, axToIntFromInt
  , mkFuncNoBody "nat.add" ab natTy
  , mkFuncNoBody "nat.sub" ab natTy [⟨app2 (op' "Int.Le") toIntB toIntA, booleLoc⟩]
  , mkFuncNoBody "nat.mul" ab natTy
  , mkFuncNoBody "nat.div" ab natTy
  , mkFuncNoBody "nat.mod" ab natTy
  , axAdd, axSub, axMul, axDiv, axMod
  , mkFunc    "nat.lt"  ab boolTy (app2 (op' "Int.Lt") toIntA toIntB)
  , mkFunc    "nat.le"  ab boolTy (app2 (op' "Int.Le") toIntA toIntB)
  , mkFunc    "nat.gt"  ab boolTy (app2 (op' "Int.Gt") toIntA toIntB)
  , mkFunc    "nat.ge"  ab boolTy (app2 (op' "Int.Ge") toIntA toIntB)
  ]

private def pairCorePreamble : List Core.Decl :=
  let a : LMonoTy := .ftvar "a"
  let b : LMonoTy := .ftvar "b"
  let decl : LDatatype Unit :=
    { name := "pair",
      typeArgs := ["a", "b"],
      constrs := [{ name := ⟨"Mkpair", ()⟩,
                    args := [(⟨"fst", ()⟩, a), (⟨"snd", ()⟩, b)],
                    testerName := "pair..isMkpair" }],
      constrs_ne := by simp }
  [.type (.data [decl]) .empty]

private def pairOpNames : List String :=
  [ "Mkpair", "pair..isMkpair", "pair..fst", "pair..snd"]



private def optionCorePreamble : List Core.Decl :=
  let T : LMonoTy := .ftvar "T"
  let op' (n : String) : Core.Expression.Expr := .op booleLoc ⟨n, ()⟩ none
  let fvar' (n : String) : Core.Expression.Expr := .fvar booleLoc ⟨n, ()⟩ none
  let getFunc : Core.Decl := .func {
    name := ⟨"option.get", ()⟩,
    typeArgs := ["T"],
    inputs := [(⟨"o", ()⟩, (.tcons "option" [T]))],
    output := T,
    body := some (.app booleLoc (op' "option..val") (fvar' "o")),
    attr := #[],
    axioms := [],
    preconditions := [⟨.app booleLoc (op' "option..isSome") (fvar' "o"), booleLoc⟩],
    measure := none
  } .empty

  let getOrElseFunc : Core.Decl := .func {
    name := ⟨"option.getOrElse", ()⟩,
    typeArgs := ["T"],
    inputs := [(⟨"o", ()⟩, (.tcons "option" [T])), (⟨"default", ()⟩, T)],
    output := T,
    body := some (.ite booleLoc (.app booleLoc (op' "option..isSome") (fvar' "o"))
      (.app booleLoc (op' "option..val") (fvar' "o")) (fvar' "default")),
    attr := #[], axioms := [], preconditions := [], measure := none
  } .empty

  let decl : LDatatype Unit := {
    name := "option",
    typeArgs := ["T"],
    constrs := [{
      name := ⟨"none", ()⟩,
      args := [],
      testerName := "option..isNone"
    },
    {
      name := ⟨"some", ()⟩,
      args := [(⟨"val", () ⟩, T)],
      testerName := "option..isSome"
    }],
    constrs_ne := by simp
  }

  [.type (.data [decl]) .empty, getFunc, getOrElseFunc]

private def optionOpNames : List String :=
  [ "some", "none", "option..isSome", "option..isNone", "option..val"]


-- Returns true if `ty` mentions a sort with name `name` (including nested)
mutual
private def lMonoTyHasDt (name : String) : Lambda.LMonoTy → Bool
  | .tcons n args => n == name || lMonoTyHasDtList name args
  | _ => false

private def lMonoTyHasDtList (name : String) : List Lambda.LMonoTy → Bool
  | [] => false
  | t :: ts => lMonoTyHasDt name t || lMonoTyHasDtList name ts
end

-- Returns true if `expr` contains any operator call in `ops` of the type checked in `tyTest`.
-- Used to catch datatype usage in spec (requires/ensures) expressions and function bodies
private def lExprUsesDt (tyTest : Lambda.LMonoTy → Bool) (ops : List String) : Core.Expression.Expr → Bool
  | .op _ id ty           => ops.contains id.name || ty.any tyTest
  | .app _ f x           => lExprUsesDt tyTest ops f || lExprUsesDt tyTest ops x
  | .ite _ c t e         => lExprUsesDt tyTest ops c || lExprUsesDt tyTest ops t || lExprUsesDt tyTest ops e
  | .eq _ a b            => lExprUsesDt tyTest ops a || lExprUsesDt tyTest ops b
  | .abs _ _ ty body      => lExprUsesDt tyTest ops body || ty.any tyTest
  | .quant _ _ _ ty tr b  => lExprUsesDt tyTest ops tr || lExprUsesDt tyTest ops b || ty.any tyTest
  | _                    => false

-- Recursively scan a statement list for local variable declarations for the datatype with a tester function.
-- This catches `var z : datatype := ...` inside procedure bodies that wouldn't appear
-- in the procedure's header input/output types.
mutual
private def stmtUsesDt (tyTest : Lambda.LMonoTy → Bool) (ops : List String) : Core.Statement → Bool
    | .cmd (.cmd (.init _ ty (.det e) _))  => (match ty with | .forAll _ ty => tyTest ty) || lExprUsesDt tyTest ops e
    | .cmd (.cmd (.init _ ty .nondet _))  => match ty with | .forAll _ ty => tyTest ty
    | .cmd (.cmd (.assert _ b _))     => lExprUsesDt tyTest ops b
    | .cmd (.cmd (.assume _ b _))     => lExprUsesDt tyTest ops b
    | .cmd (.cmd (.cover _ b _))      => lExprUsesDt tyTest ops b
    | .cmd (.cmd (.set _ (.det e) _)) => lExprUsesDt tyTest ops e
    | .block _ inner _                => stmtUsesDtList tyTest ops inner
    | .ite (.det c) thenb elseb _     =>
        lExprUsesDt tyTest ops c || stmtUsesDtList tyTest ops thenb  || stmtUsesDtList tyTest ops elseb
    | .ite .nondet thenb elseb _      =>
      stmtUsesDtList tyTest ops thenb  || stmtUsesDtList tyTest ops elseb
    | .loop (.det g) meas invs body _ =>
        lExprUsesDt tyTest ops g
        || meas.any (lExprUsesDt tyTest ops)
        || invs.any (fun (_, e) => lExprUsesDt tyTest ops e)
        || stmtUsesDtList tyTest ops body
    | .loop .nondet _ invs body _     =>
        invs.any (fun (_, e) => lExprUsesDt tyTest ops e) || stmtUsesDtList tyTest ops body
    | _                               => false

private def stmtUsesDtList (tyTest : Lambda.LMonoTy → Bool) (ops : List String) : List Core.Statement → Bool
  | [] => false
  | st :: sts => stmtUsesDt tyTest ops st || stmtUsesDtList tyTest ops sts

end

-- Returns true if any function, procedure, or datatype in `cp` references the datatype checked in `tyTest`.
-- Scans: input/output types, local variable types (body), spec expressions
-- (requires/ensures), and function body expressions — so `ensures nat.toInt(n) >= 0`
-- on any procedure in `ops` correctly triggers natLibrary injection.
private def coreProgUsesDt (cp : Core.Program) (tyTest : Lambda.LMonoTy → Bool) (ops : List String): Bool :=
  cp.decls.any fun decl => match decl with
  | .func f _ => f.inputs.values.any tyTest
              || tyTest f.output
              || f.body.any (lExprUsesDt tyTest ops)
  | .recFuncBlock fs _ => fs.any fun f =>
              f.inputs.values.any tyTest
              || tyTest f.output
              || f.body.any (lExprUsesDt tyTest ops)
  | .proc p _ => p.header.inputs.values.any tyTest
              || p.header.outputs.values.any tyTest
              || (match p.body with
                  | .structured ss _ => ss.any (stmtUsesDt tyTest ops)
                  | .cfg _ _ | .abstract => false)
              || p.spec.preconditions.values.any  (fun c => (lExprUsesDt tyTest ops) c.expr)
              || p.spec.postconditions.values.any (fun c => (lExprUsesDt tyTest ops) c.expr)
  | .type (.data block) _ => block.any fun dt => dt.constrs.any fun c => c.args.any fun(_, ty) => tyTest ty
  | _ => false

private def natOpNames : List String := [
  "nat.toInt", "nat.fromInt",
  "nat.add", "nat.sub", "nat.mul", "nat.div", "nat.mod",
  "nat.lt", "nat.le", "nat.gt", "nat.ge",
  "pos.toInt", "pos.fromInt"
]
-- Returns true if `ty` mentions the `nat` or `pos` sort anywhere (including nested).
private def lMonoTyHasNatOrPos : Lambda.LMonoTy → Bool
  | .tcons "nat" _ | .tcons "pos" _ => true
  | .tcons _ args => args.attach.any fun ⟨a, _⟩ => lMonoTyHasNatOrPos a
  | _ => false

-- Returns true if any function, procedure, or datatype in `cp` references nat/pos.
-- Scans: input/output types, local variable types (body), spec expressions
-- (requires/ensures), and function body expressions — so `ensures nat.toInt(n) >= 0`
-- on an int-typed procedure correctly triggers natLibrary injection.
private def coreProgUsesNatOrPos (cp : Core.Program) : Bool :=
  coreProgUsesDt cp lMonoTyHasNatOrPos natOpNames

/-- Prepend the binary nat, pair and option libraries to a Core program that uses grammar-level `nat`/`pos`/`pair`/`option`.
    Skipped when the user declared `nat`/`pos`/`pair`/`option` themselves (the global context takes
    precedence) and when the program does not mention them, so unrelated programs get no
    quantified axioms. `typeCheck`, `verify` and the `gen_smt_vcs_boole` path all go through
    this, so they see the same program. -/
def withDtPreambles (gctx : StrataDDM.GlobalContext) (cp : Core.Program) : Core.Program :=
  let hasUserNatDecl := (gctx.findIndex? "nat").isSome || (gctx.findIndex? "pos").isSome
  let cp := if hasUserNatDecl || !coreProgUsesNatOrPos cp then cp
  else { cp with decls := natCorePreamble ++ cp.decls }

  let usesPair := coreProgUsesDt cp (lMonoTyHasDt "pair") pairOpNames
  let hasUserPairDecl := (gctx.findIndex? "pair").isSome
  let cp := if hasUserPairDecl || !usesPair then cp
  else { cp with decls := pairCorePreamble ++ cp.decls }

  let usesOption := coreProgUsesDt cp (lMonoTyHasDt "option") optionOpNames
  let hasUserOptionDecl := (gctx.findIndex? "option").isSome
  if hasUserOptionDecl || !usesOption then cp
  else { cp with decls := optionCorePreamble ++ cp.decls }

def typeCheck (p : StrataDDM.Program) (options : Core.VerifyOptions := .default) : Except Message Core.Program := do
  let prog ← getProgram p
  let coreProg ← toCoreProgram prog p.globalContext
  Core.typeCheck options (withDtPreambles p.globalContext coreProg)

-- ── Validate-Candidate: pure-Lean nat arithmetic ─────────────────────────────
-- When the incremental SMT solver returns `unknown (some m)` for a nat-using
-- obligation, we attempt to evaluate the obligation expression against the
-- candidate model using pure-Lean arithmetic.  If the expression evaluates to a
-- concrete Boolean the model is self-consistent, so `unknown (some m)` is
-- promoted to `.sat m` (a genuine counterexample or satisfying assignment).

private inductive LeanPos where | xH | xO (p : LeanPos) | xI (p : LeanPos)
  deriving Inhabited
private inductive LeanNat where | N0 | Npos (p : LeanPos)
  deriving Inhabited

private def posToInt : LeanPos → Int
  | .xH   => 1
  | .xO p => 2 * posToInt p
  | .xI p => 2 * posToInt p + 1

private def natToInt : LeanNat → Int
  | .N0     => 0
  | .Npos p => posToInt p

private partial def posFromInt (x : Int) : LeanPos :=
  if x <= 1 then .xH
  else if x % 2 == 0 then .xO (posFromInt (x / 2))
  else .xI (posFromInt (x / 2))

private def natFromInt (x : Int) : LeanNat :=
  if x <= 0 then .N0 else .Npos (posFromInt x)

-- Parse SMT constructor terms → LeanPos/LeanNat.
-- cvc5 may emit datatype constructors as `datatype_op .constructor` or as
-- `Op.Core.uf` depending on how the SMT-response DDM serialises the model.
private partial def termToLeanPos : Strata.SMT.Term → Option LeanPos
  | .app (.datatype_op .constructor "xH") [] _  => some .xH
  | .app (.datatype_op .constructor "xO") [a] _ => (termToLeanPos a).map .xO
  | .app (.datatype_op .constructor "xI") [a] _ => (termToLeanPos a).map .xI
  | .app (.core (.uf uf)) [] _ =>
      if uf.id == "xH" then some .xH else none
  | .app (.core (.uf uf)) [a] _ =>
      if uf.id == "xO" then (termToLeanPos a).map .xO
      else if uf.id == "xI" then (termToLeanPos a).map .xI
      else none
  | _ => none

private def termToLeanNat : Strata.SMT.Term → Option LeanNat
  | .app (.datatype_op .constructor "N0") [] _    => some .N0
  | .app (.datatype_op .constructor "Npos") [a] _ => (termToLeanPos a).map .Npos
  | .app (.core (.uf uf)) [] _  => if uf.id == "N0" then some .N0 else none
  | .app (.core (.uf uf)) [a] _ =>
      if uf.id == "Npos" then (termToLeanPos a).map .Npos else none
  | _ => none

-- Decode LExpr constructor terms for pos/nat → LeanPos/LeanNat.
-- smtTermToLExpr represents zero-arg constructors as .op or .fvar (depending on
-- whether the name was in the constructor set), and n-arg constructors as nested
-- .app of .op/.fvar.  We match both forms to be robust.
private partial def lExprToLeanPos : LExpr Core.CoreLParams.mono → Option LeanPos
  | .op _ id _    => if id.name == "xH" then some .xH else none
  | .fvar _ id _  => if id.name == "xH" then some .xH else none
  | .app _ fn arg =>
      let name : Option String := match fn with
        | .op _ id _   => some id.name
        | .fvar _ id _ => some id.name
        | _            => none
      match name with
      | some "xO" => (lExprToLeanPos arg).map .xO
      | some "xI" => (lExprToLeanPos arg).map .xI
      | _         => none
  | _ => none

private def lExprToLeanNat : LExpr Core.CoreLParams.mono → Option LeanNat
  | .op _ id _    => if id.name == "N0" then some .N0 else none
  | .fvar _ id _  => if id.name == "N0" then some .N0 else none
  | .app _ fn arg =>
      let name : Option String := match fn with
        | .op _ id _   => some id.name
        | .fvar _ id _ => some id.name
        | _            => none
      match name with
      | some "Npos" => (lExprToLeanPos arg).map .Npos
      | _           => none
  | _ => none

-- VPartial stores the operator name + first arg for curried binary application.
-- This avoids the non-positive occurrence that would arise from VFn : (EvalVal → ...) → EvalVal.
private inductive EvalVal where
  | VBool    : Bool    → EvalVal
  | VInt     : Int     → EvalVal
  | VNat     : LeanNat → EvalVal
  | VPos     : LeanPos → EvalVal
  | VPartial : String  → EvalVal → EvalVal

-- Build an evaluation environment from a raw SMT model.
-- Integer and boolean primitives are kept; nat/pos constructor terms are parsed.
private def buildEvalModel
    (m : Imperative.SMT.Model Core.Expression.Ident) : Std.HashMap String EvalVal :=
  m.foldl (fun acc (id, term) =>
    let v : Option EvalVal :=
      match term with
      | .prim (.int n)  => some (EvalVal.VInt n)
      | .prim (.bool b) => some (EvalVal.VBool b)
      | _ => (termToLeanNat term).map EvalVal.VNat <|>
             (termToLeanPos term).map EvalVal.VPos
    match v with
    | some v => acc.insert id.name v
    | none   => acc)
  {}

private def evalUnaryOp (name : String) (v : EvalVal) : Option EvalVal :=
  match name, v with
  | "nat.toInt",   EvalVal.VNat n  => some (EvalVal.VInt (natToInt n))
  | "pos.toInt",   EvalVal.VPos p  => some (EvalVal.VInt (posToInt p))
  | "nat.fromInt", EvalVal.VInt x  => some (EvalVal.VNat (natFromInt x))
  | "pos.fromInt", EvalVal.VInt x  => some (EvalVal.VPos (posFromInt x))
  | "Int.Neg",     EvalVal.VInt n  => some (EvalVal.VInt (-n))
  | "Bool.Not",    EvalVal.VBool b => some (EvalVal.VBool (!b))
  | _, _                           => none

private def evalBinaryOp (name : String) (v1 v2 : EvalVal) : Option EvalVal :=
  match name, v1, v2 with
  | "Int.Le",       EvalVal.VInt i,  EvalVal.VInt j  => some (EvalVal.VBool (i <= j))
  | "Int.Lt",       EvalVal.VInt i,  EvalVal.VInt j  => some (EvalVal.VBool (i < j))
  | "Int.Ge",       EvalVal.VInt i,  EvalVal.VInt j  => some (EvalVal.VBool (i >= j))
  | "Int.Gt",       EvalVal.VInt i,  EvalVal.VInt j  => some (EvalVal.VBool (i > j))
  | "Int.Add",      EvalVal.VInt i,  EvalVal.VInt j  => some (EvalVal.VInt (i + j))
  | "Int.Sub",      EvalVal.VInt i,  EvalVal.VInt j  => some (EvalVal.VInt (i - j))
  | "Int.Mul",      EvalVal.VInt i,  EvalVal.VInt j  => some (EvalVal.VInt (i * j))
  | "Int.Div",      EvalVal.VInt i,  EvalVal.VInt j  =>
      if j == 0 then none else some (EvalVal.VInt (i / j))
  | "Int.Mod",      EvalVal.VInt i,  EvalVal.VInt j  =>
      if j == 0 then none else some (EvalVal.VInt (i % j))
  | "Bool.And",     EvalVal.VBool x, EvalVal.VBool y => some (EvalVal.VBool (x && y))
  | "Bool.Or",      EvalVal.VBool x, EvalVal.VBool y => some (EvalVal.VBool (x || y))
  | "Bool.Implies", EvalVal.VBool x, EvalVal.VBool y => some (EvalVal.VBool (!x || y))
  | "Bool.Equiv",   EvalVal.VBool x, EvalVal.VBool y => some (EvalVal.VBool (x == y))
  | "nat.lt",       EvalVal.VNat x,  EvalVal.VNat y  => some (EvalVal.VBool (natToInt x < natToInt y))
  | "nat.le",       EvalVal.VNat x,  EvalVal.VNat y  => some (EvalVal.VBool (natToInt x <= natToInt y))
  | "nat.gt",       EvalVal.VNat x,  EvalVal.VNat y  => some (EvalVal.VBool (natToInt x > natToInt y))
  | "nat.ge",       EvalVal.VNat x,  EvalVal.VNat y  => some (EvalVal.VBool (natToInt x >= natToInt y))
  | "nat.add",      EvalVal.VNat x,  EvalVal.VNat y  =>
      some (EvalVal.VNat (natFromInt (natToInt x + natToInt y)))
  | "nat.sub",      EvalVal.VNat x,  EvalVal.VNat y  =>
      -- Guard the precondition: nat.sub requires toInt(b) <= toInt(a).
      -- A broken candidate violating this returns none so validation rejects it.
      if natToInt y <= natToInt x
      then some (EvalVal.VNat (natFromInt (natToInt x - natToInt y)))
      else none
  | "nat.mul",      EvalVal.VNat x,  EvalVal.VNat y  =>
      some (EvalVal.VNat (natFromInt (natToInt x * natToInt y)))
  | "nat.div",      EvalVal.VNat x,  EvalVal.VNat y  =>
      if natToInt y == 0 then none
      else some (EvalVal.VNat (natFromInt (natToInt x / natToInt y)))
  | "nat.mod",      EvalVal.VNat x,  EvalVal.VNat y  =>
      if natToInt y == 0 then none
      else some (EvalVal.VNat (natFromInt (natToInt x % natToInt y)))
  | _, _, _                                           => none

-- Collect ANF let-bindings (varDecl entries with deterministic bodies) from the
-- path conditions. These define ANF intermediates like $__anf.2 in terms of
-- earlier variables, and are needed to evaluate an ANF obligation expression.
private def buildDefMap
    (assumptions : Imperative.PathConditions Core.Expression)
    : Std.HashMap String Core.Expression.Expr :=
  assumptions.foldl (fun acc path =>
    path.foldl (fun acc entry =>
      match entry with
      | .varDecl name _ (.det body) => acc.insert name.name body
      | _ => acc)
    acc)
  {}

-- Evaluate a Core expression against a concrete model plus an ANF definition map.
-- Returns `none` when evaluation is incomplete (unsupported node types,
-- quantifiers, or unknown operators).
-- Free variables are looked up first in `model`, then expanded from `defMap`
-- (which contains ANF let-bindings like $__anf.2 = nat.toInt(a@1) < nat.toInt(b@1)).
-- Operators are curried: `.app (.op name) arg` covers unary; for binary the
-- first .app produces VPartial which the outer .app consumes.
private partial def evalExpr
    (model  : Std.HashMap String EvalVal)
    (defMap : Std.HashMap String Core.Expression.Expr)
    : Core.Expression.Expr → Option EvalVal
  | .intConst _ n  => some (EvalVal.VInt n)
  | .boolConst _ b => some (EvalVal.VBool b)
  | .fvar _ id _   =>
      model.get? id.name <|>
      -- Erase the key before recursing to break any circular definition (x ↦ fvar x).
      (defMap.get? id.name >>= fun body => evalExpr model (defMap.erase id.name) body)
  | .eq _ a b      => do
      let va ← evalExpr model defMap a
      let vb ← evalExpr model defMap b
      match va, vb with
      | EvalVal.VBool x, EvalVal.VBool y => some (EvalVal.VBool (x == y))
      | EvalVal.VInt  x, EvalVal.VInt  y => some (EvalVal.VBool (x == y))
      | EvalVal.VNat  x, EvalVal.VNat  y => some (EvalVal.VBool (natToInt x == natToInt y))
      | EvalVal.VPos  x, EvalVal.VPos  y => some (EvalVal.VBool (posToInt x == posToInt y))
      | _, _ => none  -- type mismatch (e.g. VPartial on one side): skip, don't falsify
  | .ite _ c t f   => do
      match ← evalExpr model defMap c with
      | EvalVal.VBool true  => evalExpr model defMap t
      | EvalVal.VBool false => evalExpr model defMap f
      | _                   => none
  | .app _ (.op _ op _) arg => do
      let varg ← evalExpr model defMap arg
      match evalUnaryOp op.name varg with
      | some v => some v
      | none   => some (EvalVal.VPartial op.name varg)
  | .app _ inner arg => do
      let vi   ← evalExpr model defMap inner
      let varg ← evalExpr model defMap arg
      match vi with
      | EvalVal.VPartial name v1 => evalBinaryOp name v1 varg
      | _                        => none
  | _ => none

-- Returns `true` when (1) the obligation evaluates to the value the query asks for and
-- (2) no ground path-condition assumption evaluates to `false`.
-- Condition (2) rejects broken candidates: partial assignments from a timed-out
-- solver where e.g. `toInt(a) = 73` is asserted but the candidate has `a = N0`.
-- Quantified assumptions (bridge axioms) can't be evaluated and are skipped.
private def validateNatModel
    (obligation : Imperative.ProofObligation Core.Expression) (holds : Bool)
    (m : Imperative.SMT.Model Core.Expression.Ident) : Bool :=
  let model  := buildEvalModel m
  let defMap := buildDefMap obligation.assumptions
  -- Require the obligation P (the assertion being checked) to evaluate to what the
  -- query asks: false for the validity query, which asserts NOT(P) looking for a
  -- counterexample, true for the satisfiability query (`holds`). Accepting the other
  -- value would promote a candidate that is no model of the query.
  let obligationOk := match evalExpr model defMap obligation.obligation with
    | some (EvalVal.VBool b) => b == holds
    | _ => false
  let groundAssumptionsHold := obligation.assumptions.all fun path =>
    path.all fun entry =>
      match entry with
      | .assumption _ expr _ =>
        -- Only reject when evaluation definitively returns false.
        -- `none` (quantified, unsupported) is treated as unknown → accept.
        match evalExpr model defMap expr with
        | some (EvalVal.VBool false) => false
        | _                          => true
      | _ => true
  obligationOk && groundAssumptionsHold

-- AbstractedPhase that promotes concrete-nat unknown candidates to counterexamples.
private def natCandidatePhase : Core.AbstractedPhase where
  name := "natCandidateValidation"
  getValidation := fun obligation => .modelToValidate fun holds m =>
    if validateNatModel obligation holds m then some m else none

open Lean.Parser in
def verify
    (smtsolver : String) (env : StrataDDM.Program)
    (ictx : InputContext := Inhabited.default)
    (proceduresToVerify : Option (List String) := none)
    (options : Core.VerifyOptions := .default)
    (tempDir : Option String := .none)
    : IO Core.VCResults := do
  let options := { options with solver := smtsolver }
  match getProgram env with
  | .error e =>
    throw <| IO.Error.userError (toString (e.format (some ictx.fileMap)))
  | .ok prog =>
    match toCoreProgram prog env.globalContext ictx.fileName with
    | .error e =>
      throw <| IO.Error.userError (toString (e.format (some ictx.fileMap)))
    | .ok cp =>
      -- Auto-inject the binary nat, pair and option libraries when grammar-level nat/pos types are used.
      let cp := withDtPreambles env.globalContext cp

      -- Wire the nat candidate-validation phase whenever nat/pos types are in use.
      -- Intentionally NOT conditioned on a user nat/pos declaration (unlike
      -- `withDtPreambles`): `prepend`-based programs put nat/pos into globalContext
      -- but still need candidate validation. natCandidatePhase is a no-op for
      -- opaque/non-algebraic nat since termToLeanPos/Nat won't parse those model entries.
      let usesGrammarNat := coreProgUsesNatOrPos cp
      let externalPhases : List Core.AbstractedPhase :=
        if usesGrammarNat then [natCandidatePhase] else []
      -- `Core.verify` takes the procedure filter through `VerifyOptions`; a
      -- filter passed to this function takes precedence over one in `options`.
      let options := { options with
        proceduresToVerify := proceduresToVerify <|> options.proceduresToVerify }
      let runner tempPath :=
        EIO.toIO (fun dm => IO.Error.userError (toString (dm.format (some ictx.fileMap))))
          (Core.verify cp tempPath options (externalPhases := externalPhases))
      -- Decode nat/pos constructor model values to integers for display.
      -- Replaces e.g. Npos(xO(xH)) with 2 in the counterexample model.
      let decodeEntry (id : Core.Expression.Ident)
                      (e  : LExpr Core.CoreLParams.mono) :=
        match lExprToLeanNat e with
        | some n => (id, LExpr.intConst booleLoc (natToInt n))
        | none   => match lExprToLeanPos e with
          | some p => (id, LExpr.intConst booleLoc (posToInt p))
          | none   => (id, e)
      let decodeModel (results : Core.VCResults) : Core.VCResults :=
        results.map fun r =>
          let model := r.lexprModel.map fun (id, e) => decodeEntry id e
          { r with lexprModel := model }
      let maybeDecodeModel := if usesGrammarNat then decodeModel else id
      match tempDir with
      | .none =>
        maybeDecodeModel <$> IO.FS.withTempDir runner
      | .some path =>
        IO.FS.createDirAll ⟨path⟩
        maybeDecodeModel <$> runner ⟨path⟩

end Strata.Boole
