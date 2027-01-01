/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.Verify

/-! # Reflection: a type-checked Core procedure as a Lean term

`boole_reflect` obtains the Core program by *running* `Strata.Boole.typeCheck` at elaboration
time. That result is a value in the elaborator's memory, not a term the kernel can compute
with: the lowering is built from `partial` definitions, so `typeCheck p` never reduces. To
state and prove anything about the program, each procedure is turned back into a closed term
made of constructors and literals (`ToExpr`) and bound to a definition
`<p>.<name>_ast : Core.Procedure`; the whole program is bound as well, as `<p>_ast`, since its functions, axioms
and type declarations give the procedure's names their meaning. On these definitions `rfl`,
`simp` and `decide` work by structural reduction.

Leaf types derive `ToExpr`. The types parametrised by `PureExpr` or `LExprParamsT` cannot be
derived (the parameter is a bundle of `Type`s, not a `Type`), so their instances are written
for the Core instantiation `Core.Expression`. -/

open Lean Meta
open Lambda Imperative

namespace Strata.Reflect

/-! ## Leaves -/

deriving instance ToExpr for Lambda.QuantifierKind
deriving instance ToExpr for Lambda.LMonoTy
deriving instance ToExpr for Lambda.LTy
deriving instance ToExpr for Lambda.LSort
deriving instance ToExpr for Strata.Str.Carrier

/-- A string as `StrOf.mk l rfl`: the kernel checks that `l` fits the carrier. -/
instance (c : Strata.Str.Carrier) : ToExpr (Strata.Str.StrOf c) where
  toExpr s := mkApp3 (mkConst ``Strata.Str.StrOf.mk) (toExpr c) (toExpr s.val)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  toTypeExpr := mkApp (mkConst ``Strata.Str.StrOf) (toExpr c)

deriving instance ToExpr for Lambda.LConst
deriving instance ToExpr for Lambda.Identifier
deriving instance ToExpr for Imperative.CheckAttr
deriving instance ToExpr for Imperative.EventKind
deriving instance ToExpr for Boundedness
deriving instance ToExpr for TypeConstructor
deriving instance ToExpr for Strata.SynthesizedOrigin
deriving instance ToExpr for Strata.Uri
deriving instance ToExpr for StrataDDM.SourceRange
deriving instance ToExpr for Strata.Provenance
deriving instance ToExpr for ExprSourceLoc

/-- `ListMap` is a definition, not an abbreviation, so the `List` instance is not found
through it. -/
instance {α β : Type} [ToExpr α] [ToExpr β] : ToExpr (ListMap α β) :=
  inferInstanceAs (ToExpr (List (α × β)))

deriving instance ToExpr for Core.Procedure.Header

/-! ## The Core instantiation

The implicit parameters every constructor takes, as terms. -/

/-- `Core.Expression : PureExpr`. -/
def pureExprE : Expr := mkConst ``Core.Expression
/-- `Core.Command`, the command type of Core statements. -/
def cmdE : Expr := mkConst ``Core.Command
/-- `Core.CoreLParams.mono : LExprParamsT`, the parameters of Core's `LExpr`. -/
def lparamsE : Expr := mkApp (mkConst ``Lambda.LExprParams.mono) (mkConst ``Core.CoreLParams)

/-- The source location of an expression. `Core.valueLoc`, the location every expression has
once its locations are erased, is written as that constant, which keeps the terms small. -/
def locE (m : Core.ExpressionMetadata) : Expr :=
  if m = Core.valueLoc then mkConst ``Core.valueLoc else toExpr m

/-- Core identifiers (`Lambda.Identifier Unit`). -/
def identE (x : Core.CoreIdent) : Expr := toExpr x

/-- The type of the locations a Core expression reads: identifiers. -/
def identTyE : Expr := mkApp (mkConst ``Lambda.Identifier) (mkConst ``Unit)

/-- Expressions. -/
def exprE : Core.Expression.Expr → Expr
  | .const m c => mkApp4 (mkConst ``LExpr.const) lparamsE identTyE (locE m) (toExpr c)
  | .op m o ty => mkApp5 (mkConst ``LExpr.op) lparamsE identTyE (locE m) (identE o) (toExpr ty)
  | .bvar m i => mkApp4 (mkConst ``LExpr.bvar) lparamsE identTyE (locE m) (toExpr i)
  | .read m x ty => mkApp5 (mkConst ``LExpr.read) lparamsE identTyE (locE m) (identE x) (toExpr ty)
  | .abs m n ty e => mkApp6 (mkConst ``LExpr.abs) lparamsE identTyE (locE m) (toExpr n) (toExpr ty) (exprE e)
  | .quant m k n ty tr e =>
    mkApp8 (mkConst ``LExpr.quant) lparamsE identTyE (locE m) (toExpr k) (toExpr n) (toExpr ty) (exprE tr)
      (exprE e)
  | .app m f a => mkApp5 (mkConst ``LExpr.app) lparamsE identTyE (locE m) (exprE f) (exprE a)
  | .ite m c t e => mkApp6 (mkConst ``LExpr.ite) lparamsE identTyE (locE m) (exprE c) (exprE t) (exprE e)
  | .eq m a b => mkApp5 (mkConst ``LExpr.eq) lparamsE identTyE (locE m) (exprE a) (exprE b)

instance : ToExpr Core.Expression.Expr where
  toExpr := exprE
  toTypeExpr := mkApp2 (mkConst ``Lambda.LExpr) lparamsE identTyE

instance : ToExpr (ExprOrNondet Core.Expression) where
  toExpr
    | .det e => mkApp2 (mkConst ``ExprOrNondet.det [Level.one]) pureExprE (toExpr e)
    | .nondet => mkApp (mkConst ``ExprOrNondet.nondet [Level.one]) pureExprE
  toTypeExpr := mkApp (mkConst ``ExprOrNondet [Level.one]) pureExprE

instance : ToExpr (MetaDataElem.Field Core.Expression) where
  toExpr
    | .var v => mkApp2 (mkConst ``MetaDataElem.Field.var [Level.one]) pureExprE (identE v)
    | .label l => mkApp2 (mkConst ``MetaDataElem.Field.label [Level.one]) pureExprE (toExpr l)
  toTypeExpr := mkApp (mkConst ``MetaDataElem.Field [Level.one]) pureExprE

instance : ToExpr (MetaDataElem.Value Core.Expression) where
  toExpr
    | .expr e => mkApp2 (mkConst ``MetaDataElem.Value.expr [Level.one]) pureExprE (toExpr e)
    | .msg s => mkApp2 (mkConst ``MetaDataElem.Value.msg [Level.one]) pureExprE (toExpr s)
    | .switch b => mkApp2 (mkConst ``MetaDataElem.Value.switch [Level.one]) pureExprE (toExpr b)
    | .provenance p => mkApp2 (mkConst ``MetaDataElem.Value.provenance [Level.one]) pureExprE (toExpr p)
    | .generatedBy ph => mkApp2 (mkConst ``MetaDataElem.Value.generatedBy [Level.one]) pureExprE (toExpr ph)
  toTypeExpr := mkApp (mkConst ``MetaDataElem.Value [Level.one]) pureExprE

instance : ToExpr (MetaDataElem Core.Expression) where
  toExpr e := mkApp3 (mkConst ``MetaDataElem.mk [Level.one]) pureExprE (toExpr e.fld) (toExpr e.value)
  toTypeExpr := mkApp (mkConst ``MetaDataElem [Level.one]) pureExprE

/-- Statement metadata. -/
def mdE (md : Imperative.MetaData Core.Expression) : Expr := toExpr md

instance : ToExpr (Cmd Core.Expression) where
  toExpr
    | .init x ty e md =>
      mkApp5 (mkConst ``Cmd.init [Level.one]) pureExprE (identE x) (toExpr ty) (toExpr e) (mdE md)
    | .set x e md => mkApp4 (mkConst ``Cmd.set [Level.one]) pureExprE (identE x) (toExpr e) (mdE md)
    | .event k l b md =>
      mkApp5 (mkConst ``Cmd.event [Level.one]) pureExprE (toExpr k) (toExpr l) (toExpr b) (mdE md)
  toTypeExpr := mkApp (mkConst ``Cmd [Level.one]) pureExprE

instance : ToExpr (CallArg Core.Expression) where
  toExpr
    | .inArg e => mkApp2 (mkConst ``CallArg.inArg [Level.one]) pureExprE (toExpr e)
    | .inoutArg x => mkApp2 (mkConst ``CallArg.inoutArg [Level.one]) pureExprE (identE x)
    | .outArg x => mkApp2 (mkConst ``CallArg.outArg [Level.one]) pureExprE (identE x)
  toTypeExpr := mkApp (mkConst ``CallArg [Level.one]) pureExprE

instance : ToExpr Core.Command where
  toExpr
    | .cmd c => mkApp2 (mkConst ``CmdExt.cmd [Level.one]) pureExprE (toExpr c)
    | .call n tys args md =>
      mkApp5 (mkConst ``CmdExt.call [Level.one]) pureExprE (toExpr n) (toExpr tys) (toExpr args) (mdE md)
  toTypeExpr := cmdE

mutual

/-- Statements. -/
partial def stmtE : Core.Statement → Expr
  | .cmd c => mkApp3 (mkConst ``Stmt.cmd [Level.one]) pureExprE cmdE (toExpr c)
  | .block l b md => mkApp5 (mkConst ``Stmt.block [Level.one]) pureExprE cmdE (toExpr l) (stmtsE b) (mdE md)
  | .ite c t e md =>
    mkApp6 (mkConst ``Stmt.ite [Level.one]) pureExprE cmdE (toExpr c) (stmtsE t) (stmtsE e) (mdE md)
  | .loop g m invs b md =>
    mkApp7 (mkConst ``Stmt.loop [Level.one]) pureExprE cmdE (toExpr g) (toExpr m) (toExpr invs) (stmtsE b)
      (mdE md)
  | .exit l md => mkApp4 (mkConst ``Stmt.exit [Level.one]) pureExprE cmdE (toExpr l) (mdE md)

/-- Statement lists, as `List Core.Statement` literals. -/
partial def stmtsE : List Core.Statement → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Core.Statement)
  | s :: ss => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Core.Statement) (stmtE s) (stmtsE ss)

end

instance : ToExpr Core.Statement where
  toExpr := stmtE
  toTypeExpr := mkConst ``Core.Statement

instance : ToExpr (Check Core.Expression) where
  toExpr c := mkApp4 (mkConst ``Check.mk [Level.one]) pureExprE (toExpr c.expr) (toExpr c.attr) (mdE c.md)
  toTypeExpr := mkApp (mkConst ``Check [Level.one]) pureExprE

instance : ToExpr (Spec Core.Expression) where
  toExpr s :=
    mkApp3 (mkConst ``Spec.mk [Level.one]) pureExprE (toExpr s.preconditions) (toExpr s.postconditions)
  toTypeExpr := mkApp (mkConst ``Spec [Level.one]) pureExprE

/-! ## Procedures -/

/-- A procedure body: structured, or absent. The lowering never produces a CFG. -/
def bodyE : Core.Procedure.Body → MetaM Expr
  | .structured ss opq =>
    pure (mkApp4 (mkConst ``Body.structured [Level.one]) pureExprE cmdE (stmtsE ss) (toExpr opq))
  | .cfg _ _ => throwError "boole_reflect: a procedure body given as a CFG cannot be reflected"
  | .abstract => pure (mkApp2 (mkConst ``Body.abstract [Level.one]) pureExprE cmdE)

/-- The procedure `p` as a closed term of type `Core.Procedure`. -/
def procedureE (p : Core.Procedure) : MetaM Expr := do
  let body ← bodyE p.body
  mkAppOptM ``Imperative.Procedure.mk
    #[pureExprE, cmdE, mkConst ``Core.Procedure.Header, none, none,
      toExpr p.header, toExpr p.spec, body]

/-- Add `name : Core.Procedure := p` to the environment. -/
def addProcedureAst (name : Name) (p : Core.Procedure) : MetaM Unit := do
  let value ← procedureE p
  let _ ← mkAuxDefinition name (mkConst ``Core.Procedure) value
  enableRealizationsForConst name

/-! ## Declarations and programs

Functions, axioms, lemmas and type declarations carry the meaning of the names a procedure
uses, so the whole program is reflected as well. -/

/-- The expression type as Core's declarations spell it. -/
instance : ToExpr (Lambda.LExpr Core.CoreLParams.mono (Lambda.Identifier Unit)) :=
  inferInstanceAs (ToExpr Core.Expression.Expr)

deriving instance ToExpr for Strata.DL.Util.SmtArrayOp
deriving instance ToExpr for Strata.DL.Util.FuncAttr
deriving instance ToExpr for Strata.DL.Util.FuncPrecondition
deriving instance ToExpr for Strata.DL.Util.Func
deriving instance ToExpr for Lambda.LConstr
deriving instance ToExpr for Core.TypeSynonym
deriving instance ToExpr for Core.Axiom
deriving instance ToExpr for Core.Lemma

/-- `LDatatype` carries the proof that it has a constructor; on a literal, `rfl` is that proof. -/
instance : ToExpr (Lambda.LDatatype Unit) where
  toExpr d :=
    mkApp5 (mkConst ``Lambda.LDatatype.mk) (mkConst ``Unit) (toExpr d.name) (toExpr d.typeArgs)
      (toExpr d.constrs) (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))
  toTypeExpr := mkApp (mkConst ``Lambda.LDatatype) (mkConst ``Unit)

instance : ToExpr Core.TypeDecl where
  toExpr
    | .con tc => mkApp (mkConst ``Core.TypeDecl.con) (toExpr tc)
    | .syn ts => mkApp (mkConst ``Core.TypeDecl.syn) (toExpr ts)
    | .data ds => mkApp (mkConst ``Core.TypeDecl.data) (toExpr ds)
  toTypeExpr := mkConst ``Core.TypeDecl

/-- A declaration; procedures go through `procedureE`. -/
def declE : Core.Decl → MetaM Expr
  | .type t md => pure (mkApp2 (mkConst ``Core.Decl.type) (toExpr t) (mdE md))
  | .ax a md => pure (mkApp2 (mkConst ``Core.Decl.ax) (toExpr a) (mdE md))
  | .lemma l md => pure (mkApp2 (mkConst ``Core.Decl.lemma) (toExpr l) (mdE md))
  | .distinct x es md =>
    pure (mkApp3 (mkConst ``Core.Decl.distinct) (identE x) (toExpr es) (mdE md))
  | .proc p md => return mkApp2 (mkConst ``Core.Decl.proc) (← procedureE p) (mdE md)
  | .func f md => pure (mkApp2 (mkConst ``Core.Decl.func) (toExpr f) (mdE md))
  | .recFuncBlock fs md => pure (mkApp2 (mkConst ``Core.Decl.recFuncBlock) (toExpr fs) (mdE md))

/-- The program `p` as a closed term of type `Core.Program`. -/
def programE (p : Core.Program) : MetaM Expr := do
  let ds ← p.decls.mapM declE
  return mkApp2 (mkConst ``Core.Program.mk) (← mkListLit (mkConst ``Core.Decl) ds)
    (toExpr p.usedIdentPrefixes)

/-- Add `name : Core.Program := p` to the environment. -/
def addProgramAst (name : Name) (p : Core.Program) : MetaM Unit := do
  let value ← programE p
  let _ ← mkAuxDefinition name (mkConst ``Core.Program) value
  enableRealizationsForConst name

end Strata.Reflect
