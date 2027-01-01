/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Lean.Elab.Command
import Strata.Languages.Core.DDMTransform.Translate
import Strata.Languages.Core.Verifier

/-! # Core programs as Lean terms

`core_reflect prog` takes a program `prog` written in Core syntax
(`def prog := #strata program Core; … #end`). At elaboration time it runs Strata's Core
translator and type checker on it, and defines `<name> : Core.Procedure` in the current
namespace for each procedure `<name>`. The value of that definition is the translated AST,
written out as a term, so that the procedure's statements and expressions are visible to
`rfl`, `simp` and the rules, which the result of `translateProgram` is not: the translation is
built from `partial` definitions and never reduces. The definition is reducible, so that
tactics see through the name without being told it.

The AST is the *type-checked* program, the one Core's verifier works on. Type checking also
annotates every variable and operator with its type, which the typing witnesses of the
denotational reading require.

Statement metadata is replaced by `MetaData.empty` and the source location of every expression
by `Core.valueLoc`: evaluation reads neither (`Core.Expression.eval_eraseLocs`). Type
declarations and CFG bodies are rejected.

The term is written out from a value computed by compiled code, and `core_reflect` does not
compare it with a second run of the translation, as `boole_reflect` does.

This file is not a `module`, so its elaborator needs no `meta` phase annotations. A file that
uses `core_reflect` imports it as an ordinary file. -/

namespace Strata.CoreReflect

open Lean Elab Command Meta

/-- Run Strata's Core translator and type checker, reporting their errors. -/
def translateCore (p : StrataDDM.Program) : Except String Core.Program :=
  let (prog, errs) := TransM.run Inhabited.default (translateProgram p)
  if errs.isEmpty then
    match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet } prog with
    | .ok prog => .ok prog
    | .error msg => .error s!"type checking failed: {msg}"
  else .error (String.intercalate "\n" errs.toList)

/-! ## Building terms -/

/-- The implicit arguments every AST constructor takes. -/
structure Ctx where
  /-- The `LExprParamsT` of `Core.Expression.Expr`. -/
  T : Lean.Expr
  /-- The type of the locations a Core expression reads. -/
  L : Lean.Expr
  /-- `Core.Expression`. -/
  P : Lean.Expr
  /-- `Core.Command`. -/
  C : Lean.Expr

def mkCtx : MetaM Ctx := do
  let P := mkConst ``Core.Expression
  let exprTy ← whnfR (mkApp (mkConst ``Imperative.PureExpr.Expr [Level.one]) P)
  let some (T, L) := exprTy.app2? ``Lambda.LExpr
    | throwError "core_reflect: unexpected shape of Core.Expression.Expr: {exprTy}"
  return { T, L, P, C := mkConst ``Core.Command }

def mkList (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc)
    (mkApp (mkConst ``List.nil [0]) ty)

def mkOption (ty : Lean.Expr) : Option Lean.Expr → Lean.Expr
  | none => mkApp (mkConst ``Option.none [0]) ty
  | some e => mkApp2 (mkConst ``Option.some [0]) ty e

def mkPair (α β a b : Lean.Expr) : Lean.Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) α β a b

def mkProd (α β : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Prod [0, 0]) α β

def unitE : Lean.Expr := mkConst ``Unit.unit
/-- The location every reflected expression gets. -/
def locE : Lean.Expr := mkConst ``Core.valueLoc
def stringTy : Lean.Expr := mkConst ``String
def monoTyTy : Lean.Expr := mkConst ``Lambda.LMonoTy
def identTy : Lean.Expr := mkApp (mkConst ``Lambda.Identifier) (mkConst ``Unit)

def identE (x : Lambda.Identifier Unit) : Lean.Expr :=
  mkApp3 (mkConst ``Lambda.Identifier.mk) (mkConst ``Unit) (toExpr x.name) unitE

partial def monoTyE : Lambda.LMonoTy → Lean.Expr
  | .ftvar n => mkApp (mkConst ``Lambda.LMonoTy.ftvar) (toExpr n)
  | .tcons n args =>
    mkApp2 (mkConst ``Lambda.LMonoTy.tcons) (toExpr n) (mkList monoTyTy (args.map monoTyE))
  | .bitvec n => mkApp (mkConst ``Lambda.LMonoTy.bitvec) (toExpr n)

def lTyTy : Lean.Expr := mkConst ``Lambda.LTy

def lTyE : Lambda.LTy → Lean.Expr
  | .forAll vs ty =>
    mkApp2 (mkConst ``Lambda.LTy.forAll) (mkList stringTy (vs.map toExpr)) (monoTyE ty)

partial def sortE : Lambda.LSort → Lean.Expr
  | .tcons n args =>
    mkApp2 (mkConst ``Lambda.LSort.tcons) (toExpr n) (mkList (mkConst ``Lambda.LSort) (args.map sortE))
  | .bitvec n => mkApp (mkConst ``Lambda.LSort.bitvec) (toExpr n)

def mkArray (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``List.toArray [0]) ty (mkList ty xs)

def carrierE : Strata.Str.Carrier → Lean.Expr
  | .bytes => mkConst ``Strata.Str.Carrier.bytes
  | .units => mkConst ``Strata.Str.Carrier.units
  | .units32 => mkConst ``Strata.Str.Carrier.units32
  | .codePoints => mkConst ``Strata.Str.Carrier.codePoints
  | .smt => mkConst ``Strata.Str.Carrier.smt

/-- A string constant as `StrOf.mk l rfl`: the kernel checks that `l` fits the carrier. -/
partial def constE : Lambda.LConst → Lean.Expr
  | .intConst i => mkApp (mkConst ``Lambda.LConst.intConst) (toExpr i)
  | .strConst c s =>
    mkApp2 (mkConst ``Lambda.LConst.strConst) (carrierE c)
      (mkApp3 (mkConst ``Strata.Str.StrOf.mk) (carrierE c) (toExpr s.val)
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
  | .rationalConst r =>
    mkApp (mkConst ``Lambda.LConst.rationalConst)
      (mkApp2 (mkConst ``Rat.divInt) (toExpr r.num) (toExpr (r.den : Int)))
  | .bitvecConst n b => mkApp2 (mkConst ``Lambda.LConst.bitvecConst) (toExpr n) (toExpr b)
  | .boolConst b => mkApp (mkConst ``Lambda.LConst.boolConst) (toExpr b)
  | .mapConst k v d es =>
    let cTy := mkConst ``Lambda.LConst
    mkApp4 (mkConst ``Lambda.LConst.mapConst) (sortE k) (sortE v) (constE d)
      (mkArray (mkProd cTy cTy) (es.toList.map fun (a, b) => mkPair cTy cTy (constE a) (constE b)))
  | .sequenceConst s es =>
    mkApp2 (mkConst ``Lambda.LConst.sequenceConst) (sortE s)
      (mkArray (mkConst ``Lambda.LConst) (es.toList.map constE))
  | .dataConst n argSorts sort args =>
    mkApp4 (mkConst ``Lambda.LConst.dataConst) (toExpr n)
      (mkList (mkConst ``Lambda.LSort) (argSorts.map sortE)) (sortE sort)
      (mkArray (mkConst ``Lambda.LConst) (args.toList.map constE))

def quantE : Lambda.QuantifierKind → Lean.Expr
  | .all => mkConst ``Lambda.QuantifierKind.all
  | .exist => mkConst ``Lambda.QuantifierKind.exist

def optTyE (ty : Option Lambda.LMonoTy) : Lean.Expr := mkOption monoTyTy (ty.map monoTyE)

partial def exprE (c : Ctx) : Core.Expression.Expr → Lean.Expr
  | .const _ k => mkApp4 (mkConst ``Lambda.LExpr.const) c.T c.L locE (constE k)
  | .op _ o ty => mkApp5 (mkConst ``Lambda.LExpr.op) c.T c.L locE (identE o) (optTyE ty)
  | .bvar _ i => mkApp4 (mkConst ``Lambda.LExpr.bvar) c.T c.L locE (toExpr i)
  | .read _ x ty => mkApp5 (mkConst ``Lambda.LExpr.read) c.T c.L locE (identE x) (optTyE ty)
  | .abs _ n ty e =>
    mkApp6 (mkConst ``Lambda.LExpr.abs) c.T c.L locE (toExpr n) (optTyE ty) (exprE c e)
  | .quant _ k n ty tr e =>
    mkAppN (mkConst ``Lambda.LExpr.quant)
      #[c.T, c.L, locE, quantE k, toExpr n, optTyE ty, exprE c tr, exprE c e]
  | .app _ f a => mkApp5 (mkConst ``Lambda.LExpr.app) c.T c.L locE (exprE c f) (exprE c a)
  | .ite _ x y z =>
    mkApp6 (mkConst ``Lambda.LExpr.ite) c.T c.L locE (exprE c x) (exprE c y) (exprE c z)
  | .eq _ a b => mkApp5 (mkConst ``Lambda.LExpr.eq) c.T c.L locE (exprE c a) (exprE c b)

def exprTy (c : Ctx) : Lean.Expr := mkApp (mkConst ``Imperative.PureExpr.Expr [Level.one]) c.P

def mdE (c : Ctx) : Lean.Expr := mkApp (mkConst ``Imperative.MetaData.empty [Level.one]) c.P

def eonE (c : Ctx) : Imperative.ExprOrNondet Core.Expression → Lean.Expr
  | .det e => mkApp2 (mkConst ``Imperative.ExprOrNondet.det [Level.one]) c.P (exprE c e)
  | .nondet => mkApp (mkConst ``Imperative.ExprOrNondet.nondet [Level.one]) c.P

def eventKindE : Imperative.EventKind → Lean.Expr
  | .assert => mkConst ``Imperative.EventKind.assert
  | .check => mkConst ``Imperative.EventKind.check
  | .assume => mkConst ``Imperative.EventKind.assume
  | .cover => mkConst ``Imperative.EventKind.cover

def cmdE (c : Ctx) : Imperative.Cmd Core.Expression → Lean.Expr
  | .init x ty e _ =>
    mkApp5 (mkConst ``Imperative.Cmd.init [Level.one]) c.P (identE x) (lTyE ty) (eonE c e) (mdE c)
  | .set x e _ => mkApp4 (mkConst ``Imperative.Cmd.set [Level.one]) c.P (identE x) (eonE c e) (mdE c)
  | .event k l e _ =>
    mkApp5 (mkConst ``Imperative.Cmd.event [Level.one]) c.P (eventKindE k) (toExpr l) (exprE c e) (mdE c)

def callArgE (c : Ctx) : Imperative.CallArg Core.Expression → Lean.Expr
  | .inArg e => mkApp2 (mkConst ``Imperative.CallArg.inArg [Level.one]) c.P (exprE c e)
  | .inoutArg x => mkApp2 (mkConst ``Imperative.CallArg.inoutArg [Level.one]) c.P (identE x)
  | .outArg x => mkApp2 (mkConst ``Imperative.CallArg.outArg [Level.one]) c.P (identE x)

def commandE (c : Ctx) : Core.Command → Lean.Expr
  | .cmd k => mkApp2 (mkConst ``Imperative.CmdExt.cmd [Level.one]) c.P (cmdE c k)
  | .call p tys args _ =>
    mkApp5 (mkConst ``Imperative.CmdExt.call [Level.one]) c.P (toExpr p)
      (mkOption (mkApp (mkConst ``List [Level.zero]) lTyTy) (tys.map fun ts => mkList lTyTy (ts.map lTyE)))
      (mkList (mkApp (mkConst ``Imperative.CallArg [Level.one]) c.P) (args.map (callArgE c))) (mdE c)

mutual
partial def stmtE (c : Ctx) : Core.Statement → Except String Lean.Expr
  | .cmd k => pure <| mkApp3 (mkConst ``Imperative.Stmt.cmd [Level.one]) c.P c.C (commandE c k)
  | .block l b _ => do
    pure <| mkApp5 (mkConst ``Imperative.Stmt.block [Level.one]) c.P c.C (toExpr l) (← stmtsE c b) (mdE c)
  | .ite g t f _ => do
    pure <| mkAppN (mkConst ``Imperative.Stmt.ite [Level.one])
      #[c.P, c.C, eonE c g, ← stmtsE c t, ← stmtsE c f, mdE c]
  | .loop g m invs b _ => do
    let invTy := mkProd stringTy (exprTy c)
    let invsE := mkList invTy (invs.map fun (l, e) => mkPair stringTy (exprTy c) (toExpr l) (exprE c e))
    pure <| mkAppN (mkConst ``Imperative.Stmt.loop [Level.one])
      #[c.P, c.C, eonE c g, mkOption (exprTy c) (m.map (exprE c)), invsE, ← stmtsE c b, mdE c]
  | .exit l _ => pure <| mkApp4 (mkConst ``Imperative.Stmt.exit [Level.one]) c.P c.C (toExpr l) (mdE c)

partial def stmtsE (c : Ctx) (ss : List Core.Statement) : Except String Lean.Expr := do
  return mkList (mkApp2 (mkConst ``Imperative.Stmt [Level.one]) c.P c.C) (← ss.mapM (stmtE c))
end

def checkE (c : Ctx) (ch : Imperative.Check Core.Expression) : Lean.Expr :=
  let attr := match ch.attr with
    | .Free => mkConst ``Imperative.CheckAttr.Free
    | .Default => mkConst ``Imperative.CheckAttr.Default
  mkApp4 (mkConst ``Imperative.Check.mk [Level.one]) c.P (exprE c ch.expr) attr (mdE c)

def specE (c : Ctx) (s : Imperative.Spec Core.Expression) : Lean.Expr :=
  let checkTy := mkApp (mkConst ``Imperative.Check [Level.one]) c.P
  let clauses (cs : ListMap String (Imperative.Check Core.Expression)) :=
    mkList (mkProd stringTy checkTy)
      (cs.toList.map fun (l, ch) => mkPair stringTy checkTy (toExpr l) (checkE c ch))
  mkApp3 (mkConst ``Imperative.Spec.mk [Level.one]) c.P (clauses s.preconditions) (clauses s.postconditions)

def sigE (sig : @Lambda.LMonoTySignature Unit) : Lean.Expr :=
  mkList (mkProd identTy monoTyTy)
    (sig.toList.map fun (x, ty) => mkPair identTy monoTyTy (identE x) (monoTyE ty))

def headerE (h : Core.Procedure.Header) : Lean.Expr :=
  mkApp5 (mkConst ``Core.Procedure.Header.mk) (identE h.name)
    (mkList stringTy (h.typeArgs.map toExpr)) (sigE h.inputs) (sigE h.outputs)
    (mkList stringTy (h.lemmas.map toExpr))

def procedureE (c : Ctx) (p : Core.Procedure) : MetaM Lean.Expr := do
  let body ← match p.body with
    | .structured ss opq =>
      match stmtsE c ss with
      | .ok e => pure (mkApp4 (mkConst ``Imperative.Body.structured [Level.one]) c.P c.C e (toExpr opq))
      | .error msg => throwError "core_reflect: procedure {p.header.name.name}: {msg}"
    | .cfg _ _ => throwError "core_reflect: procedure {p.header.name.name} has a CFG body"
    | .abstract => pure (mkApp2 (mkConst ``Imperative.Body.abstract [Level.one]) c.P c.C)
  mkAppM ``Imperative.Procedure.mk #[headerE p.header, specE c p.spec, body]

/-! ## The command -/

/-- Translate `prog`. The call is elaborated from syntax, so that `#strata`'s
`SourcedProgram` is coerced to the `Program` the translator expects. -/
unsafe def evalTranslateUnsafe (prog : Name) : TermElabM (Except String Core.Program) := do
  let ty := mkApp2 (mkConst ``Except [0, 0]) stringTy (mkConst ``Core.Program)
  let e ← Term.elabTermEnsuringType (← `(translateCore $(mkIdent prog))) ty
  Term.synthesizeSyntheticMVarsNoPostponing
  Meta.evalExpr (Except String Core.Program) ty (← instantiateMVars e)

@[implemented_by evalTranslateUnsafe]
opaque evalTranslate (prog : Name) : TermElabM (Except String Core.Program)

/-- `core_reflect prog` defines `<name> : Core.Procedure` in the current namespace for
each procedure `<name>` of the Core program `prog`, with the translated AST as its
value. -/
syntax (name := coreReflect) "core_reflect " ident : command

@[command_elab coreReflect] def elabCoreReflect : CommandElab := fun stx => do
  let prog ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let pgm ← match ← liftTermElabM (evalTranslate prog) with
    | .ok pgm => pure pgm
    | .error msg => throwError "core_reflect: {msg}"
  let ctx ← liftTermElabM mkCtx
  for d in pgm.decls do
    let .proc p _ := d | continue
    let value ← liftTermElabM (procedureE ctx p)
    let name := (← getCurrNamespace) ++ .mkSimple p.header.name.name
    liftTermElabM <| do
      let type := mkConst ``Core.Procedure
      check value
      unless ← isDefEq (← inferType value) type do
        throwError "core_reflect: the term for {name} does not have type Core.Procedure"
    liftCoreM <| addDecl <| .defnDecl {
      name, levelParams := [], type := mkConst ``Core.Procedure, value,
      hints := .abbrev, safety := .safe }
    liftCoreM <| setReducibilityStatus name .reducible
    logInfo m!"defined {name} : Core.Procedure"

end Strata.CoreReflect
