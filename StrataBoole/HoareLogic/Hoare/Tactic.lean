/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Lean.Elab.Tactic
import StrataBoole.HoareLogic.Hoare.Contract
import StrataBoole.HoareLogic.Hoare.Call
import StrataBoole.HoareLogic.Lift.Names

/-! # The tactics

* `hoare_wp` walks a statement list with the `wp`-form rules: for each statement the rule its
  constructor names, synthesizing every intermediate assertion by unification and discharging
  the structural side conditions (the declared names, the write set, `exitsCoveredByBlocks`) on
  the concrete AST. At a `while` it builds the invariant predicate from the program's
  `invariant` clauses and reads the body's write set (`hoare_loop`); the body is verified under
  its entry store. A rule that does not apply, and a statement without a rule, stop it with an
  error that names the statement.
* `hoare_contract` opens `Procedure.contractTriple`: the runtime factory `F` of the entry, the
  two blocks around the body, then `hoare_wp`, so that what is left is the implication from
  `entryPre` to the synthesized precondition, which contains the preservation and exit
  obligations of each loop at the loop's entry.
* `hoare_vcs` opens that implication, each step the one the shape of the condition asks: a
  statement of the run is introduced, a loop obligation (`hoare_open_loop`) and the condition
  of a call (`hoare_open_call`) are opened, a conjunction is split. Each verification condition
  becomes its own goal with the run's store facts as hypotheses; a variable the loop does not
  write is read through the agreement with the entry store.
* `hoare_lift` evaluates the stores and reads the conditions, leaving goals over `Int` and
  `Bool`. Its steps are repeated until none reads anything more, so their order does not decide
  what is read.

Typical use: `hoare_contract <;> hoare_vcs <;> hoare_lift <;> omega`.

The names in the goals come from the program: `hoare_typed` introduces each integer or Boolean
variable as an `Int` or a `Bool` named like the variable, `hoare_requires` and
`hoare_invariants` lift each clause into a hypothesis named after its label, and the goal tags
read `then.<label>`, `else.<label>`, `step.<label>` (an invariant preserved by the body) and
`exit.<label>` (a condition after a loop), as `StrataBoole/HoareLogic/Lift/Names.lean` defines
them. No two hypotheses made for the user have the same name, and none has the name of a
variable: a name that is taken is primed (`Naming`). The hypotheses the tactics keep for
themselves, such as the runtime factory and the store facts, are found by what they state
(`OwnHyp`), never by a name; a goal shows them as inaccessible. This file is not a `module`, so
its elaborators need no `meta` phase annotations. -/

namespace Strata.Hoare

open Lean Elab Tactic Meta Strata.Lift

/-! ## Reading the goal -/

/-- The statement list of a goal `Triple π params Pre ss Post factory`. -/
def tripleStmts : TacticM Expr := do
  let ty ← instantiateMVars (← getMainTarget)
  unless ty.isAppOfArity ``Core.Logic.Hoare.Triple 6 do
    throwError "hoare: not a triple{indentExpr ty}"
  return ty.getArg! 3

/-! ## The hypotheses of the tactics' own

A hypothesis the tactics keep for themselves is found by what it states, never by its name: the
runtime factory is the variable of type `Core.Expression.Factory`, the fact about it is the
equation with `p.factoryBeforeProcedure name`, the typed variables are a `typedVars`, and so on.
Where a goal has several of a kind, as the typed variables of nested loops, the last one is the
one in use. The names these hypotheses are introduced with carry a macro scope, so that a goal
shows them as inaccessible; nothing reads them. -/

/-- The last hypothesis of the context whose type satisfies `p`. -/
def lastHyp? (p : Expr → Bool) : MetaM (Option LocalDecl) := do
  let mut found := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if p (← instantiateMVars d.type).consumeMData then found := some d
  return found

/-- The kinds of hypothesis the tactics keep for themselves, each with what its type is. -/
inductive OwnHyp where
  /-- The runtime factory `F`. -/
  | factory
  /-- `F.factory = p.factoryBeforeProcedure name`. -/
  | factoryFact
  /-- The runtime factory is over `Core.Factory`. -/
  | overCore
  /-- The axioms declared before the procedure. -/
  | axioms
  /-- The store of the entry is well formed. -/
  | wellFormed
  /-- The `requires` clauses at the entry. -/
  | requires
  /-- The snapshots of the `inout` parameters. -/
  | oldInout
  /-- The outputs at the entry. -/
  | outputs
  /-- The typed variables of an entry or of a loop invariant. -/
  | typed
  /-- The clauses of a loop invariant. -/
  | invariants
  /-- The precondition of the entry, `entryPre p name proc F ρ`. -/
  | entry

/-- Whether a type is that of the hypothesis `kind`. -/
def OwnHyp.is (kind : OwnHyp) (ty : Expr) : Bool :=
  match kind with
  | .factory => ty.isAppOf ``Imperative.PureExpr.Factory || ty.isAppOf ``Lambda.ModeledFactory
  | .factoryFact =>
    match ty.eq? with
    | some (_, _, rhs) => rhs.isAppOfArity ``Core.Program.factoryBeforeProcedure 3
    | none => false
  | .overCore => ty.isAppOf ``Strata.Hoare.Eval.OverCore
  | .axioms => ty.isAppOf ``Core.Specification.AxiomsBeforeProcedureDecl
  | .wellFormed => ty.isAppOf ``Imperative.WellFormedStore
  | .requires => ty.isAppOf ``Core.Logic.Hoare.Procedure.preAsPredicate
  | .oldInout => ty.isAppOf ``Core.Logic.Hoare.Procedure.oldInoutAsPredicate
  | .outputs => ty.isAppOf ``Core.Logic.Hoare.Procedure.outputAsPredicate
  | .typed => ty.isAppOf ``Strata.Hoare.typedVars
  | .invariants => ty.isForall && (ty.find? (·.isAppOf ``Strata.Hoare.ClauseHolds)).isSome
  | .entry => ty.isAppOf ``Strata.Hoare.entryPre

/-- What a hypothesis of the tactics' own is called in an error. -/
def OwnHyp.describe : OwnHyp → String
  | .factory => "the runtime factory"
  | .factoryFact => "the fact about the runtime factory"
  | .overCore => "the fact that the runtime factory is over Core's"
  | .axioms => "the axioms of the entry"
  | .wellFormed => "the well-formedness of the entry store"
  | .requires => "the `requires` clauses of the entry"
  | .oldInout => "the snapshots of the `inout` parameters"
  | .outputs => "the outputs at the entry"
  | .typed => "the typed variables"
  | .invariants => "the clauses of the invariant"
  | .entry => "the precondition of the entry"

/-- The hypothesis `kind` of the main goal, if there is one. -/
def OwnHyp.find? (kind : OwnHyp) : TacticM (Option LocalDecl) :=
  withMainContext (lastHyp? kind.is)

/-- The hypothesis `kind` of the main goal. -/
def OwnHyp.find (kind : OwnHyp) : TacticM LocalDecl := do
  let some d ← kind.find?
    | throwError "hoare: {kind.describe} is not in the context; open the contract with \
        `hoare_contract` and the condition with `hoare_vcs`"
  return d

/-- An identifier for the hypothesis `kind` that no other hypothesis has, for a tactic script to
refer to it by: the hypothesis is renamed, and stays inaccessible. -/
def OwnHyp.ident (kind : OwnHyp) : TacticM Ident := do
  let d ← kind.find
  let name ← mkFreshUserName d.userName.eraseMacroScopes
  replaceMainGoal [← (← getMainGoal).rename d.fvarId name]
  return mkIdent name

/-- The type of the hypothesis `kind`. -/
def OwnHyp.type (kind : OwnHyp) : TacticM Expr := do
  return (← instantiateMVars (← kind.find).type).consumeMData

/-- The runtime factory of the entry: the variable `hoare_contract` introduces. -/
def runtimeFactory : TacticM Expr := do
  return (← OwnHyp.factory.find).toExpr

/-! ## The variables in scope

The invariant of a loop binds every variable the loop writes to a value of its type. A variable
an expression of the loop mentions carries its type there. For one the loop writes and no
expression of it mentions, the type is that of the variable's declaration, and which declaration
that is depends on where the loop stands: a name may be declared once per scope. So the walk
over the body (`hoare_wp`) carries the variables in scope with their types. -/

/-- The variables in scope with their types, the innermost declaration first. -/
abbrev TypeEnv := List (String × Expr)

/-- The monomorphic type a declaration `var x : ty` gives `x`. -/
def declaredType? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnf ty).getAppFnArgs with
  | (``Lambda.LTy.forAll, #[_, mono]) => return some mono
  | _ => return none

/-- The parameters of a procedure with their types: the scope its body starts in. -/
def paramTypes (proc : Expr) : TacticM TypeEnv := do
  let procStx ← Term.exprToSyntax proc
  let ins ← listElems (← Term.elabTerm (← `(($procStx).header.inputs.toList)) none)
  let outs ← listElems (← Term.elabTerm (← `(($procStx).header.outputs.toList)) none)
  (ins ++ outs).mapM fun e => do
    let (x, ty) ← pairElems e
    return (← identName x, ty)

/-! ## Loops

`while_wp_frame` takes the invariant as a predicate and the body's write set. `hoare_loop` reads
both off the loop statement in the goal: the invariant is `loopInv`, the program's `invariant`
clauses together with a typed binding for every variable the body writes and the loop does not
declare; the write set is what the body assigns, havocs or declares at any depth. A
variable outside the write set keeps its entry value through the loop, so the obligations after
and inside the loop know everything the entry knew about it. -/

/-- The free variables of an expression with their type annotations, after reduction. -/
partial def fvarsOf (e : Expr) : MetaM (List (Expr × Expr)) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Lambda.LExpr.const, _) | (``Lambda.LExpr.bvar, _) | (``Lambda.LExpr.op, _) => return []
  | (``Lambda.LExpr.read, #[_, _, _, x, ty]) =>
    let ty ← whnf ty
    match ty.getAppFnArgs with
    | (``Option.some, #[_, ty]) => return [(x, ty)]
    | _ => return []
  | (``Lambda.LExpr.app, #[_, _, _, f, a]) => return (← fvarsOf f) ++ (← fvarsOf a)
  | (``Lambda.LExpr.eq, #[_, _, _, a, b]) => return (← fvarsOf a) ++ (← fvarsOf b)
  | (``Lambda.LExpr.ite, #[_, _, _, c, t, f]) =>
    return (← fvarsOf c) ++ (← fvarsOf t) ++ (← fvarsOf f)
  | (``Lambda.LExpr.abs, #[_, _, _, _, _, b]) => fvarsOf b
  | (``Lambda.LExpr.quant, #[_, _, _, _, _, _, tr, b]) => return (← fvarsOf tr) ++ (← fvarsOf b)
  | _ => throwError "hoare: unexpected expression form{indentExpr e}"

/-- The variables a statement list mentions, with their annotations, and the names it
declares. -/
partial def stmtsVars (ss : Expr) : MetaM (List (Expr × Expr) × List String) := do
  let mut vars := []
  let mut decls := []
  for s in ← listElems ss do
    let s ← whnf s
    match s.getAppFnArgs with
    | (``Imperative.Stmt.cmd, #[_, _, c]) =>
      let c ← whnf c
      if let (``Imperative.CmdExt.cmd, #[_, c]) := c.getAppFnArgs then
        let c ← whnf c
        match c.getAppFnArgs with
        | (``Imperative.Cmd.set, #[_, _, e, _]) =>
          if let some e ← detExpr? e then vars := vars ++ (← fvarsOf e)
        | (``Imperative.Cmd.init, #[_, x, _, e, _]) =>
          decls := decls ++ [← identName x]
          if let some e ← detExpr? e then vars := vars ++ (← fvarsOf e)
        | (``Imperative.Cmd.event, #[_, _, _, e, _]) => vars := vars ++ (← fvarsOf e)
        | _ => pure ()
    | (``Imperative.Stmt.block, #[_, _, _, b, _]) =>
      let (v, d) ← stmtsVars b
      vars := vars ++ v
      decls := decls ++ d
    | (``Imperative.Stmt.ite, #[_, _, c, t, f, _]) =>
      if let some e ← detExpr? c then vars := vars ++ (← fvarsOf e)
      let (v₁, d₁) ← stmtsVars t
      let (v₂, d₂) ← stmtsVars f
      vars := vars ++ v₁ ++ v₂
      decls := decls ++ d₁ ++ d₂
    | (``Imperative.Stmt.loop, #[_, _, g, _, invs, b, _]) =>
      if let some e ← detExpr? g then vars := vars ++ (← fvarsOf e)
      for lc in ← listElems invs do
        let (_, e) ← pairElems lc
        vars := vars ++ (← fvarsOf e)
      let (v, d) ← stmtsVars b
      vars := vars ++ v
      decls := decls ++ d
    | _ => pure ()
  return (vars, decls)

/-- The names a statement list declares, `Block.definedVars ss true`, as a list literal. -/
def declaredNames (ss : Expr) : TacticM (List Expr) := do
  listElems (← mkAppM ``Imperative.Block.definedVars #[ss, mkConst ``true])

/-- A list of Core identifiers as a term. -/
def identListStx (xs : List Expr) : TacticM (TSyntax `term) := do
  let identTy ← Term.elabType (← `(Core.Expression.Ident))
  Term.exprToSyntax (← mkListLit identTy xs)

/-- The names a loop body may write: the variables it assigns or havocs, and the ones it
declares at any depth, each once. -/
def writtenNames (body : Expr) : TacticM (List Expr) := do
  let modified ← listElems (← mkAppM ``Imperative.Block.modifiedVars #[body])
  let declared ← listElems (← mkAppM ``Imperative.Block.definedVars #[body, mkConst ``false])
  let mut seen : List String := []
  let mut out : List Expr := []
  for x in modified ++ declared do
    let name ← identName x
    unless seen.contains name do
      seen := seen ++ [name]
      out := out ++ [x]
  return out

/-- The typed variables of a loop statement, as the list `loopInv` takes: the variables among
`written` that the loop does not declare, each once. The ones an expression of the loop mentions
come first, in order of first occurrence, at the type the expression gives them. A variable the
loop writes and no expression of it mentions, one it only assigns or receives from a call,
follows at the type of its declaration in scope (`env`). A variable the body does not write
needs no binding: the frame keeps its entry value. -/
def loopGamma (env : TypeEnv) (loop : Expr) (written : List Expr) : TacticM Expr := do
  let writtenNames ← written.mapM fun x => (identName x : MetaM String)
  let (vars, decls) ← stmtsVars (← mkListLit (← inferType loop) [loop])
  let identTy ← Term.elabType (← `(Core.Expression.Ident))
  let monoTy := mkConst ``Lambda.LMonoTy
  let mentioned ← vars.mapM fun (x, ty) => do
    return (x, (← identName x : String), some ty)
  let assigned ← written.mapM fun x => do
    return (x, (← identName x : String), (none : Option Expr))
  let mut seen : List String := []
  let mut elems : List Expr := []
  for (x, name, annotation) in mentioned ++ assigned do
    if seen.contains name || decls.contains name || !writtenNames.contains name then continue
    seen := seen ++ [name]
    let ty ← match annotation, env.lookup name with
      | some ty, _ => pure ty
      | none, some ty => pure ty
      | none, none => throwError "hoare: the loop writes `{name}`, and no declaration of \
          `{name}` is in scope"
    elems := elems ++ [mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) identTy monoTy x ty]
  mkListLit (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) identTy monoTy) elems

/-- The single statement of a goal `Triple π params Pre [s] Post`, reduced. -/
def singleStmt : TacticM Expr := do
  let [s] ← listElems (← tripleStmts) | throwError "hoare: not a single statement"
  whnf s

/-- Apply `while_wp_frame` to a goal `Triple π params Pre [while …] Post`, with the invariant
`loopInv F Γ inv`, the declared names and the write set read off the statement, and the types
of the variables in scope `env`. The body's triple is left for the driver, under its entry store
`σ₀`. -/
def loopRule (env : TypeEnv) : TacticM Unit := withMainContext do
  let s ← singleStmt
  let (``Imperative.Stmt.loop, #[_, _, g, _, invs, body, _]) := s.getAppFnArgs
    | throwError "hoare: not a loop"
  let nondet := (← whnf g).isAppOf ``Imperative.ExprOrNondet.nondet
  let D ← declaredNames body
  let M ← writtenNames body
  let Γ ← loopGamma env s M
  let I ← mkAppM ``Strata.Hoare.loopInv #[← runtimeFactory, Γ, invs]
  let IStx ← Term.exprToSyntax I
  let DStx ← identListStx D
  let MStx ← identListStx M
  if nondet then
    evalTactic (← `(tactic| (
      apply Strata.Hoare.while_nondet_wp_frame _ _ $IStx $DStx $MStx
      case hD => rfl
      case hDM => decide)))
  else
    evalTactic (← `(tactic| (
      apply Strata.Hoare.while_wp_frame _ _ $IStx $DStx $MStx
      case hD => rfl
      case hDM => decide)))

/-- Apply the block rule to a goal `Triple π params Pre [block …] Post`: `block_wp` when the
body declares nothing, `block_wp'` with the declared names otherwise. -/
def blockRule : TacticM Unit := withMainContext do
  let s ← singleStmt
  let (``Imperative.Stmt.block, #[_, _, _, body, _]) := s.getAppFnArgs
    | throwError "hoare: not a block"
  match ← declaredNames body with
  | [] => evalTactic (← `(tactic| (
      apply Strata.Hoare.block_wp _ _
      case hwf => (apply Imperative.Logic.Hoare.postWF_of_definedVars_nil; rfl))))
  | ds =>
    let D ← identListStx ds
    evalTactic (← `(tactic| (
      apply Strata.Hoare.block_wp' _ _ $D
      case hD => rfl)))

/-- Apply the `if` rule to a goal `Triple π params Pre [if …] Post`: `ite_wp` when neither
branch declares anything, `ite_wp'` with the declared names otherwise. -/
def iteRule : TacticM Unit := withMainContext do
  let s ← singleStmt
  let (``Imperative.Stmt.ite, #[_, _, c, tss, ess, _]) := s.getAppFnArgs
    | throwError "hoare: not an if"
  if (← whnf c).isAppOf ``Imperative.ExprOrNondet.nondet then
    let Dt ← identListStx (← declaredNames tss)
    let De ← identListStx (← declaredNames ess)
    evalTactic (← `(tactic| (
      apply Strata.Hoare.ite_nondet_wp' _ _ $Dt $De
      case hDt => rfl
      case hDe => rfl)))
    return
  match ← declaredNames tss, ← declaredNames ess with
  | [], [] => evalTactic (← `(tactic| (
      apply Strata.Hoare.ite_wp _ _
      case hwt => (apply Imperative.Logic.Hoare.postWF_of_definedVars_nil; rfl)
      case hwe => (apply Imperative.Logic.Hoare.postWF_of_definedVars_nil; rfl))))
  | dt, de =>
    let Dt ← identListStx dt
    let De ← identListStx de
    evalTactic (← `(tactic| (
      apply Strata.Hoare.ite_wp' _ _ $Dt $De
      case hDt => rfl
      case hDe => rfl)))

/-- Run `tac`. If it fails, fail with `msg` alone: the condition `tac` was to prove is one of a
rule, and `msg` says which. -/
elab "hoare_else " msg:str " => " tac:tacticSeq : tactic => do
  try Tactic.withoutRecover (evalTactic tac)
  catch _ => throwError "{msg.getString}"

/-- Apply the call rule to a goal `Triple π params Pre [call …] Post`. The callee is looked up
in the program, and the call's arguments and the callee's formals are computed here, so that the
precondition speaks of one value per argument. The callee must have no body and no `inout`
parameter. It may be declared before the caller or after it; no function and no datatype may be
declared between the two, and no axiom when the callee is the later one. Each of these is a
condition of the rule, proved once, and the one a call does not meet is the error. -/
def callRule : TacticM Unit := withMainContext do
  let s ← singleStmt
  let (``Imperative.Stmt.cmd, #[_, _, c]) := s.getAppFnArgs | throwError "hoare: not a call"
  let c ← whnf c
  let (``Imperative.CmdExt.call, #[_, name, _, args, _]) := c.getAppFnArgs
    | throwError "hoare: not a call"
  let ty ← instantiateMVars (← getMainTarget)
  let some proc := (← whnf (mkApp (ty.getArg! 0) name)).app2? ``Option.some |>.map (·.2)
    | throwError "hoare: the program has no procedure{indentExpr name}"
  let header ← mkAppM ``Imperative.Procedure.header #[proc]
  let factory := ty.getArg! 5
  let lit (e : Expr) : TacticM Term := do
    let elems ← listElems e
    let elemTy := (← whnf (← inferType e)).getArg! 0
    Term.exprToSyntax (← mkListLit elemTy elems)
  let ins ← lit (← mkAppM ``Core.CallArg.getInputExprs #[args])
  let outArgs ← lit (← mkAppM ``Imperative.CallArg.getOutArgs #[args])
  let lhs ← lit (← mkAppM ``Imperative.CallArg.getLhs #[args])
  let inF ← lit (← mkAppM ``ListMap.keys #[← mkAppM ``Core.Procedure.Header.inputs #[header]])
  let outOnlyF ← lit (← mkAppOptM ``Imperative.Calls.outputOnlyParams
    #[mkConst ``Core.Expression, none, none, none, header])
  let outF ← lit (← mkAppM ``ListMap.keys #[← mkAppM ``Core.Procedure.Header.outputs #[header]])
  let procStx ← Term.exprToSyntax proc
  evalTactic (← `(tactic| (
    apply Strata.Hoare.call_wp_args (proc := $procStx) (ins := $ins) (outArgs := $outArgs)
      (lhs := $lhs) (inF := $inF) (outOnlyF := $outOnlyF) (outF := $outF)
    case hproc => rfl
    case hbody =>
      hoare_else "hoare: the callee has a body; only a call of a procedure without a body is \
        supported" => rfl
    case hinout =>
      hoare_else "hoare: the callee has an `inout` parameter; this is not supported yet" =>
        first | rfl | decide
    case hinout' => first | rfl | decide
    case hmono => first | rfl | decide
    case hins => rfl
    case houtArgs => rfl
    case hlhs => rfl
    case hinF => rfl
    case hoo => rfl
    case houtF => rfl
    case hfactory =>
      hoare_else "hoare: a function or a datatype is declared between the callee and the \
        caller" => (refine Strata.Hoare.factoryBeforeProcedure_eq_of_visible ?_; decide))))
  -- The axioms the callee sees are asked where the call's condition is opened (`hoare_vcs`).
  -- That they follow from the caller's is a condition on the program, so it is checked here.
  if factory.isAppOfArity ``Core.Program.factoryBeforeProcedure 3 then
    let visible ← mkAppM ``Strata.Hoare.calleeAxiomsVisible
      #[factory.getArg! 0, factory.getArg! 1, name]
    unless (← withAtLeastTransparency .default (whnf visible)).isConstOf ``Bool.true do
      throwError "hoare: the callee is declared after the caller, and an axiom is declared \
        between the two"

/-! ## The driver

`hoare_wp` walks a statement list. For each statement it applies the rule of that statement, the
one its constructor names, and goes on with the goals the rule leaves. So a rule that does not
apply fails with its own error, under the statement it was applied to, and a statement without a
rule is reported as one. The walk carries the variables in scope (`TypeEnv`): a declaration puts
its variable in scope for the statements that follow it in its block. -/

/-- What a statement is, by its constructor. -/
inductive StmtKind where
  | set | havoc | init | initNondet | assert | check | assume | cover | call | block | ite | loop
  | exit
  | other
  deriving DecidableEq

/-- The kind of a statement, and for a declaration its variable with its type. -/
def stmtKind (s : Expr) : MetaM (StmtKind × Option (String × Expr)) := do
  let s ← whnf s
  match s.getAppFnArgs with
  | (``Imperative.Stmt.cmd, #[_, _, c]) =>
    let c ← whnf c
    match c.getAppFnArgs with
    | (``Imperative.CmdExt.cmd, #[_, c]) =>
      let c ← whnf c
      match c.getAppFnArgs with
      | (``Imperative.Cmd.set, #[_, _, e, _]) =>
        return (if (← detExpr? e).isSome then .set else .havoc, none)
      | (``Imperative.Cmd.init, #[_, x, ty, e, _]) =>
        let decl ← (← declaredType? ty).mapM fun mono => do return (← identName x, mono)
        return (if (← detExpr? e).isSome then .init else .initNondet, decl)
      | (``Imperative.Cmd.event, #[_, k, _, _, _]) =>
        match (← whnf k).constName? with
        | some ``Imperative.EventKind.assert => return (.assert, none)
        | some ``Imperative.EventKind.check => return (.check, none)
        | some ``Imperative.EventKind.assume => return (.assume, none)
        | some ``Imperative.EventKind.cover => return (.cover, none)
        | _ => return (.other, none)
      | _ => return (.other, none)
    | (``Imperative.CmdExt.call, _) => return (.call, none)
    | _ => return (.other, none)
  | (``Imperative.Stmt.block, _) => return (.block, none)
  | (``Imperative.Stmt.ite, _) => return (.ite, none)
  | (``Imperative.Stmt.loop, _) => return (.loop, none)
  | (``Imperative.Stmt.exit, _) => return (.exit, none)
  | _ => return (.other, none)

/-- Run `rule` on the goal `g` alone and return the goals it leaves. The rule runs without
error recovery: a condition of the rule that fails is the rule's failure, here, and is not
logged and admitted. -/
def onGoal (g : MVarId) (rule : TacticM Unit) : TacticM (List MVarId) := do
  setGoals [g]
  Tactic.withoutRecover rule
  getUnsolvedGoals

/-- Whether a goal is a triple. -/
def isTriple (g : MVarId) : MetaM Bool := do
  return (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Core.Logic.Hoare.Triple 6

mutual

/-- Walk each goal in turn, with the variables in scope `env`. -/
partial def walkGoals (env : TypeEnv) (gs : List MVarId) : TacticM (List MVarId) := do
  let mut out := []
  for g in gs do
    out := out ++ (← walkGoal env g)
  return out

/-- Walk one goal a rule has left: a triple is walked on; a triple under a binder for the entry
store of a loop body is entered; the condition that no `exit` leaves a statement is decided; any
other goal is a verification condition, and is left. -/
partial def walkGoal (env : TypeEnv) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isAppOfArity ``Core.Logic.Hoare.Triple 6 then
    walkTriple env g ty
  else if ty.isForall && ty.bindingDomain!.isConstOf ``Core.CoreStore then
    walkGoals env (← onGoal g (do evalTactic (← `(tactic| intro (σ₀ : Core.CoreStore)))))
  else if ty.isAppOf ``Imperative.Block.exitsCoveredByBlocks then
    try
      onGoal g (do evalTactic (← `(tactic|
        (refine Imperative.Block.exitsCoveredByBlocks_of_check ?_; decide))))
    catch _ =>
      throwError "hoare: an `exit` leaves{indentExpr ty.getAppArgs.back!}\n\
        Supported: an `exit` that leaves no loop body and no statement that others follow."
  else
    return [g]

/-- Walk a goal `Triple π params Pre ss Post`: the rule of the first statement of `ss`. -/
partial def walkTriple (env : TypeEnv) (g : MVarId) (ty : Expr) : TacticM (List MVarId) := do
  let ss ← whnf (ty.getArg! 3)
  let (``List.cons, #[_, s, rest]) := ss.getAppFnArgs
    | return ← walkGoals env (← onGoal g (do evalTactic (← `(tactic| apply Strata.Hoare.nil_wp))))
  let (kind, decl) ← stmtKind s
  -- an `exit` ends the list where it stands
  if kind == .exit then
    return ← walkGoals env (← onGoal g (do evalTactic (← `(tactic| apply Strata.Hoare.exit_wp))))
  -- two statements or more: the first, then the others with what the first declares in scope
  unless (← whnf rest).isAppOf ``List.nil do
    let gs ← onGoal g (do evalTactic (← `(tactic| apply Strata.Hoare.seq_cons)))
    let mut out := []
    let mut first := true
    for g' in gs do
      if ← isTriple g' then
        if first then
          first := false
          out := out ++ (← walkGoal env g')
        else
          out := out ++ (← walkGoal (decl.toList ++ env) g')
      else
        out := out ++ (← walkGoal env g')
    return out
  -- one statement: its rule
  let rule : TacticM Unit ← match kind with
    | .set => pure (do evalTactic (← `(tactic| apply Strata.Hoare.set_wp)))
    | .havoc => pure (do evalTactic (← `(tactic| apply Strata.Hoare.havoc_wp)))
    | .init => pure (do evalTactic (← `(tactic| apply Strata.Hoare.init_wp)))
    | .initNondet => pure (do evalTactic (← `(tactic| apply Strata.Hoare.init_nondet_wp)))
    | .assert => pure (do evalTactic (← `(tactic| apply Strata.Hoare.assert_wp)))
    | .check => pure (do evalTactic (← `(tactic| apply Strata.Hoare.check_wp)))
    | .assume => pure (do evalTactic (← `(tactic| apply Strata.Hoare.assume_wp)))
    | .cover => pure (do evalTactic (← `(tactic| apply Strata.Hoare.cover_wp)))
    | .call => pure callRule
    | .block => pure blockRule
    | .ite => pure iteRule
    | .loop => pure (loopRule env)
    | _ =>
      throwError "hoare: no rule for the statement{indentExpr s}\n\
        Supported: var, :=, havoc, assert, assume, cover, exit, call, if, if *, \{ }, \
        while, while *."
  let what := match kind with
    | .call => "call"
    | .loop => "loop"
    | _ => "statement"
  let gs ← try onGoal g rule catch e =>
    throwError "hoare: no rule for the {what}{indentExpr s}\n{e.toMessageData}"
  walkGoals env gs

end

/-- Apply the `wp`-form rules to every goal that is a triple, until only verification conditions
are left: the entry implication, which holds the obligations of each loop and each call. A
block, a branch or a loop body that declares variables gets the projected form of its rule, so
no `PostWF` side condition is left behind. -/
elab "hoare_wp" : tactic => do
  setGoals (← walkGoals [] (← getUnsolvedGoals))

/-- The rule of a loop, on a goal `Triple π params Pre [while …] Post`. -/
elab "hoare_loop" : tactic => loopRule []
/-- The rule of a block, on a goal `Triple π params Pre [block …] Post`. -/
elab "hoare_block" : tactic => blockRule
/-- The rule of a branch, on a goal `Triple π params Pre [if …] Post`. -/
elab "hoare_ite" : tactic => iteRule
/-- The rule of a call, on a goal `Triple π params Pre [call …] Post`. -/
elab "hoare_call" : tactic => callRule

/-- Open a `Procedure.contractTriple p params procName` goal and walk the body (`hoare_wp`),
with the procedure's parameters in scope. What is left is one goal: the implication from the
entry to the precondition the rules synthesize. The contract of a procedure without a body is
trusted, and its goal is closed. A procedure the program does not declare, and one with type
parameters, are refused. -/
elab "hoare_contract" : tactic => withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.isAppOfArity ``Core.Logic.Hoare.Procedure.contractTriple 4 do
    throwError "hoare: not the contract triple of a procedure{indentExpr ty}"
  let found ← whnf (← mkAppM ``Core.Program.findProcByString? #[ty.getArg! 0, ty.getArg! 2])
  let some (_, proc) := found.app2? ``Option.some
    | throwError "hoare: the program has no procedure{indentExpr (ty.getArg! 2)}"
  let procStx ← Term.exprToSyntax proc
  let typeArgs ← listElems (← Term.elabTerm (← `(($procStx).header.typeArgs)) none)
  unless typeArgs.isEmpty do
    throwError "hoare: the procedure has type parameters; this is not supported yet"
  let body ← whnf (← mkAppM ``Imperative.Procedure.body #[proc])
  if body.isAppOf ``Imperative.Body.abstract then
    evalTactic (← `(tactic|
      exact Strata.Hoare.contractTriple_abstract _ _ _ _ (by rfl) (by rfl) (by decide +kernel)
        (by first | rfl | decide)))
    return
  unless body.isAppOf ``Imperative.Body.structured do
    throwError "hoare: the body of the procedure is not a statement list; this is not \
      supported"
  let F := own `F
  evalTactic (← `(tactic| (
    refine Strata.Hoare.contract_intro _ _ _ _ _ (by rfl) (by rfl) (by decide +kernel)
      (fun $F:ident => ?_)
    apply Strata.Hoare.vc_entry)))
  setGoals (← walkGoals (← paramTypes proc) (← getUnsolvedGoals))

/-! ## Lifting -/

/-- The name of an identifier, if it is a literal one. -/
def identName? (e : Expr) : MetaM (Option String) := do
  try return some (← identName e) catch _ => return none

/-- A proof of `σ x = some v` and the value `v`: a fact of the context about the slot, or the
slot read through what made the store, an update, a declaration, the projection at a block's
exit or an agreement outside a write set. The walk is direct, one lemma per step. -/
partial def readSlot (σ x : Expr) : MetaM (Expr × Expr) := do
  let some xName ← identName? x | throwError "hoare: not a literal identifier{indentExpr x}"
  let lctx ← getLCtx
  -- a fact about this slot
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isApp && lhs.appFn! == σ && rhs.isAppOfArity ``Option.some 2 then
        if (← identName? lhs.appArg!) == some xName then return (d.toExpr, rhs.appArg!)
  -- the projection at a block's exit
  if σ.isAppOfArity ``Imperative.dropVars 4 then
    let D := σ.getArg! 2
    let σ₀ := σ.getArg! 3
    let names ← (← listElems D).mapM identName
    if names.contains xName then throwError "hoare: the slot `{xName}` was dropped"
    let (p, v) ← readSlot σ₀ x
    let hnot ← mkDecideProof (← mkAppM ``Not #[← mkAppM ``Membership.mem #[D, x]])
    let step ← mkAppOptM ``Strata.Hoare.Eval.dropVars_of_not_mem #[D, σ₀, x, hnot]
    return (← mkEqTrans step p, v)
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    -- an update or a declaration
    for (rel, self, other) in
        [(``Imperative.UpdateState, ``Strata.Hoare.Eval.UpdateState.at_self,
            ``Strata.Hoare.Eval.UpdateState.at_other_val),
         (``Imperative.InitState, ``Strata.Hoare.Eval.InitState.at_self,
            ``Strata.Hoare.Eval.InitState.at_other_val)] do
      if ty.isAppOfArity rel 5 && ty.getArg! 4 == σ then
        let y := ty.getArg! 2
        let some yName ← identName? y | continue
        if yName == xName then
          return (← mkAppM self #[d.toExpr], ty.getArg! 3)
        let (p, v) ← readSlot (ty.getArg! 1) x
        let hne ← mkDecideProof (← mkAppM ``Ne #[y, x])
        return (← mkAppM other #[d.toExpr, hne, p], v)
    -- an agreement outside a write set
    if ty.isAppOfArity ``Strata.Hoare.agreeExcept 3 && ty.getArg! 1 == σ then
      let M := ty.getArg! 0
      let names ← (← listElems M).mapM identName
      unless names.contains xName do
        let (p, v) ← readSlot (ty.getArg! 2) x
        let hnot ← mkDecideProof (← mkAppM ``Not #[← mkAppM ``Membership.mem #[M, x]])
        let step ← mkAppM ``Strata.Hoare.agreeExcept_read #[d.toExpr, hnot]
        return (← mkEqTrans step p, v)
  throwError "hoare: the slot `{xName}` is not known"

/-- Close a store slot goal `σ x = some v` with `readSlot`, when the value the slot holds is of
the form the goal asks for. -/
elab "hoare_slot" : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := ty.eq? | throwError "hoare: not a store slot"
  unless lhs.isApp && rhs.isAppOfArity ``Option.some 2 do throwError "hoare: not a store slot"
  let σ := lhs.appFn!
  unless σ.isFVar || σ.isAppOfArity ``Imperative.dropVars 4 do
    throwError "hoare: not a store slot"
  let (proof, v) ← readSlot σ lhs.appArg!
  unless ← isDefEq (rhs.getArg! 1) v do throwError "hoare: the slot holds another value"
  g.assign proof
  replaceMainGoal []

/-- Discharge a side condition of an evaluation lemma: a fact in the context, such as a store
slot or the runtime factory; a decidable inequality of identifiers or integers; a store slot read
through updates, declarations and the projection at a block's exit, or the evaluation of a
sub-expression; or a divisor the context makes non-zero. -/
syntax "hoare_disch" : tactic
macro_rules
  | `(tactic| hoare_disch) => `(tactic| first
      | hoare_slot
      | assumption
      | decide
      | (simp (config := { index := false }) (disch := hoare_disch) only
          [Strata.Hoare.Eval.eval_var_int, Strata.Hoare.Eval.eval_var_bool,
           Strata.Hoare.Eval.eval_lit_int, Strata.Hoare.Eval.eval_lit_bool,
           Strata.Hoare.Eval.eval_add, Strata.Hoare.Eval.eval_sub, Strata.Hoare.Eval.eval_mul,
           Strata.Hoare.Eval.eval_div, Strata.Hoare.Eval.eval_mod, Strata.Hoare.Eval.eval_neg,
           Strata.Hoare.Eval.eval_lt, Strata.Hoare.Eval.eval_le, Strata.Hoare.Eval.eval_gt,
           Strata.Hoare.Eval.eval_ge,
           Strata.Hoare.Eval.eval_and, Strata.Hoare.Eval.eval_or, Strata.Hoare.Eval.eval_implies,
           Strata.Hoare.Eval.eval_equiv, Strata.Hoare.Eval.eval_not,
           Strata.Hoare.Eval.eval_eq_int, Strata.Hoare.Eval.eval_eq_bool,
           Strata.Hoare.Eval.eval_ite_int, Strata.Hoare.Eval.eval_ite_bool,
           Strata.Hoare.Eval.UpdateState.at_self, Strata.Hoare.Eval.UpdateState.at_other_val,
           Strata.Hoare.Eval.InitState.at_self, Strata.Hoare.Eval.InitState.at_other_val,
           Strata.Hoare.Eval.dropVars_of_not_mem, Strata.Hoare.agreeExcept_read]
         first | done | assumption | rfl)
      | (show _ ≠ (0 : Int); omega))

/-- Evaluate the run: every `Expression.eval` on a known store and every guard comparison. A
store slot after an update or a declaration is read by `hoare_disch`, where the evaluation of a
variable asks for it. -/
syntax "hoare_eval" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| hoare_eval $[$loc:location]?) => `(tactic|
      simp (config := { index := false }) (disch := hoare_disch) only
        [Strata.Hoare.Eval.eval_def,
         Strata.Hoare.Eval.eval_var_int, Strata.Hoare.Eval.eval_var_bool,
         Strata.Hoare.Eval.eval_lit_int, Strata.Hoare.Eval.eval_lit_bool,
         Strata.Hoare.Eval.eval_add, Strata.Hoare.Eval.eval_sub, Strata.Hoare.Eval.eval_mul,
         Strata.Hoare.Eval.eval_div, Strata.Hoare.Eval.eval_mod, Strata.Hoare.Eval.eval_neg,
         Strata.Hoare.Eval.eval_lt, Strata.Hoare.Eval.eval_le, Strata.Hoare.Eval.eval_gt,
         Strata.Hoare.Eval.eval_ge,
         Strata.Hoare.Eval.eval_and, Strata.Hoare.Eval.eval_or, Strata.Hoare.Eval.eval_implies,
         Strata.Hoare.Eval.eval_equiv, Strata.Hoare.Eval.eval_not,
         Strata.Hoare.Eval.eval_eq_int, Strata.Hoare.Eval.eval_eq_bool,
         Strata.Hoare.Eval.eval_ite_int, Strata.Hoare.Eval.eval_ite_bool,
         Strata.Hoare.Eval.boolVal_eq_tt, Strata.Hoare.Eval.boolVal_eq_ff,
         Strata.Hoare.Eval.intVal_inj, Strata.Hoare.Eval.boolVal_inj,
         Strata.Hoare.Eval.and_decide_eq, Strata.Hoare.Eval.or_decide_eq,
         Strata.Hoare.Eval.not_decide_eq,
         Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
         Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
         decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, Bool.cond_decide,
         beq_iff_eq, Classical.not_not, Strata.Hoare.Eval.not_or_eq_imp,
         Strata.Hoare.Eval.eq_false_or_eq_imp,
         true_or, or_true, true_and, and_true,
         Option.some.injEq] $[$loc:location]?)

/-- Every free variable of a condition is bound in the store, at its annotation: walk the
condition, reading each variable's slot with `hoare_disch`. Fails if a variable is neither an
integer nor a Boolean the store is known to bind; the failure is an error and not `done`'s,
which a term-level `by` would report and then admit. -/
syntax "hoare_bound" : tactic
macro_rules
  | `(tactic| hoare_bound) => `(tactic| (
      repeat' first
        | exact Strata.Hoare.Denote.BoundIn.const
        | exact Strata.Hoare.Denote.BoundIn.op
        | exact Strata.Hoare.Denote.BoundIn.bvar
        | apply Strata.Hoare.Denote.BoundIn.app
        | apply Strata.Hoare.Denote.BoundIn.eq
        | apply Strata.Hoare.Denote.BoundIn.ite
        | apply Strata.Hoare.Denote.BoundIn.quant
        | apply Strata.Hoare.Denote.BoundIn.abs
        | (apply Strata.Hoare.Denote.BoundIn.var_int; hoare_disch)
        | (apply Strata.Hoare.Denote.BoundIn.var_bool; hoare_disch)
        | (apply Strata.Hoare.Denote.BoundIn.var_sort
           case hx => hoare_disch
           case hT => rfl)
      first
        | done
        | fail "hoare: the store does not bind a variable of the condition to a value of its type"))

/-- Read the denotation of a condition, leaving a proposition over Lean values: `Int`, `Bool`,
the values of the other types in the model, and the model's interpretation of the operators
that are not built in. A typing witness is found by type checking, a variable's slot by
`hoare_disch`. A type that type checking has to find, the type of the operands of an equality,
is brought to normal form: for a literal it comes as `c.ty`, at which no rule reads an operand.
A division or remainder is Lean's when its divisor is a non-zero literal, or non-zero by the
conditions it stands under; otherwise it is a conditional on the divisor (`Denote.orAt0`). -/
syntax "hoare_denote_core" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| hoare_denote_core $[$loc:location]?) => `(tactic|
      simp (config := { index := false, contextual := true })
        (disch := first
          | exact Lambda.LExpr.typeCheck_to_HasTypeA (by first
              | decide +kernel
              | (with_unfolding_all (conv => lhs; whnf; arg 1; whnf)
                 first | done | rfl)
              | with_unfolding_all rfl)
          | hoare_disch
          | (simp only [Strata.Hoare.Denote.denote_lit_int]; decide)
          | (hoare_denote_core; omega)
          | decide) only
        [Strata.Hoare.Denote.denote_add, Strata.Hoare.Denote.denote_sub,
         Strata.Hoare.Denote.denote_mul, Strata.Hoare.Denote.denote_div_any,
         Strata.Hoare.Denote.denote_mod_any, Strata.Hoare.Denote.orAt0_of_ne,
         Strata.Hoare.Denote.denote_neg,
         Strata.Hoare.Denote.denote_lt, Strata.Hoare.Denote.denote_le,
         Strata.Hoare.Denote.denote_gt, Strata.Hoare.Denote.denote_ge,
         Strata.Hoare.Denote.denote_and, Strata.Hoare.Denote.denote_or,
         Strata.Hoare.Denote.denote_implies, Strata.Hoare.Denote.denote_equiv,
         Strata.Hoare.Denote.denote_not,
         Strata.Hoare.Denote.denote_eq_int, Strata.Hoare.Denote.denote_eq_bool,
         Strata.Hoare.Denote.denote_ite_int, Strata.Hoare.Denote.denote_ite_bool,
         Strata.Hoare.Denote.denote_lit_int, Strata.Hoare.Denote.denote_lit_bool,
         Strata.Hoare.Denote.denote_lit_bv,
         Strata.Hoare.Denote.denote_var_int, Strata.Hoare.Denote.denote_var_bool,
         Strata.Hoare.Denote.denote_bvar_zero_int, Strata.Hoare.Denote.denote_bvar_succ_int,
         Strata.Hoare.Denote.denote_forall_int, Strata.Hoare.Denote.denote_exists_int,
         Strata.Hoare.Denote.denote_op0, Strata.Hoare.Denote.denote_op1,
         Strata.Hoare.Denote.denote_op2, Strata.Hoare.Denote.denote_opN,
         Strata.Hoare.Denote.denote_var_sort, Strata.Hoare.Denote.denote_var_bv,
         Strata.Hoare.Denote.denote_eq_sort, Strata.Hoare.Denote.denote_ite_sort,
         Strata.Hoare.Denote.denote_bvar_zero, Strata.Hoare.Denote.denote_bvar_succ,
         Strata.Hoare.Denote.denote_forall_sort, Strata.Hoare.Denote.denote_exists_sort,
         Strata.Hoare.Denote.denote_forall_int_propB, Strata.Hoare.Denote.denote_exists_int_propB,
         Strata.Hoare.Denote.denote_forall_sort_propB, Strata.Hoare.Denote.denote_exists_sort_propB,
         Strata.Hoare.Denote.propB_eq_true, Strata.Hoare.Denote.propB_eq_false,
         Strata.Hoare.Denote.propB_and, Strata.Hoare.Denote.and_propB,
         Strata.Hoare.Denote.propB_or, Strata.Hoare.Denote.or_propB,
         Strata.Hoare.Denote.not_propB, Strata.Hoare.Denote.propB_beq,
         Strata.Hoare.Denote.beq_propB, Strata.Hoare.Denote.propB_eq,
         Strata.Hoare.Denote.eq_propB, Strata.Hoare.Denote.denote_beta,
         iff_true, true_iff, iff_false, false_iff, Bool.false_eq_true,
         Strata.Hoare.Denote.denote_param_self, Strata.Hoare.Denote.denote_param_next,
         Strata.Hoare.Denote.arg_int, Strata.Hoare.Denote.arg_bool,
         Strata.Hoare.Denote.toInt_ofInt, Strata.Hoare.Denote.toBool_ofBool,
         Strata.Hoare.Eval.and_decide_eq, Strata.Hoare.Eval.or_decide_eq,
         Strata.Hoare.Eval.not_decide_eq,
         Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
         Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
         decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, Bool.cond_decide,
         beq_iff_eq, Classical.not_not, Strata.Hoare.Eval.not_or_eq_imp,
         Strata.Hoare.Eval.eq_false_or_eq_imp,
         true_or, or_true, true_and, and_true] $[$loc:location]?)

/-- An expression without the marks `Denote.arg`, and with a function applied to its last
operand (`Denote.applyLast`) as a plain application. -/
partial def dropMarks (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``Strata.Hoare.Denote.arg 4 then some (dropMarks t.appArg!)
    else if t.isAppOfArity ``Strata.Hoare.Denote.applyLast 6 then
      some (mkApp (dropMarks t.appFn!.appArg!) (dropMarks t.appArg!))
    else none

/-- An expression with each equality at another type (`Denote.eqSort`) as `decide (x = y)`, and
each quantifier that stands for a Boolean (`Denote.propB`) as `decide P`. -/
partial def unfoldEqSort (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``Strata.Hoare.Denote.eqSort 3 then
      let eq := mkApp3 (mkConst ``Eq [Level.one]) (unfoldEqSort (t.getArg! 0))
        (unfoldEqSort (t.getArg! 1)) (unfoldEqSort (t.getArg! 2))
      some (mkApp2 (mkConst ``Decidable.decide) eq (mkApp (mkConst ``Classical.propDecidable) eq))
    else if t.isAppOfArity ``Strata.Hoare.Denote.propB 1 then
      let p := unfoldEqSort t.appArg!
      some (mkApp2 (mkConst ``Decidable.decide) p (mkApp (mkConst ``Classical.propDecidable) p))
    else none

/-- Replace the goal, or the hypotheses at the location, by their image under `f`, which gives a
definitionally equal term. The whole term is replaced, also an instance argument, which `simp`
does not visit. Returns whether anything changed. -/
def replaceAt (f : Expr → MetaM Expr) (loc : Option (TSyntax ``Lean.Parser.Tactic.location)) :
    TacticM Bool := do
  let changed ← IO.mkRef false
  let loc := match loc with
    | some l => expandLocation l
    | none => Location.targets #[] true
  withLocation loc
    (fun fv => do
      let g ← getMainGoal
      let ty ← instantiateMVars (← g.withContext fv.getType)
      let ty' ← g.withContext (f ty)
      if ty' != ty then
        replaceMainGoal [← g.replaceLocalDeclDefEq fv ty']
        changed.set true)
    (do
      let g ← getMainGoal
      let ty ← instantiateMVars (← g.getType)
      let ty' ← g.withContext (f ty)
      if ty' != ty then
        replaceMainGoal [← g.replaceTargetDefEq ty']
        changed.set true)
    (fun _ => pure ())
  changed.get

/-- Drop the marks (`dropMarks`) from the goal or from the hypotheses at the location, and write
a division by a divisor that may be zero (`Denote.orAt0`) as the conditional it is. -/
elab "hoare_unmark" loc:(Lean.Parser.Tactic.location)? : tactic => do
  discard <| replaceAt (fun e => deltaExpand (dropMarks e) (· == ``Strata.Hoare.Denote.orAt0)) loc

/-- Write each equality at another type as `decide (x = y)`, and each quantifier that stands for
a Boolean as `decide P`, in the goal or in the hypotheses at the location. Fails if there is
none. -/
elab "hoare_eq_sort" loc:(Lean.Parser.Tactic.location)? : tactic => do
  unless ← replaceAt (pure <| unfoldEqSort ·) loc do
    throwError "hoare: no equality at another type"

/-- `hoare_denote_core`, then the marks on the operands are dropped and an operator stands before
all its operands. An equality at another type is `decide (x = y)` again, and is then read as
the proposition `x = y` where it stands as a condition, a guard or an operand of a connective. -/
syntax "hoare_denote" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| hoare_denote $[$loc:location]?) => `(tactic|
      (hoare_denote_core $[$loc:location]?
       try hoare_unmark $[$loc:location]?
       try (hoare_eq_sort $[$loc:location]?
            try simp only [Strata.Hoare.Eval.and_decide_eq, Strata.Hoare.Eval.or_decide_eq,
              Strata.Hoare.Eval.not_decide_eq,
              Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
              decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, Bool.cond_decide,
              Bool.decide_eq_true, Bool.decide_eq_false, Classical.not_not] $[$loc:location]?)))

/-- Whether an expression is read through its denotation: it has a binder, an operator that is
not built in, a variable of a type other than `int` and `bool`, a bit-vector literal, or a
division or remainder, which evaluation reads at a non-zero divisor only. -/
partial def needsDenote (e : Expr) : MetaM Bool := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Lambda.LExpr.abs, _) | (``Lambda.LExpr.quant, _) => return true
  | (``Lambda.LExpr.const, #[_, _, _, c]) => return (← whnf c).isAppOf ``Lambda.LConst.bitvecConst
  | (``Lambda.LExpr.op, #[_, _, _, o, _]) =>
    let name ← identName o
    return name == "Int.Div" || name == "Int.Mod" ||
      !Strata.Hoare.Denote.builtinOps.contains name
  | (``Lambda.LExpr.read, #[_, _, _, _, ty]) =>
    match (← whnf ty).getAppFnArgs with
    | (``Option.some, #[_, t]) => return !((← isIntTy t) || (← isBoolTy t))
    | _ => return false
  | (``Lambda.LExpr.app, #[_, _, _, f, a]) => return (← needsDenote f) || (← needsDenote a)
  | (``Lambda.LExpr.eq, #[_, _, _, a, b]) => return (← needsDenote a) || (← needsDenote b)
  | (``Lambda.LExpr.ite, #[_, _, _, c, t, f]) =>
    return (← needsDenote c) || (← needsDenote t) || (← needsDenote f)
  | _ => return false

/-- The expression of a condition `eval F σ e = some _`, if the proposition is one. -/
def condExpr? (ty : Expr) : Option Expr :=
  match ty.consumeMData.eq? with
  | some (_, lhs, _) =>
    if lhs.isAppOf ``Imperative.PureExpr.eval || lhs.isAppOf ``Lambda.LExpr.denoteEval then
      lhs.getAppArgs.back?
    else none
  | none => none

/-- Read the condition `h : eval F σ e = some (ttVal F)` as a proposition over Lean values: by
evaluation, or through its denotation when evaluation cannot read it (`needsDenote`). -/
elab "hoare_read_hyp " h:ident : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? h.getId
    | throwError "hoare: no hypothesis `{h.getId}`"
  let some e := condExpr? (← instantiateMVars decl.type)
    | throwError "hoare: not a condition{indentExpr decl.type}"
  -- Without recovery: a side condition that fails must fail the reading, not be admitted.
  Tactic.withoutRecover do
    if ← needsDenote e then
      -- The lemma is chosen here: telling `ttVal F` from `ffVal F` by unification is slow.
      let isFalse := (← instantiateMVars decl.type).consumeMData.find?
        (·.isAppOf ``Imperative.HasBool.ffVal) |>.isSome
      let lemma := mkCIdent (if isFalse then ``Strata.Hoare.Denote.eval_ff_eq_denote
        else ``Strata.Hoare.Denote.eval_tt_eq_denote)
      evalTactic (← `(tactic| (
        replace $h:ident := Eq.mp ($lemma (by hoare_bound)
          (Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl))) $h:ident
        hoare_denote at $h:ident)))
    else
      evalTactic (← `(tactic| hoare_eval at $h:ident))

/-- Read the goal `eval F σ e = some (ttVal F)` as a proposition over Lean values, as
`hoare_read_hyp` reads a hypothesis. -/
elab "hoare_read_goal" : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  let some e := condExpr? ty | throwError "hoare: not a condition{indentExpr ty}"
  Tactic.withoutRecover do
    if ← needsDenote e then
      evalTactic (← `(tactic| (
        refine Eq.mpr (Strata.Hoare.Denote.eval_tt_eq_denote (by hoare_bound)
          (Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl))) ?_
        hoare_denote
        try with_reducible rfl)))
    else
      evalTactic (← `(tactic| hoare_eval))

/-! ## Opening a verification condition -/

/-- Destructure the hypothesis `h`, the conjunction left by unfolding a typed-binding predicate
over the bindings `elems`, into one value and one store fact per variable, named after the
variable: an `Int`, a `Bool`, or a value of the variable's type in the model. -/
def bindTyped (h : Ident) (elems : List Expr) : TacticM Unit := do
  let n := elems.length
  for e in elems, i in List.range n do
    let (x, ty) ← withMainContext (pairElems e)
    let name ← identName x
    let xId := mkIdent (Name.mkSimple name)
    let hId := storeFact name
    let last := i + 1 == n
    let cur ← if last then `($h:ident) else `(($h:ident).1)
    if ← isIntTy ty then
      evalTactic (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := Strata.Hoare.typed_int_of $cur))
    else if ← isBoolTy ty then
      evalTactic (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := Strata.Hoare.typed_bool_of $cur))
    else
      evalTactic (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := Strata.Hoare.typed_sort_of $cur))
    unless last do evalTactic (← `(tactic| replace $h:ident := ($h:ident).2))
  evalTactic (← `(tactic| try clear $h:ident))

/-- Introduce typed variables as `Int`s and `Bool`s named like the variables, with the store
facts `h<name>`: the inputs of the procedure at the entry, the variables of a loop invariant at a
loop obligation. Works on `hΓ : typedVars Γ ρ`; a store `ρ` projects with `dropVars` is read
through the projection, so that the facts are about the store itself. -/
elab "hoare_typed" : tactic => withMainContext do
  let elems ← listElems ((← OwnHyp.typed.type).getArg! 0)
  let hΓ ← OwnHyp.typed.ident
  evalTactic (← `(tactic| simp only [Strata.Hoare.typedVars, ListMap.toList,
    Strata.Hoare.forall_mem_cons_pair, Strata.Hoare.forall_mem_nil_pair, and_true] at $hΓ:ident))
  evalTactic (← `(tactic| try simp (disch := decide) only [Strata.Hoare.Eval.dropVars_of_not_mem]
    at $hΓ:ident))
  bindTyped hΓ elems

/-- A note that `v` is the value an output holds at the entry of the procedure. The program has
no name for that value, and a goal that does not mention it is shown without it (`hoare_clear`).
The note is how the value is recognized: by what it is, not by what it is called. It states
nothing. -/
def EntryValue {α : Sort u} (_ : α) : Prop := True

/-- Introduce the value each `out` parameter `x` holds at the entry as `x_entry`, typed like an
input, with the store fact `hx` and the note `EntryValue x_entry`. Works on
`hout : outputAsPredicate proc ρ`, with `hwf` in context; an `inout` parameter is among the
inputs and is skipped. -/
elab "hoare_typed_outputs" : tactic => withMainContext do
  let proc := (← OwnHyp.outputs.type).getArg! 0
  let hout ← OwnHyp.outputs.ident
  let hwf ← OwnHyp.wellFormed.ident
  let procStx ← withMainContext (Term.exprToSyntax proc)
  let ins ← listElems (← Term.elabTerm (← `(($procStx).header.inputs.toList)) none)
  let inNames ← ins.mapM fun e => do identName (← pairElems e).1
  let outs ← listElems (← Term.elabTerm (← `(($procStx).header.outputs.toList)) none)
  let naming ← Naming.of (← getMainGoal)
  for e in outs, i in List.range outs.length do
    let (x, ty) ← withMainContext (pairElems e)
    let name ← identName x
    if inNames.contains name then continue
    let xId := mkIdent (naming.fresh (← currentLCtx) (name ++ "_entry"))
    let hId := storeFact name
    let mem ← memProof i
    let cur ← `(Strata.Hoare.output_typed $hwf:ident $hout:ident $mem)
    if ← isIntTy ty then
      evalTactic (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := Strata.Hoare.typed_int_of $cur))
    else if ← isBoolTy ty then
      evalTactic (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := Strata.Hoare.typed_bool_of $cur))
    else
      evalTactic (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := Strata.Hoare.typed_sort_of $cur))
    evalTactic (← `(tactic| try dsimp only at $hId:ident))
    evalTactic (← `(tactic|
      have $(own `hentry):ident : Strata.Hoare.EntryValue $xId:ident := True.intro))
  evalTactic (← `(tactic| try clear $hout:ident))

/-- Introduce the entry snapshot of each `inout` parameter `x`: the store fact `hold_x` that the
variable `old x`, which a contract's `old(x)` reads, holds the parameter's entry value. Works on
`hold : oldInoutAsPredicate proc ρ` with the store facts of the inputs in context and the store
named `σ₀`. -/
elab "hoare_old" : tactic => withMainContext do
  let ty ← OwnHyp.oldInout.type
  let proc := ty.getArg! 0
  -- the store of the entry: the store of the environment the snapshots are about
  let σ₀ ← whnf (← mkAppM ``Imperative.Env.store #[ty.getArg! 1])
  let hold ← OwnHyp.oldInout.ident
  let procStx ← withMainContext (Term.exprToSyntax proc)
  let inouts ← withMainContext (Term.elabTerm (← `(ListMap.keys ($procStx).header.getInoutParams)) none)
  let elems ← listElems inouts
  for e in elems, i in List.range elems.length do
    let name ← identName e
    let hId := oldFact name
    let mem ← memProof i
    let oldLit := Syntax.mkStrLit (Core.CoreIdent.oldStr ++ name)
    -- the slot of the parameter at the entry, as the context states it
    let (σStx, slot) ← withMainContext do
      let (slot, _) ← readSlot σ₀ e
      return (← Term.exprToSyntax σ₀, ← Term.exprToSyntax slot)
    evalTactic (← `(tactic| have $hId:ident : $σStx (⟨$oldLit, ()⟩ : Core.Expression.Ident) = some _ :=
      ($hold:ident _ $mem).trans $slot))
  evalTactic (← `(tactic| try clear $hold:ident))

/-- Lift each `requires` clause into a hypothesis `h<label>` over Lean values. Works on
`hreq : preAsPredicate factory proc ρ`, with the fact `hfac` about the runtime factory and
the store facts of the inputs in context. -/
elab "hoare_requires" : tactic => withMainContext do
  let proc := (← OwnHyp.requires.type).getArg! 1
  let hreq ← OwnHyp.requires.ident
  let hfac ← OwnHyp.factoryFact.ident
  let procStx ← withMainContext (Term.exprToSyntax proc)
  let pres ← Term.elabTerm (← `(($procStx).spec.preconditions.toList)) none
  let elems ← listElems pres
  let naming ← Naming.of (← getMainGoal)
  for e in elems, i in List.range elems.length do
    let (label, _) ← withMainContext (pairElems e)
    let hId := mkIdent (naming.clause (← currentLCtx) (← strLit label))
    let mem ← memProof i
    evalTactic (← `(tactic| have $hId:ident :=
      Strata.Hoare.requires_eval $hreq:ident $hfac:ident $mem))
    evalTactic (← `(tactic| try dsimp only at $hId:ident))
    evalTactic (← `(tactic| try hoare_read_hyp $hId:ident))
  evalTactic (← `(tactic| try clear $hreq:ident))

/-- Lift each `invariant` clause into a hypothesis `h<label>` over Lean values. Works on
`hinvs : ∀ lc ∈ inv, ClauseHolds F.factory (condArg ρ lc.1 lc.2 #[])`, with the store facts of
the typed variables in context. -/
elab "hoare_invariants" : tactic => withMainContext do
  let ty ← OwnHyp.invariants.type
  let hinvs ← OwnHyp.invariants.ident
  let .forallE _ _ (.forallE _ memTy _ _) _ := ty
    | throwError "hoare: unexpected shape of `hinvs`{indentExpr ty}"
  let some inv ← memTy.getAppArgs.findM? (fun a => do pure ((← inferType a).isAppOf ``List))
    | throwError "hoare: unexpected shape of `hinvs`{indentExpr ty}"
  let elems ← listElems inv
  let naming ← Naming.of (← getMainGoal)
  for e in elems, i in List.range elems.length do
    let (label, _) ← withMainContext (pairElems e)
    let label ← strLit label
    let lctx ← currentLCtx
    let hId := mkIdent
      (if label.isEmpty then naming.fresh lctx s!"hinv_{i + 1}" else naming.clause lctx label)
    let mem ← memProof i
    evalTactic (← `(tactic| have $hId:ident :=
      Strata.Hoare.clause_eval ($hinvs:ident _ $mem) rfl))
    evalTactic (← `(tactic| try dsimp only [Strata.Hoare.condArg] at $hId:ident))
    evalTactic (← `(tactic| try hoare_read_hyp $hId:ident))
  evalTactic (← `(tactic| try clear $hinvs:ident))

/-- Whether a type is one of the semantics: a value, a store or an environment of a run. -/
def isSemanticTy (ty : Expr) : MetaM Bool := do
  let heads := [``Imperative.PureExpr.Val, ``Lambda.SemValue, ``Imperative.HasVal.value,
    ``Core.CoreStore, ``Imperative.SemanticStore, ``Imperative.Env]
  -- as written, or after the abbreviations are unfolded: a store is a function
  let ty ← instantiateMVars ty
  return heads.any ty.isAppOf || heads.any (← whnfR ty).isAppOf

/-- Substitute what the evaluation of the run has found: every equation `v = e` in which `v` is a
variable of the semantics, the value a statement computed or the store it left. An equation
between values of the program is not one of these: a clause `x == e` that was read is a fact
about the program, and stays a hypothesis under its name. Fails if there is none. -/
elab "hoare_subst" : tactic => do
  let mut progress := false
  repeat
    let g ← getMainGoal
    let found ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty := (← instantiateMVars d.type).consumeMData
        let some (_, lhs, rhs) := ty.eq? | continue
        for (x, e) in [(lhs, rhs), (rhs, lhs)] do
          if x.isFVar && !e.containsFVar x.fvarId! && (← isSemanticTy (← inferType x)) then
            return some d.fvarId
      return none
    let some h := found | break
    let hStx ← g.withContext (Term.exprToSyntax (mkFVar h))
    try
      Tactic.withoutRecover (evalTactic (← `(tactic| subst $hStx:term)))
      progress := true
    catch _ => break
  unless progress do throwError "hoare: no value of the run to substitute"

/-- Lift every `assume` the run passed: a hypothesis `∃ world, holds world (condArg ρ label e md)`
becomes `h<label>` over Lean values. An `assume` without a label is `hassume_1`, `hassume_2`, …
in order. A condition whose variables the run has not evaluated yet stays as its evaluation, and
is read with the run (`hoare_eval`, `hoare_read_conditions`). -/
elab "hoare_assume" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let mut hs : List (FVarId × Option String) := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Exists 2 do continue
      let some arg := ty.find? (fun t => t.isAppOf ``Strata.Hoare.condArg && t.getAppNumArgs == 4)
        | continue
      hs := hs ++ [(d.fvarId, firstStrLit? (arg.getArg! 1))]
    return hs
  let naming ← Naming.of g
  let mut k := 0
  for (fv, label) in hs do
    let lctx ← currentLCtx
    let name ← match label with
      | some l =>
        if l.isEmpty then
          k := k + 1
          pure (naming.fresh lctx s!"hassume_{k}")
        else
          pure (naming.clause lctx l)
      | none =>
        k := k + 1
        pure (naming.fresh lctx s!"hassume_{k}")
    let hStx ← withMainContext (Term.exprToSyntax (mkFVar fv))
    let hId := mkIdent name
    let hw := own `hw
    let world := own `world
    -- Without recovery: if the runtime factory is not known to be over the ambient one, the
    -- hypothesis is left as it is.
    Tactic.tryCatch
      (Tactic.withoutRecover do
        evalTactic (← `(tactic| (
          obtain ⟨$world:ident, $hw:ident⟩ := $hStx
          try clear $hStx
          have $hId:ident :=
            (Strata.Hoare.holds_iff $world:ident _ (by first | assumption | rfl)).mp $hw:ident
          clear $hw:ident
          try dsimp only [Strata.Hoare.condArg] at $hId:ident
          try hoare_read_hyp $hId:ident
          try clear $world:ident))))
      (fun _ => pure ())

/-- The name of the variable a nondeterministic value `v` was written to: the identifier of the
hypothesis itself for a `havoc`, of the declaration that binds `v` for an uninitialized `var`, of
the assignment that writes `v` for the result of a call. -/
def nondetVarName (ty : Expr) : TacticM (Option String) := do
  let args := ty.getAppArgs
  if ty.isAppOf ``Imperative.HasVal.valueOfStoredTy then
    return some (← identName args[4]!)
  let v := args[3]!
  for d in ← getLCtx do
    let dty := (← instantiateMVars d.type).consumeMData
    if dty.isAppOfArity ``Imperative.InitState 5 && dty.getArg! 3 == v then
      return some (← identName (dty.getArg! 2))
    if dty.isAppOfArity ``Imperative.UpdateState 5 && dty.getArg! 3 == v then
      return some (← identName (dty.getArg! 2))
  return none

/-- Read the value a `havoc` or an uninitialized `var` wrote: an `Int`, a `Bool` or a value of
the variable's type in the model, named like the variable, primed until the name is new. A `havoc` needs the value stored before it, so this
runs between the rounds of evaluation; the value of a `havoc` on a variable nothing is known
about stays as it is. Fails if it reads nothing. -/
elab "hoare_nondet_values" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let mut hs : List FVarId := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOf ``Imperative.HasVal.valueOfStoredTy || ty.isAppOf ``Imperative.HasVal.valueOfTy then
        hs := hs ++ [d.fvarId]
    return hs
  let naming ← Naming.of g
  let mut progress := false
  for fv in hs do
    let (hStx, name) ← withMainContext do
      let ty := (← instantiateMVars (← fv.getDecl).type).consumeMData
      let name := naming.value (← getLCtx) ((← nondetVarName ty).getD "v")
      return (← Term.exprToSyntax (mkFVar fv), name)
    let xId := mkIdent name
    let hv := own `hv
    -- Without recovery: a side condition that fails must fail the alternative, not be admitted.
    let read ← Tactic.tryCatch
      (Tactic.withoutRecover do
        evalTactic (← `(tactic| (
          first
            | have $hv:ident := Strata.Hoare.valueOfStoredTy_int (by hoare_disch) $hStx
            | have $hv:ident := Strata.Hoare.valueOfStoredTy_bool (by hoare_disch) $hStx
            | have $hv:ident := Strata.Hoare.valueOfTy_int rfl $hStx
            | have $hv:ident := Strata.Hoare.valueOfTy_bool rfl $hStx
            | have $hv:ident := Strata.Hoare.valueOfStoredTy_sort (by hoare_disch) $hStx
            | have $hv:ident := Strata.Hoare.valueOfTy_sort rfl $hStx
            | fail "no reading"
          obtain ⟨$xId:ident, $hv:ident⟩ := $hv:ident
          try clear $hStx
          subst $hv:ident)))
        pure true)
      (fun _ => pure false)
    if read then progress := true
  unless progress do throwError "hoare: no nondeterministic value to read"

/-- The mark on the type of a hypothesis that is set aside. -/
def frozenMark : MData := KVMap.empty.insert `hoare_frozen (.ofBool true)

/-- Set the hypothesis `h` aside, if the lifting has read it: an axiom or the definition of a
function is a fact about the model that no step of the run changes, so the evaluation of the run
need not visit it again. It becomes an implementation detail of the context, which `simp at *`,
`assumption` and the walks over the hypotheses skip. `hoare_unfreeze` brings it back. -/
elab "hoare_freeze " h:ident : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? h.getId | return
  let ty ← instantiateMVars d.type
  if (ty.find? fun e => e.isConstOf ``Imperative.PureExpr.eval ||
      e.isConstOf ``Lambda.LExpr.denoteEval || e.isConstOf ``Lambda.LExpr.denote).isSome then
    return
  let g ← (← getMainGoal).replaceLocalDeclDefEq d.fvarId (mkMData frozenMark ty)
  g.setFVarKind d.fvarId .implDetail
  replaceMainGoal [g]

/-- Bring back the hypotheses `hoare_freeze` set aside. -/
elab "hoare_unfreeze" : tactic => do
  if (← getGoals).isEmpty then return
  withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if let .mdata m ty := d.type then
      if m.contains `hoare_frozen then
        g ← g.replaceLocalDeclDefEq d.fvarId ty
        g.setFVarKind d.fvarId .default
  replaceMainGoal [g]

/-- Introduce each axiom declared before the procedure as a hypothesis named after the axiom,
read as a proposition over Lean values. Works on
`hax : AxiomsBeforeProcedureDecl procName p ρ`; an axiom the lifting cannot read is left as its
evaluation. -/
elab "hoare_axioms" : tactic => withMainContext do
  let some _ ← OwnHyp.axioms.find? | return
  let ty ← OwnHyp.axioms.type
  unless ty.isAppOfArity ``Core.Specification.AxiomsBeforeProcedureDecl 3 do return
  let hax ← OwnHyp.axioms.ident
  let decls ← listElems (← mkAppM ``Core.Program.declsBeforeProcedure
    #[ty.getArg! 1, ty.getArg! 0])
  let naming ← Naming.of (← getMainGoal)
  for d in decls, i in List.range decls.length do
    let d ← whnf d
    let (``Core.Decl.ax, #[a, _]) := d.getAppFnArgs | continue
    let a ← whnf a
    let (``Core.Axiom.mk, #[name, _]) := a.getAppFnArgs | continue
    let hId := mkIdent
      (naming.fresh (← currentLCtx) (clauseName naming.written (← strLit name)))
    let mem ← memProof i
    evalTactic (← `(tactic| (
      have $hId:ident := Core.Specification.AxiomsBeforeProcedureDecl.eval_of_mem $hax:ident $mem
      try dsimp only at $hId:ident
      try hoare_read_hyp $hId:ident
      hoare_freeze $hId:ident)))

open Lean Elab Command in
/-- Define the theorem `Strata.Hoare.coreBuiltinNames`: the names of the built-in functions as a
list of string literals. The list is computed by evaluation and the equation is checked by the
kernel, once, when this file is compiled. -/
elab "core_builtin_names" : command => do
  let names ← liftTermElabM do
    let e ← Term.elabTerm
      (← `((Core.WFFactoryArray.map (·.func)).toList.map (·.name.name))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    unsafe Meta.evalExpr (List String) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) e
  let lits : Array (TSyntax `term) := names.toArray.map fun n => Syntax.mkStrLit n
  elabCommand (← `(command|
    set_option maxRecDepth 200000 in
    set_option maxHeartbeats 0 in
    theorem $(mkIdent `Strata.Hoare.coreBuiltinNames) :
        (Core.WFFactoryArray.map (·.func)).toList.map (·.name.name) = [$lits,*] := by
      decide +kernel))

core_builtin_names

/-- The number of applications, equalities, conditionals and quantifiers in a Core expression
literal. -/
partial def exprSize (e : Expr) : Nat :=
  match e.getAppFnArgs with
  | (``Lambda.LExpr.app, #[_, _, _, f, a]) => 1 + exprSize f + exprSize a
  | (``Lambda.LExpr.eq, #[_, _, _, a, b]) => 1 + exprSize a + exprSize b
  | (``Lambda.LExpr.ite, #[_, _, _, c, t, f]) => 1 + exprSize c + exprSize t + exprSize f
  | (``Lambda.LExpr.abs, #[_, _, _, _, _, b]) => 1 + exprSize b
  | (``Lambda.LExpr.quant, #[_, _, _, _, _, _, _, b]) => 1 + exprSize b
  | _ => 0

/-- The largest body `hoare_functions` reads, in `exprSize`. -/
def maxBodySize : Nat := 64

/-- What the lifting needs of a function declaration: the function, its name, the names and
types of its parameters and its result type. `none` unless the declaration is a function with a
body of at most `maxBodySize`, no type parameters and at most two parameters. -/
def funcShape? (d : Expr) : MetaM (Option (Expr × String × List (String × Expr) × Expr)) := do
  let d ← whnf d
  let (``Core.Decl.func, #[f, _]) := d.getAppFnArgs | return none
  let fv ← whnf f
  let args := fv.getAppArgs
  unless fv.isAppOf ``Strata.DL.Util.Func.mk && args.size ≥ 11 do return none
  unless (← listElems args[5]!).isEmpty do return none
  let params ← (← listElems args[8]!).mapM fun b => do
    let (x, ty) ← pairElems b
    pure (← identName x, ty)
  unless params.length ≤ 2 do return none
  let body ← whnf args[10]!
  unless body.isAppOfArity ``Option.some 2 do return none
  unless exprSize (body.getArg! 1) ≤ maxBodySize do return none
  return some (f, ← identName args[4]!, params, args[9]!)

/-- Introduce, for each function with a body declared before the procedure, the hypothesis
`<name>_def` that the function is its body, read as a proposition over Lean values: an
equivalence for a `bool` result, an equation otherwise, for all values of the parameters. The
function is found in the procedure's factory without running the factory's hash map: its name is
not among the names of the built-in functions (`coreBuiltinNames`), and the declarations before
the procedure give the name to it. A function with a large body (`maxBodySize`), or one whose
body the lifting does not read, gets no hypothesis. Works on
`hfac : F.factory = p.factoryBeforeProcedure procName`. -/
elab "hoare_functions" : tactic => withMainContext do
  let some _ ← OwnHyp.factoryFact.find? | return
  let ty ← OwnHyp.factoryFact.type
  let some (_, _, rhs) := ty.eq? | return
  unless rhs.isAppOfArity ``Core.Program.factoryBeforeProcedure 3 do return
  let p := rhs.getArg! 0
  let procName := rhs.getArg! 1
  let decls ← listElems (← mkAppM ``Core.Program.declsBeforeProcedure #[p, procName])
  let mut funcs := []
  for d in decls do
    if let some s ← funcShape? d then funcs := funcs ++ [s]
  if funcs.isEmpty then return
  let hfac ← OwnHyp.factoryFact.ident
  let naming ← Naming.of (← getMainGoal)
  for (f, name, params, out) in funcs do
    let hId := mkIdent (naming.fresh (← currentLCtx) (name.replace "." "_" ++ "_def"))
    let read ← Tactic.tryCatch
      (Tactic.withoutRecover do withMainContext do
        let F ← Term.exprToSyntax (← runtimeFactory)
        let fStx ← Term.exprToSyntax f
        let pStx ← Term.exprToSyntax p
        let procStx ← Term.exprToSyntax procName
        let isBool ← isBoolTy out
        let isInt ← isIntTy out
        let kind := if isBool then "iff" else if isInt then "int" else "eq"
        let lemma := mkCIdent
          (`Strata.Hoare.Denote ++ Name.mkSimple s!"op_{kind}_body{params.length}")
        let outStx ← Term.exprToSyntax out
        let nameStx := Syntax.mkStrLit name
        let lookup ← `(by
          rw [$hfac:ident]
          exact Strata.Hoare.Eval.factoryBeforeProcedure_getElem?_of_lookupDecls $pStx $procStx
            (Strata.Hoare.Eval.coreFactory_getElem?_of_not_mem Strata.Hoare.coreBuiltinNames
              (by decide +kernel))
            (by with_unfolding_all rfl))
        -- the result type is given, so that the equation is stated at the type as written
        let mut app ← if isBool || isInt then
          `($lemma (F := $F) (name := $nameStx) (fn := Lambda.LFuncDefined.toLFunc $fStx)
            $lookup rfl rfl rfl rfl
            (Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl))
            (Strata.Hoare.Denote.closedVal $F))
        else
          `($lemma (F := $F) (name := $nameStx) (c := $outStx)
            (fn := Lambda.LFuncDefined.toLFunc $fStx)
            $lookup rfl rfl rfl rfl
            (Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl))
            (Strata.Hoare.Denote.closedVal $F))
        -- one binder per parameter: an `Int`, a `Bool`, or a value of the parameter's type
        let mut binders : Array (TSyntax ``Lean.Parser.Term.funBinder) := #[]
        for (x, ty) in params do
          let v := mkIdent (Name.mkSimple x)
          if ← isIntTy ty then
            binders := binders.push (← `(Lean.Parser.Term.funBinder| ($v : Int)))
            app ← `($app (Strata.Hoare.Denote.ofInt $v))
          else if ← isBoolTy ty then
            binders := binders.push (← `(Lean.Parser.Term.funBinder| ($v : Bool)))
            app ← `($app (Strata.Hoare.Denote.ofBool $v))
          else
            binders := binders.push (← `(Lean.Parser.Term.funBinder| $v:ident))
            app ← `($app $v)
        let term ← if binders.isEmpty then pure app else `(fun $binders* => $app)
        evalTactic (← `(tactic| (
          have $hId:ident := $term
          hoare_denote at $hId:ident)))
        pure true)
      (fun _ => pure false)
    -- a body the lifting did not read gives no hypothesis
    if read then
      withMainContext do
        if let some d := (← getLCtx).findFromUserName? hId.getId then
          let ty ← instantiateMVars d.type
          if (ty.find? (·.isConstOf ``Lambda.LExpr.denote)).isSome then
            replaceMainGoal [← (← getMainGoal).clear d.fvarId]
          else
            evalTactic (← `(tactic| hoare_freeze $hId:ident))

/-- Add, for each sequence whose length the goal or a hypothesis mentions, the hypothesis that
the length is not negative. Uses `hcore`, that the runtime factory is over `Core.Factory`. -/
elab "hoare_seq_facts" : tactic => withMainContext do
  let some hcore ← OwnHyp.overCore.find? | return
  let collect (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let (_, acc) ← (e.forEach' fun t => do
      if t.isAppOf ``Lambda.Interp.opInterp then
        let args := t.getAppArgs
        if args.size == 7 then
          if let .lit (.strVal "Sequence.length") := args[4]! then
            let s := args[6]!
            if !s.hasLooseBVars && !(← get).contains s then modify (·.push s)
      return true : StateT (Array Expr) MetaM Unit).run acc
    return acc
  let mut seqs ← collect (← instantiateMVars (← getMainTarget)) #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    seqs ← collect (← instantiateMVars d.type) seqs
  let F ← Term.exprToSyntax (← runtimeFactory)
  let naming ← Naming.of (← getMainGoal)
  for s in seqs do
    let sStx ← withMainContext (Term.exprToSyntax s)
    let lctx ← currentLCtx
    let name := match s with
      | .fvar fv => (lctx.find? fv).map fun (d : LocalDecl) => d.userName.toString
      | _ => none
    let hId := mkIdent (naming.fresh lctx (match name with
      | some n => s!"{n}_length"
      | none => "hlength"))
    let hcoreStx ← withMainContext (Term.exprToSyntax hcore.toExpr)
    evalTactic (← `(tactic| first
      | have $hId:ident := Strata.Hoare.Denote.seqLength_nonneg (F := $F) $hcoreStx $sStx
      | skip))

/-- The value of an assignment or a declaration whose right-hand side evaluation cannot read:
the hypothesis `hev : eval F σ e = some v` gives `v` as the value `e` denotes, an `Int`, a
`Bool` or a value of the type of `e` in the model. The type is brought to normal form, as in
`hoare_denote_core`: a literal is read at `bv8`, not at `c.ty`. Fails if it reads nothing. -/
elab "hoare_denote_values" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let mut hs : List FVarId := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      let some (_, lhs, rhs) := ty.eq? | continue
      unless lhs.isAppOf ``Imperative.PureExpr.eval || lhs.isAppOf ``Lambda.LExpr.denoteEval do
        continue
      unless rhs.isAppOfArity ``Option.some 2 && (rhs.getArg! 1).isFVar do continue
      let some e := lhs.getAppArgs.back? | continue
      if ← needsDenote e then hs := hs ++ [d.fvarId]
    return hs
  -- Read one value. With `whole`, a value whose expression is not read to the end is left as
  -- it was: it reads a variable that has no value yet.
  let readOne (fv : FVarId) (whole : Bool) : TacticM Bool := do
    let hStx ← withMainContext (Term.exprToSyntax (mkFVar fv))
    let hv := own `hv
    let saved ← saveState
    Tactic.tryCatch
      (Tactic.withoutRecover do
        evalTactic (← `(tactic| (
          first
            | have $hv:ident := Eq.mp (Strata.Hoare.Denote.eval_eq_denote_int (by hoare_bound)
                (Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl))) $hStx
            | have $hv:ident := Eq.mp (Strata.Hoare.Denote.eval_eq_denote_bool (by hoare_bound)
                (Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl))) $hStx
            | have $hv:ident := Eq.mp (Strata.Hoare.Denote.eval_eq_denote (by hoare_bound)
                (Lambda.LExpr.typeCheck_to_HasTypeA (by first
                  | decide +kernel
                  | (with_unfolding_all (conv => lhs; whnf; arg 1; whnf)
                     first | done | rfl)
                  | with_unfolding_all rfl)) rfl) $hStx
          try clear $hStx
          try hoare_denote at $hv:ident)))
        if whole then
          let unread ← withMainContext do
            match (← getLCtx).findFromUserName? hv.getId with
            | some d =>
              pure ((← instantiateMVars d.type).find? (·.isConstOf ``Lambda.LExpr.denote)).isSome
            | none => pure false
          if unread then throwError "hoare: the value is not read to the end"
        evalTactic (← `(tactic| subst $hv:ident))
        pure true)
      (fun _ => do saved.restore; pure false)
  -- The values read to the end come first: the next round then knows them, and reads the
  -- values that depend on them. Only when there is none is a value read as far as it goes.
  let mut progress := false
  for fv in hs do
    if ← readOne fv true then progress := true
  unless progress do
    for fv in hs do
      if ← readOne fv false then progress := true
  unless progress do throwError "hoare: no value to read through a denotation"

/-- Read the conditions evaluation left as they were, `h : eval F σ e = some (ttVal F)`, as far
as the values of the run are known: a clause of a callee's contract, an invariant, a guard, an
`assume`. Fails if it reads none. -/
elab "hoare_read_conditions" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let mut hs : List FVarId := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      let some (_, lhs, rhs) := ty.eq? | continue
      unless lhs.isAppOf ``Imperative.PureExpr.eval || lhs.isAppOf ``Lambda.LExpr.denoteEval do
        continue
      unless rhs.isAppOfArity ``Option.some 2 do continue
      let v := rhs.getArg! 1
      unless v.isAppOf ``Imperative.HasBool.ttVal || v.isAppOf ``Imperative.HasBool.ffVal do
        continue
      hs := hs ++ [d.fvarId]
    return hs
  -- A hypothesis is read under a name of its own, since a later one may shadow its name.
  let tmp := ownName `hcond_read
  let mut progress := false
  for fv in hs do
    let g ← getMainGoal
    let orig ← g.withContext do pure (← fv.getDecl).userName
    replaceMainGoal [← g.rename fv tmp]
    let read ← Tactic.tryCatch
      (Tactic.withoutRecover do
        evalTactic (← `(tactic| hoare_read_hyp $(mkIdent tmp):ident))
        pure true)
      (fun _ => pure false)
    if read then progress := true
    let g ← getMainGoal
    let cur ← g.withContext do pure ((← getLCtx).findFromUserName? tmp)
    if let some d := cur then replaceMainGoal [← g.rename d.fvarId orig]
  unless progress do throwError "hoare: no condition to read"

/-- The store facts `σ x = some v` of the main goal in which `v` is a variable. -/
def namedSlots : TacticM (List FVarId) := withMainContext do
  let mut hs : List FVarId := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    unless lhs.isApp && rhs.isAppOfArity ``Option.some 2 && (rhs.getArg! 1).isFVar do continue
    let σ := lhs.appFn!
    unless σ.isFVar || σ.isAppOfArity ``Imperative.dropVars 4 do continue
    unless ← isSemanticTy (← inferType σ) do continue
    hs := hs ++ [d.fvarId]
  return hs

/-- Read the value the store fact `fv : σ x = some v` names, from what the run says about the
slot `x` of `σ`: another fact about the slot, or the slot read through the run. -/
def readNamedSlot (fv : FVarId) : TacticM Bool := do
  let hStx ← withMainContext (Term.exprToSyntax (mkFVar fv))
  -- another fact about the same slot gives the value directly
  let other ← withMainContext do
    let ty := (← instantiateMVars (← fv.getDecl).type).consumeMData
    let some (_, lhs, _) := ty.eq? | return none
    for d in ← getLCtx do
      if d.isImplementationDetail || d.fvarId == fv then continue
      let dty := (← instantiateMVars d.type).consumeMData
      if let some (_, lhs', _) := dty.eq? then
        if lhs' == lhs then return some (← Term.exprToSyntax d.toExpr)
    return none
  let hv := own `hv
  Tactic.tryCatch
    (Tactic.withoutRecover do
      match other with
      | some o =>
        evalTactic (← `(tactic| (
          have $hv:ident := Option.some.inj (($hStx).symm.trans $o)
          try clear $hStx
          subst $hv:ident)))
      | none =>
        evalTactic (← `(tactic| (
          simp (config := { index := false }) (disch := hoare_disch) only
            [Strata.Hoare.Eval.UpdateState.at_self, Strata.Hoare.Eval.UpdateState.at_other_val,
             Strata.Hoare.Eval.InitState.at_self, Strata.Hoare.Eval.InitState.at_other_val,
             Strata.Hoare.Eval.dropVars_of_not_mem, Strata.Hoare.agreeExcept_read,
             Option.some.injEq] at $hStx:term
          try hoare_subst)))
      pure true)
    (fun _ => pure false)

/-- Read the values the context only names: a store fact `σ x = some v` in which `v` is a
variable, as `hoare_open_call` introduces for the value an `out` argument held before the call.
What the run says about the slot `x` of `σ` gives `v`. A fact about a slot the run says nothing
else of, as the slots of a callee's frame, stays. Fails if it reads nothing. -/
elab "hoare_read_prev" : tactic => do
  let mut progress := false
  repeat
    -- one at a time: reading a value changes the hypotheses that mention it
    let mut read := false
    for fv in ← namedSlots do
      if ← readNamedSlot fv then
        read := true
        break
    unless read do break
    progress := true
  unless progress do throwError "hoare: no named value of a slot to read"

/-- When the condition holds a call, note that the formulas of the program are typed
(`formulasTypedB p = true`): each call asks for it, for the axioms its callee sees, and it is a
fact about the program, decided once for the procedure. -/
elab "hoare_formulas_typed" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless (target.find? (·.isConstOf ``Strata.Hoare.wpCallArgs)).isSome do return
  let some hfac ← OwnHyp.factoryFact.find? | return
  let some (_, _, rhs) := (← instantiateMVars hfac.type).consumeMData.eq? | return
  let pStx ← Term.exprToSyntax (rhs.getArg! 0)
  evalTactic (← `(tactic|
    have $(own `htyped):ident :
        Core.Specification.Analysis.Program.formulasTypedB $pStx = true := by decide +kernel))

/-- Open the hypothesis `hpre` of the entry implication, `entryPre proc F ρ`. The environment `ρ`
is taken apart and its runtime factory replaced by `F`, so that every evaluation in the goal is
at `F`, which `hcore` says is over `Core.Factory`. The inputs are introduced as typed variables,
then the entry values of the outputs, the snapshots of the `inout` parameters and the `requires`
clauses, and last the axioms declared before the procedure. -/
elab "hoare_open_pre" : tactic => withMainContext do
  let ty ← OwnHyp.entry.type
  -- the environment of the entry: the variable the precondition is about
  let .fvar ρVar := ty.getAppArgs.back!
    | throwError "hoare: unexpected precondition{indentExpr ty}"
  let hpre ← OwnHyp.entry.ident
  let ρ ← withMainContext do
    let name ← mkFreshUserName `ρ
    replaceMainGoal [← (← getMainGoal).rename ρVar name]
    pure (mkIdent name)
  let σ₀ := own `σ₀
  let f := own `f
  let hF := own `hF
  let hfac := own `hfac
  let hcore := own `hcore
  let hax := own `hax
  let hwf := own `hwf
  let hreq := own `hreq
  let hold := own `hold
  let hin := own `hin
  let hout := own `hout
  let hΓ := own `hΓ
  evalTactic (← `(tactic| (
    obtain ⟨⟨$hreq:ident, $hfac:ident, $hold:ident, $hin:ident, $hout:ident, -⟩, $hax:ident,
      $hwf:ident, $hF:ident⟩ := $hpre:ident
    have $hΓ:ident := Strata.Hoare.inputs_typed $hwf:ident $hin:ident
    rcases $ρ:ident with ⟨$σ₀:ident, $f:ident⟩
    dsimp only at $hF:ident
    subst $f:ident
    try dsimp only at $hfac:ident
    have $hcore:ident := Strata.Hoare.overCore_of_entry $hfac:ident
    try dsimp only at $hwf:ident
    try dsimp only at $hΓ:ident
    try dsimp only at $hreq:ident
    try dsimp only at $hold:ident
    try dsimp only at $hout:ident
    try dsimp only at $hax:ident
    try clear $hin:ident
    hoare_typed
    hoare_typed_outputs
    hoare_old
    hoare_requires
    hoare_axioms
    hoare_functions
    hoare_formulas_typed)))

/-- Unfold the weakest preconditions of the statements. -/
syntax "hoare_unfold_wp" : tactic
macro_rules
  | `(tactic| hoare_unfold_wp) => `(tactic|
      simp only [Strata.Hoare.wpSet, Strata.Hoare.wpInit, Strata.Hoare.wpIte,
        Strata.Hoare.wpAssert, Strata.Hoare.wpAssume, Strata.Hoare.wpHavoc,
        Strata.Hoare.wpInitNondet, Strata.Hoare.wpProj, Strata.Hoare.wpLoop,
        Strata.Hoare.wpLoopN])

/-- Open the condition of a call, a goal `wpCallArgs … Q ρ`: the value of each argument is
introduced with its evaluation, then the callee frame with one store fact per formal. What the
call asks is left as goals: one per `requires` of the callee, read at the frame, and the typing
of the callee's formals. The goal that continues is `Q` at the store the call exits with: the
callee's exit store agrees with the frame outside the outputs (`hagree`), each output holds a
value named after the variable it is written to, and each `ensures` of the callee, `free` or
not, is a hypothesis `h<label>`. Every goal keeps the tag of the goal that was opened. -/
elab "hoare_open_call" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Strata.Hoare.wpCallArgs 12 do
    throwError "hoare: not the condition of a call{indentExpr t}"
  -- the goals the call leaves keep the name of this one, which holds the path to the call
  let tag ← (← getMainGoal).getTag
  let args := t.getAppArgs
  let proc := args[3]!
  let procStx ← Term.exprToSyntax proc
  let nIns := (← listElems args[4]!).length
  let nOutArgs := (← listElems args[5]!).length
  let lhs ← listElems args[6]!
  let nFormals := (← listElems args[7]!).length + (← listElems args[8]!).length
  let outF ← listElems args[9]!
  let QStx ← Term.exprToSyntax args[10]!
  let Qk := own `Qk
  let hQk := own `hQk
  let hfac ← OwnHyp.factoryFact.ident
  let hax ← OwnHyp.axioms.ident
  let σc := own `σ_call
  let σE := own `σ_exit
  let hpostE := own `hpost_exit
  let houtE := own `hout_exit
  let hagree := own `hagree
  let mk (pre : String) (i : Nat) : Ident := own (Name.mkSimple s!"{pre}{i}")
  evalTactic (← `(tactic| generalize $hQk:ident : $QStx = $Qk:ident))
  evalTactic (← `(tactic| simp only [Strata.Hoare.wpCallArgs, Strata.Hoare.forallEval,
    Strata.Hoare.forallRead, Strata.Hoare.forallUpdates, Strata.Hoare.binds, and_true, and_imp,
    true_implies]))
  for i in List.range nIns do
    evalTactic (← `(tactic| intro $(mk "arg" i):ident $(mk "harg" i):ident))
  for i in List.range nOutArgs do
    evalTactic (← `(tactic| intro $(mk "prev" i):ident $(mk "hprev" i):ident
      $(mk "hprevv" i):ident))
  evalTactic (← `(tactic| intro $σc:ident))
  for i in List.range nFormals do
    evalTactic (← `(tactic| intro $(mk "hformal" i):ident))
  evalTactic (← `(tactic| refine ⟨⟨?pre, ?fac, ?inputs_typed, ?outputs_typed, ?ax⟩, ?cont⟩))
  evalTactic (← `(tactic| case fac => assumption))
  evalTactic (← `(tactic| case ax =>
    first
      | (refine Strata.Hoare.axiomsBeforeProcedureDecl_callee ?hvis ?htyped ?hf $hax:ident
         case hf => rfl
         case hvis => decide
         case htyped => first | assumption | decide)
      | fail "hoare: the axioms visible to the callee do not follow from the caller's"))
  evalTactic (← `(tactic| case' pre =>
    refine Strata.Hoare.preAsPredicate_intro ?_
    simp only [ListMap.toList, Strata.Hoare.forall_mem_cons_elem,
      Strata.Hoare.forall_mem_nil_elem, and_true]))
  -- the continuation is the last goal
  let gs ← getGoals
  let some cont := gs.getLast? | throwError "hoare: no continuation"
  setGoals [cont]
  evalTactic (← `(tactic| intro $σE:ident $hpostE:ident $houtE:ident $hagree:ident))
  for i in List.range outF.length do
    evalTactic (← `(tactic| intro $(mk "out" i):ident $(mk "hout" i):ident $(mk "houtv" i):ident))
  for _ in lhs do
    evalTactic (← `(tactic| intro (σ' : Core.CoreStore)
      (hup : Imperative.UpdateState Core.Expression _ _ _ _)))
  -- the callee's `ensures`
  let posts ← withMainContext do
    listElems (← Term.elabTerm (← `(($procStx).spec.postconditions.toList)) none)
  let naming ← Naming.of (← getMainGoal)
  for e in posts, i in List.range posts.length do
    let (label, _) ← withMainContext (pairElems e)
    let hId := mkIdent (naming.clause (← currentLCtx) (← strLit label))
    let mem ← memProof i
    evalTactic (← `(tactic| try (
      have $hId:ident := Strata.Hoare.ensures_eval $hpostE:ident $hfac:ident $mem
      try dsimp only at $hId:ident)))
  -- the values of the outputs are values of their types, read like those of a declaration
  for i in List.range outF.length do
    let mem ← memProof i
    evalTactic (← `(tactic| try (
      have $(mk "houtty" i):ident := Strata.Hoare.callee_output_valueOfTy $houtE:ident $mem
        $(mk "hout" i):ident $(mk "houtv" i):ident)))
  evalTactic (← `(tactic| subst $hQk:ident))
  evalTactic (← `(tactic| try hoare_unfold_wp))
  let cont ← getGoals
  let mut side : List MVarId := []
  for g in gs.dropLast do
    setGoals [g]
    evalTactic (← `(tactic| try clear $hQk:ident $Qk:ident))
    side := side ++ (← getGoals)
  for g in side ++ cont do g.setTag tag
  setGoals (side ++ cont)

/-- Open a loop obligation, a goal `stepObligation …` or `exitObligation …` at the entry
environment: the environment the obligation quantifies over is taken apart, its runtime factory
replaced by `F`, its agreement with the entry store kept as `hagree`, the typed variables and
the invariants introduced as for an entry, and the body's precondition unfolded. -/
elab "hoare_open_loop" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let det := t.isAppOf ``Strata.Hoare.stepObligation || t.isAppOf ``Strata.Hoare.exitObligation
  let nondet := t.isAppOf ``Strata.Hoare.stepObligationN || t.isAppOf ``Strata.Hoare.exitObligationN
  unless det || nondet do
    throwError "hoare: not a loop obligation{indentExpr t}"
  let ρ := own `ρ
  let σ := own `σ
  let f := own `f
  let hagree := own `hagree
  let hpre := own `hpre
  let hF := own `hF
  let hΓ := own `hΓ
  let hinvs := own `hinvs
  let naming ← Naming.of (← getMainGoal)
  let hguard := mkIdent (naming.fresh (← getLCtx) "hguard")
  evalTactic (← `(tactic| simp only [Strata.Hoare.stepObligation, Strata.Hoare.exitObligation,
    Strata.Hoare.stepObligationN, Strata.Hoare.exitObligationN, Strata.Hoare.wpProj]))
  if det then
    evalTactic (← `(tactic| intro $ρ:ident $hagree:ident $hpre:ident $hguard:ident))
  else
    evalTactic (← `(tactic| intro $ρ:ident $hagree:ident $hpre:ident))
  evalTactic (← `(tactic| (
    obtain ⟨$hF:ident, $hΓ:ident, $hinvs:ident⟩ := $hpre:ident
    rcases $ρ:ident with ⟨$σ:ident, $f:ident⟩
    dsimp only at $hF:ident
    subst $f:ident
    try dsimp only at $hΓ:ident
    try dsimp only at $hinvs:ident
    try dsimp only at $hagree:ident
    try dsimp only at $hguard:ident
    hoare_typed
    hoare_invariants
    try simp only [Strata.Hoare.wpSet, Strata.Hoare.wpInit, Strata.Hoare.wpIte,
      Strata.Hoare.wpAssert, Strata.Hoare.wpAssume, Strata.Hoare.wpHavoc,
      Strata.Hoare.wpInitNondet, Strata.Hoare.wpProj, Strata.Hoare.wpLoop,
      Strata.Hoare.wpLoopN])))

/-- Whether a proposition is the branch of an `if`: an implication from a guard evaluation. -/
def isGuardBranch (e : Expr) : Bool :=
  e.isArrow && e.bindingDomain!.isAppOf ``Eq &&
    (let lhs := e.bindingDomain!.getAppArgs.getD 1 default
     lhs.isAppOf ``Imperative.PureExpr.eval || lhs.isAppOf ``Lambda.LExpr.denoteEval)

/-- Split a conjunction that is one on the surface, leaving the named predicates folded. The two
branches of an `if` are tagged `then` and `else`, the obligations of a loop `step` and `exit`;
any other split keeps the goal's tag. -/
elab "hoare_split_and" : tactic => withMainContext do
  let g ← getMainGoal
  let tag ← g.getTag
  let t₀ := (← instantiateMVars (← getMainTarget)).consumeMData
  -- `if (*)`: both branches, named like those of an `if`
  let nondetIte := t₀.isAppOf ``Strata.Hoare.wpIteNondet
  if nondetIte then evalTactic (← `(tactic| simp only [Strata.Hoare.wpIteNondet]))
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let t := t.consumeMData
  unless t.isAppOf ``And do throwError "hoare: not a conjunction{indentExpr t}"
  let ite := nondetIte || isGuardBranch (t.getAppArgs.getD 0 default)
  splitAnd
  match ← getGoals with
  | g₁ :: g₂ :: _ =>
    if ite then
      g₁.setTag (tag ++ `then)
      g₂.setTag (tag ++ `else)
    for g in [g₁, g₂] do
      let ty := (← instantiateMVars (← g.getType)).consumeMData
      if ty.isAppOf ``Strata.Hoare.stepObligation || ty.isAppOf ``Strata.Hoare.stepObligationN then
        g.setTag (tag ++ `step)
      else if ty.isAppOf ``Strata.Hoare.exitObligation || ty.isAppOf ``Strata.Hoare.exitObligationN then
        g.setTag (tag ++ `exit)
  | _ => pure ()

/-! ## Naming and cleaning the goals -/

/-- Rename the goal after the path to it. -/
elab "hoare_tag_branch" : tactic => tagPath

/-- The label of the condition a goal checks: the label argument of the captured condition
(`clauseArg`, `condArg`, or the event argument written out), else the first string literal in
the goal. -/
def goalLabel? (ty : Expr) : Option String :=
  let arg? := ty.find? fun t =>
    (t.isAppOf ``Strata.Hoare.clauseArg && t.getAppNumArgs == 3) ||
    (t.isAppOf ``Strata.Hoare.condArg && t.getAppNumArgs == 4) ||
    (t.isAppOf ``Imperative.EventArg.mk && t.getAppNumArgs == 6)
  match arg? with
  | some t =>
    if t.isAppOf ``Imperative.EventArg.mk then firstStrLit? (t.getArg! 3)
    else firstStrLit? (t.getArg! 1)
  | none => firstStrLit? ty

/-- The name of the condition the goal `g` checks: its label. An invariant without a label is
`inv_<i>`, the `i`-th invariant of its loop, as its hypothesis is `hinv_<i>`; `index?` is its
position in the list, from zero. Another condition without a label has no name. -/
def clauseGoalName (g : MVarId) (index? : Option Nat) : MetaM (Option String) := do
  let ty ← instantiateMVars (← g.getType)
  let naming ← Naming.of g
  return match goalLabel? ty, index? with
    | some "", some i => some s!"inv_{i + 1}"
    | some "", none => none
    | l, _ => l.map (clauseName naming.written)

/-- Name the goal after its path and the label of its condition. -/
elab "hoare_tag_clause" : tactic => do
  tagClause (← clauseGoalName (← getMainGoal) none)

/-- Split the goal `∀ c ∈ [c₁, …, cₙ], P c` into the goals `P cᵢ`, in the order of the list. Each
goal is named as it is made, after its path and its clause. So the number of an invariant
without a label is its position in the list, as for its hypothesis, whatever becomes of the
other goals. -/
elab "hoare_split_clauses" : tactic => do
  let g₀ ← getMainGoal
  let others := (← getGoals).drop 1
  let tag ← g₀.getTag
  let mut clauses : Array MVarId := #[]
  let mut rest := g₀
  let mut i := 0
  repeat
    setGoals [rest]
    let split ← Tactic.tryCatch
      (Tactic.withoutRecover do
        evalTactic (← `(tactic| refine Strata.Hoare.forall_mem_cons_elem.mpr ⟨?_, ?_⟩))
        pure true)
      (fun _ => pure false)
    unless split do break
    let [head, tail] ← getGoals
      | throwError "hoare: unexpected goals after splitting a list of clauses"
    head.setTag tag
    tail.setTag tag
    setGoals [head]
    evalTactic (← `(tactic| try simp only [false_implies, implies_true, true_implies]))
    if let [head] ← getGoals then
      tagClause (← clauseGoalName head (some i))
      clauses := clauses.push (← getMainGoal)
    rest := tail
    i := i + 1
  setGoals [rest]
  Tactic.tryCatch
    (Tactic.withoutRecover do
      evalTactic (← `(tactic| exact Strata.Hoare.forall_mem_nil_elem.mpr trivial)))
    (fun _ => do
      throwError "hoare: the clauses are not a list that is written out{
        indentExpr (← rest.getType)}")
  setGoals (clauses.toList ++ others)

/-- Drop what the lifting has consumed: store facts, evaluations, state updates, typing of
arbitrary values, trivial hypotheses, the facts about the runtime factory, the entry values of
the outputs and the semantic objects nothing refers to any more. A condition that was not read is
kept as its evaluation. -/
elab "hoare_clear" : tactic => do
  let heads : List Name := [``Imperative.UpdateState, ``Imperative.InitState,
    ``Imperative.HasVal.valueOfTy, ``Imperative.HasVal.valueOfStoredTy,
    ``Imperative.WellFormedStore,
    ``Core.Logic.Hoare.Procedure.preAsPredicate, ``Core.Logic.Hoare.Procedure.oldInoutAsPredicate,
    ``Core.Logic.Hoare.Procedure.inputAsPredicate, ``Strata.Hoare.typedVars,
    ``Strata.Hoare.loopInv, ``Strata.Hoare.ClauseHolds, ``Strata.Hoare.agreeExcept,
    ``Strata.Hoare.Eval.OverCore, ``Core.Specification.AxiomsBeforeProcedureDecl,
    ``Core.Logic.Hoare.Procedure.outputAsPredicate, ``Core.Logic.Hoare.Procedure.contractPost,
    ``Strata.Hoare.calleeEnsures,
    ``Imperative.HasVal.value, ``Imperative.SemanticStore, ``Core.CoreStore, ``Imperative.Env,
    ``Lambda.ModeledFactory, ``Imperative.PureExpr.Factory,
    ``Core.Logic.InitEnvWFParams, ``Imperative.Logic.InitEnvWFParams,
    ``Lambda.SemValue, ``Imperative.PureExpr.Val, ``Core.Logic.DenoteValuation,
    ``Strata.Hoare.EntryValue]
  let eqHeads : List Name := [``Imperative.Env.store, ``Imperative.Env.factory,
    ``Imperative.PureExpr.eval, ``Lambda.LExpr.denoteEval, ``Lambda.ModeledFactory.factory,
    ``Core.Specification.Analysis.Program.formulasTypedB]
  -- the entry values of the outputs: the values the notes are about
  let entries ← (← getMainGoal).withContext do
    let mut entries : Array FVarId := #[]
    for d in ← getLCtx do
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``Strata.Hoare.EntryValue 2 then
        if let .fvar x := ty.getArg! 1 then entries := entries.push x
    return entries
  clearNoise fun d => do
    let ty ← instantiateMVars d.type
    -- a store fact `σ x = some v` about a store variable
    if let some (_, lhs, _) := ty.eq? then
      if let .fvar f := lhs.getAppFn then
        let fty ← instantiateMVars (← f.getDecl).type
        if fty.isConstOf ``Core.CoreStore || fty.isAppOf ``Imperative.SemanticStore then
          return true
    -- the entry value of an output, when nothing mentions it
    if entries.contains d.fvarId then return true
    -- a condition the lifting could not read is still a fact about the run
    if let some (_, _, rhs) := ty.eq? then
      if rhs.isAppOfArity ``Option.some 2 then
        let v := rhs.getArg! 1
        if v.isAppOf ``Imperative.HasBool.ttVal || v.isAppOf ``Imperative.HasBool.ffVal then
          return false
    noiseByHead heads eqHeads d

/-! ## Goals without the model

A condition the lifting has read is a proposition over `Int`, `Bool`, the bitvectors, the values
of the other types in the model, and the model's interpretation of the operators that are not
built in. `hoare_abstract` generalizes it over the model: each of those types becomes a type
variable, each of those operators a function variable named after it. The goal that is left is
about uninterpreted types and functions, which a first-order prover reads, and its terms can be
written in a proof. -/

/-- The name of a Core type, as an identifier. -/
partial def tyName (T : Expr) : MetaM String := do
  let T ← whnf T
  match T.getAppFnArgs with
  | (``Lambda.LMonoTy.tcons, #[n, args]) =>
    let n ← strLit n
    let args ← (← listElems args).mapM tyName
    return "_".intercalate (n :: args)
  | (``Lambda.LMonoTy.bitvec, #[n]) =>
    let some k ← (Meta.evalNat n).run | return "bv"
    return s!"bv{k}"
  | _ => throwError "hoare: unexpected type{indentExpr T}"

/-- The model's types and operators a goal mentions. -/
structure Found where
  /-- The Core types that stay abstract, and the type each is in the model. -/
  sorts : Array (Expr × Expr) := #[]
  /-- The operators: name, the Core type of the operator, and the operator in the model. -/
  ops : Array (String × Expr × Expr) := #[]

/-- Whether a Core type is read as a Lean type (`int`, `bool`, a bitvector, a function type of
such), and otherwise the types under it that stay abstract. -/
partial def leafTys (T : Expr) : MetaM (List Expr) := do
  let T ← whnf T
  match T.getAppFnArgs with
  | (``Lambda.LMonoTy.tcons, #[n, args]) =>
    let n ← strLit n
    if n == "int" || n == "bool" then return []
    if n == "arrow" then
      let args ← listElems args
      return (← args.mapM leafTys).flatten
    return [T]
  | (``Lambda.LMonoTy.bitvec, _) => return []
  | _ => throwError "hoare: unexpected type{indentExpr T}"

/-- The Core type `T` of `LMonoTy.substTyVars vt T`. -/
def sortTy? (s : Expr) : Option Expr :=
  if s.isAppOfArity ``Lambda.LMonoTy.substTyVars 2 then some (s.getArg! 1) else none

/-- The pieces of a type of the model, written `TyDenote tc vt T` or
`SortDenote tc (T.substTyVars vt)`: the interpretation of the type constructors, the valuation of
the type variables and the Core type. -/
def modelTy? (t : Expr) : Option (Expr × Expr × Expr) :=
  if t.isAppOfArity ``Lambda.TyDenote 3 then some (t.getArg! 0, t.getArg! 1, t.getArg! 2)
  else if t.isAppOfArity ``Lambda.SortDenote 2 then
    let s := t.getArg! 1
    if s.isAppOfArity ``Lambda.LMonoTy.substTyVars 2 then
      some (t.getArg! 0, s.getArg! 0, s.getArg! 1)
    else none
  else none

/-- Collect the model's types and operators in `e`. -/
def collect (e : Expr) : MetaM Found := do
  let (_, found) ← (e.forEach' fun t => do
    if let some (tc, vt, T) := modelTy? t then
      for S in ← leafTys T do
        unless (← get).sorts.any (·.1 == S) do
          let ty := mkApp3 (mkConst ``Lambda.TyDenote) tc vt S
          modify fun f => { f with sorts := f.sorts.push (S, ty) }
      return true
    if t.isAppOf ``Lambda.Interp.opInterp && t.getAppNumArgs ≥ 6 then
      let args := t.getAppArgs
      let head := mkAppN t.getAppFn (args.extract 0 6)
      if let (.lit (.strVal name), some T) := (args[4]!, sortTy? args[5]!) then
        unless (← get).ops.any (fun o => o.1 == name && o.2.1 == T) do
          modify fun f => { f with ops := f.ops.push (name, T, head) }
    return true : StateT Found MetaM Unit).run {}
  return found

/-- The Lean type a Core type is read as, given the variables of the abstract types. -/
partial def absTy (sorts : Array (Expr × Expr)) (T : Expr) : MetaM Expr := do
  let T ← whnf T
  match T.getAppFnArgs with
  | (``Lambda.LMonoTy.tcons, #[n, args]) =>
    let n ← strLit n
    if n == "int" then return mkConst ``Int
    if n == "bool" then return mkConst ``Bool
    if n == "arrow" then
      let [a, b] ← listElems args | throwError "hoare: unexpected type{indentExpr T}"
      return ← mkArrow (← absTy sorts a) (← absTy sorts b)
    let some (_, v) := sorts.find? (·.1 == T) | throwError "hoare: unexpected type{indentExpr T}"
    return v
  | (``Lambda.LMonoTy.bitvec, #[n]) => return mkApp (mkConst ``BitVec) n
  | _ => throwError "hoare: unexpected type{indentExpr T}"

/-- Replace the model's types and operators in `e` by the variables. -/
partial def replace (sorts : Array (Expr × Expr)) (ops : Array (String × Expr × Expr))
    (e : Expr) : MetaM Expr := do
  let conv := [``Strata.Hoare.Denote.toInt, ``Strata.Hoare.Denote.toBool,
    ``Strata.Hoare.Denote.ofInt, ``Strata.Hoare.Denote.ofBool]
  Meta.transform e (pre := fun t => do
    if let some (_, _, T) := modelTy? t then
      return .done (← absTy sorts T)
    if conv.any (t.isAppOfArity · 3) then
      return .visit t.appArg!
    if t.isAppOfArity ``Strata.Hoare.Denote.arg 4 then
      return .visit t.appArg!
    if t.isAppOf ``Lambda.Interp.opInterp && t.getAppNumArgs ≥ 6 then
      let args := t.getAppArgs
      if let (.lit (.strVal name), some T) := (args[4]!, sortTy? args[5]!) then
        if let some (_, _, v) := ops.find? (fun o => o.1 == name && o.2.1 == T) then
          let rest ← (args.extract 6 args.size).mapM (replace sorts ops)
          return .done (mkAppN v rest)
    return .continue)

/-- Turn the model's operators and types in the goal into local variables: an operator becomes a
function variable named after it, a type other than `int`, `bool` and the bitvectors a type
variable with a `Nonempty` instance. What is left mentions no model, so it is a goal about
uninterpreted functions and types. -/
elab "hoare_abstract" : tactic => withMainContext do
  let some fDecl ← OwnHyp.factory.find? | return
  let g ← getMainGoal
  let (reverted, g) ← g.revertAfter fDecl.fvarId
  let abstracted ← g.withContext do
    let G ← instantiateMVars (← g.getType)
    let found ← collect G
    if found.sorts.isEmpty && found.ops.isEmpty then return none
    -- the operators' types mention abstract types as well
    let mut sorts := found.sorts
    for (_, T, head) in found.ops do
      for S in ← leafTys T do
        unless sorts.any (·.1 == S) do
          -- the model's type of `S`, from the model and the valuation of the operator
          let tc ← mkAppM ``Lambda.Interp.tcInterp #[head.getArg! 3]
          let vt := (head.getArg! 5).getArg! 0
          sorts := sorts.push (S, ← mkAppM ``Lambda.TyDenote #[tc, vt, S])
    let sortNames ← sorts.mapM fun (T, _) => do pure (Name.mkSimple (← tyName T))
    let mut opNames : Array Name := #[]
    for (name, _, _) in found.ops do
      let base := name.splitOn "." |>.foldl (fun n s => Name.str n s) Name.anonymous
      let mut n := base
      let mut k := 1
      while opNames.contains n do
        k := k + 1
        n := base.appendAfter s!"_{k}"
      opNames := opNames.push n
    -- the goal over variables for the types and the operators
    let sortDecls : Array (Name × BinderInfo × (Array Expr → TacticM Expr)) :=
      sortNames.map fun n => (n, .default, fun _ => pure (mkSort (.succ .zero)))
    let G' ← withLocalDecls sortDecls fun τs => do
      let sortVars := (sorts.zip τs).map fun ((T, _), τ) => (T, τ)
      let instDecls : Array (Name × BinderInfo × (Array Expr → TacticM Expr)) :=
        τs.map fun τ => (`inst, .instImplicit, fun _ => mkAppM ``Nonempty #[τ])
      withLocalDecls instDecls fun insts => do
        let opDecls : Array (Name × BinderInfo × (Array Expr → TacticM Expr)) :=
          (found.ops.zip opNames).map fun ((_, T, _), n) => (n, .default, fun _ => absTy sortVars T)
        withLocalDecls opDecls fun fs => do
          let opVars := (found.ops.zip fs).map fun ((name, T, _), f) => (name, T, f)
          let body ← replace sortVars opVars G
          if body.containsFVar fDecl.fvarId then
            -- a smallest term that still mentions the model
            let piece (t : Expr) : Bool := t.isFVar ||
              [``Lambda.ModeledFactory.factory, ``Lambda.ModeledFactory.model,
               ``Lambda.ModeledFactory.tyVarVal, ``Lambda.Interp.tcInterp].any t.isAppOf
            let culprit := body.find? fun t => t.containsFVar fDecl.fvarId && !piece t &&
              !(t.getAppArgs.any fun a => a.containsFVar fDecl.fvarId && !piece a) &&
              !t.isForall && !t.isLambda && !t.isMData
            throwError "hoare: the goal mentions the model outside its operators and types\
              {indentExpr (culprit.getD body)}"
          let G' ← mkForallFVars (τs ++ insts ++ fs) body
          check G'
          return G'
    let m ← mkFreshExprSyntheticOpaqueMVar G' (← g.getTag)
    -- the model's types are inhabited, and its operators are functions of these types
    let fStx ← Term.exprToSyntax fDecl.toExpr
    let mut vals : Array Expr := sorts.map (·.2)
    for (_, ty) in sorts do
      let stx ← `(⟨@default _ (@Lambda.SortDenote.instInhabited _ ($fStx).model.allInhabited _)⟩)
      vals := vals.push (← Tactic.elabTermEnsuringType stx (← mkAppM ``Nonempty #[ty]))
    vals := vals ++ found.ops.map (·.2.2)
    let proof := mkAppN m vals
    unless ← isDefEq (← inferType proof) G do
      throwError "hoare: the abstraction does not give back the goal"
    g.assign proof
    return some (m.mvarId!, sortNames.toList ++ sorts.toList.map (fun _ => `inst) ++ opNames.toList)
  match abstracted with
  | none =>
    let (_, g) ← g.introNP reverted.size
    replaceMainGoal [g]
  | some (m, names) =>
    let (_, m) ← m.introN names.length names
    let (_, m) ← m.introNP reverted.size
    let m ← m.tryClear fDecl.fvarId
    replaceMainGoal [m]

/-! ## The final goals

After the run is evaluated, a goal is one of three things: the contract's postcondition, a loop
invariant to re-establish, or one captured condition (an `assert`). Each ends in condition
goals, read by `hoare_clause_goal`. -/

/-- Read one named condition goal: it holds in every world once it evaluates to `true`, which is
read as a proposition over Lean values. A `free` clause is not checked: its goal is closed. -/
syntax "hoare_clause_goal" : tactic
macro_rules
  | `(tactic| hoare_clause_goal) => `(tactic| first
      | (intro (h : Core.Procedure.CheckAttr.Free = Core.Procedure.CheckAttr.Default)
         cases h)
      | (try intro (_ : _ = Core.Procedure.CheckAttr.Default)
         try refine Strata.Hoare.clause_intro (by first | assumption | rfl) ?_
         try dsimp only [Strata.Hoare.condArg, Strata.Hoare.clauseArg]
         try hoare_read_goal
         hoare_unfreeze
         try hoare_seq_facts
         try hoare_clear))

/-- The contract's postcondition: one goal per non-free `ensures`. -/
syntax "hoare_post_contract" : tactic
macro_rules
  | `(tactic| hoare_post_contract) => `(tactic| (
      refine Strata.Hoare.contractPost_intro ?_
      try simp only [ListMap.toList]
      hoare_split_clauses
      all_goals hoare_clause_goal))

/-- The typed variables of a loop invariant, from the store facts of the run: one binding per
variable, read through the updates by `hoare_disch`. A variable whose binding the run does not
determine is left as a goal. -/
syntax "hoare_post_typed" : tactic
macro_rules
  | `(tactic| hoare_post_typed) => `(tactic| (
      simp only [Strata.Hoare.typedVars, Strata.Hoare.forall_mem_cons_pair,
        Strata.Hoare.forall_mem_nil_pair, and_true]
      repeat' first
        | hoare_split_and
        | exact Strata.Hoare.typed_of_int (by hoare_disch)
        | exact Strata.Hoare.typed_of_bool (by hoare_disch)
        | exact Strata.Hoare.typed_of_sort (by hoare_disch) rfl
        | fail "hoare: the binding is not determined"))

/-- The clauses of a loop invariant: one goal per `invariant`. -/
syntax "hoare_post_clauses" : tactic
macro_rules
  | `(tactic| hoare_post_clauses) => `(tactic| (
      hoare_split_clauses
      all_goals hoare_clause_goal))

/-- A loop invariant to re-establish: the runtime factory, the typed variables, the clauses. The
two goals `loopInv_intro` leaves are handled by position, the clauses first so that the typed
goal is the last one when its turn comes. -/
syntax "hoare_post_inv" : tactic
macro_rules
  | `(tactic| hoare_post_inv) => `(tactic| (
      refine Strata.Hoare.loopInv_intro (by first | assumption | rfl) ?_ ?_
      rotate_left 1
      focus hoare_post_clauses
      rotate_right 1
      focus hoare_post_typed))

/-- The frame of a loop body: the store it ends in agrees with the store it started from
outside the write set. Each update, declaration or projection of the run is on a name of the
write set, read backwards to the agreement the body started with; an inner loop's agreement
is on a smaller write set. -/
syntax "hoare_post_frame" : tactic
macro_rules
  | `(tactic| hoare_post_frame) => `(tactic| (
      repeat' first
        | assumption
        | exact Strata.Hoare.agreeExcept_refl _ _
        | (apply Strata.Hoare.agreeExcept_trans (Strata.Hoare.agreeExcept_dropVars ?hDM _)
           case hDM => decide)
        | (apply Strata.Hoare.agreeExcept_trans (Strata.Hoare.agreeExcept_update ?hup ?hy)
           case hup => assumption
           case hy => decide)
        | (apply Strata.Hoare.agreeExcept_trans (Strata.Hoare.agreeExcept_init ?hini ?hy)
           case hini => assumption
           case hy => decide)
        | (apply Strata.Hoare.agreeExcept_trans (Strata.Hoare.agreeExcept_mono ?hin ?hsub)
           case hin => assumption
           case hsub => decide)))

/-- The typing of a callee's formals at its frame: each formal is bound to the value of its
argument, whose sort is the formal's type. A binding whose value was not read is left. -/
syntax "hoare_post_formals" : tactic
macro_rules
  | `(tactic| hoare_post_formals) => `(tactic| (
      first
        | refine Strata.Hoare.inputAsPredicate_intro ?_
        | refine Strata.Hoare.outputAsPredicate_intro ?_
      simp only [ListMap.toList, Strata.Hoare.forall_mem_cons_pair,
        Strata.Hoare.forall_mem_nil_pair, and_true]
      repeat' apply And.intro
      all_goals first
        | exact Strata.Hoare.slot_typed_int (by assumption)
        | exact Strata.Hoare.slot_typed_bool (by assumption)
        | exact Strata.Hoare.slot_typed_sort (by assumption) rfl
        | skip))

/-- Read a final goal, by what it is: the contract's postcondition, a loop invariant to
re-establish, the frame of a loop body, the typing of a callee's formals, or one condition. A
frame the run does not close is left as a condition. -/
elab "hoare_post" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isAppOf ``Core.Logic.Hoare.Procedure.contractPost then
    evalTactic (← `(tactic| hoare_post_contract))
  else if t.isAppOf ``Strata.Hoare.loopInv then
    evalTactic (← `(tactic| hoare_post_inv))
  else if t.isAppOf ``Strata.Hoare.agreeExcept then
    evalTactic (← `(tactic| first
      | (hoare_post_frame; done)
      | (hoare_tag_clause; hoare_clause_goal)))
  else if t.isAppOf ``Core.Logic.Hoare.Procedure.inputAsPredicate ||
      t.isAppOf ``Core.Logic.Hoare.Procedure.outputAsPredicate then
    evalTactic (← `(tactic| hoare_post_formals))
  else
    evalTactic (← `(tactic| (hoare_tag_clause; hoare_clause_goal)))

/-! ## The pipeline -/

/-- Run `tac` on every goal. A goal on which `tac` fails stays, and the error of `tac` on it is
reported, so that a mistake in `tac` is not read as a goal it could not close. -/
elab "hoare_finish " tac:tacticSeq : tactic => do
  let mut left : Array MVarId := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    let saved ← saveState
    try
      -- Without recovery: an error in `tac` is caught here, not turned into a closed goal.
      Tactic.withoutRecover (evalTactic tac)
      left := left ++ (← getUnsolvedGoals)
    catch e =>
      saved.restore
      logException e
      left := left.push g
  setGoals left.toList

/-- Introduce the condition of a branch, `eval F σ c = some _`, as `hguard`. -/
elab "hoare_intro_guard" : tactic => withMainContext do
  let naming ← Naming.of (← getMainGoal)
  let hguard := mkIdent (naming.fresh (← getLCtx) "hguard")
  evalTactic (← `(tactic| intro ($hguard:ident : Core.Expression.eval _ _ _ = some _)))

/-- What a verification condition asks next, read off its shape. -/
inductive VcStep where
  /-- `∀ σ' v, eval … = some v → UpdateState … → …`: an assignment. -/
  | assign
  /-- `∀ σ' v, eval … = some v → InitState … → …`: a declaration with a value. -/
  | declare
  /-- `∀ σ' v, UpdateState … → valueOfStoredTy … → …`: a `havoc`. -/
  | havoc
  /-- `∀ σ' v, InitState … → valueOfTy … → …`: a declaration without a value. -/
  | declareAny
  /-- `eval … = some _ → …`: the condition of a branch. -/
  | guard
  /-- `(∃ world, …) → …`: an `assume`. -/
  | assume
  /-- The obligation of a loop. -/
  | loop
  /-- The condition of a call. -/
  | call
  /-- A conjunction. -/
  | split
  /-- The weakest precondition of a statement, still folded. -/
  | unfold
  /-- A condition to read: nothing to open. -/
  | done

/-- The step a condition asks next. -/
def vcStep (t : Expr) : MetaM VcStep := do
  let t := (← whnfCore t).consumeMData
  if [``Strata.Hoare.stepObligation, ``Strata.Hoare.exitObligation,
      ``Strata.Hoare.stepObligationN, ``Strata.Hoare.exitObligationN].any t.isAppOf then
    return .loop
  if t.isAppOfArity ``Strata.Hoare.wpCallArgs 12 then return .call
  if t.isAppOf ``Strata.Hoare.wpIteNondet then return .split
  if [``Strata.Hoare.wpSet, ``Strata.Hoare.wpInit, ``Strata.Hoare.wpIte, ``Strata.Hoare.wpAssert,
      ``Strata.Hoare.wpAssume, ``Strata.Hoare.wpHavoc, ``Strata.Hoare.wpInitNondet,
      ``Strata.Hoare.wpProj, ``Strata.Hoare.wpLoop, ``Strata.Hoare.wpLoopN].any t.isAppOf then
    return .unfold
  let isEval (e : Expr) : Bool :=
    match e.consumeMData.eq? with
    | some (_, lhs, _) =>
      lhs.isAppOf ``Imperative.PureExpr.eval || lhs.isAppOf ``Lambda.LExpr.denoteEval
    | none => false
  if let .forallE _ d b _ := t then
    if !b.hasLooseBVars then
      -- an implication
      if isEval d then return .guard
      if d.consumeMData.isAppOfArity ``Exists 2 then return .assume
    else if let .forallE _ _ (.forallE _ p₁ (.forallE _ p₂ _ _) _) _ := b then
      -- `∀ σ' v, p₁ → p₂ → …`
      let p₁ := p₁.consumeMData
      let p₂ := p₂.consumeMData
      if isEval p₁ && p₂.isAppOf ``Imperative.UpdateState then return .assign
      if isEval p₁ && p₂.isAppOf ``Imperative.InitState then return .declare
      if p₁.isAppOf ``Imperative.UpdateState && p₂.isAppOf ``Imperative.HasVal.valueOfStoredTy then
        return .havoc
      if p₁.isAppOf ``Imperative.InitState && p₂.isAppOf ``Imperative.HasVal.valueOfTy then
        return .declareAny
  if (← whnfR t).consumeMData.isAppOf ``And then return .split
  return .done

/-- Open the condition `g` step by step, each step the one its shape asks (`vcStep`), down to
the conditions to read. A step that fails is an error: the condition has the shape of the step,
so the failure is not a sign that another step applies. -/
partial def openVc (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let step ← vcStep (← instantiateMVars (← g.getType))
  let tac : TSyntax `tactic ← match step with
    | .assign => `(tactic| intro (σ' : Core.CoreStore) (v : Core.Expression.Val)
        (hev : Core.Expression.eval _ _ _ = some _)
        (hup : Imperative.UpdateState Core.Expression _ _ _ _))
    | .declare => `(tactic| intro (σ' : Core.CoreStore) (v : Core.Expression.Val)
        (hev : Core.Expression.eval _ _ _ = some _)
        (hini : Imperative.InitState Core.Expression _ _ _ _))
    | .havoc => `(tactic| intro (σ' : Core.CoreStore) (v : Core.Expression.Val)
        (hup : Imperative.UpdateState Core.Expression _ _ _ _)
        (hty : Imperative.HasVal.valueOfStoredTy (P := Core.Expression) _ _ _ _))
    | .declareAny => `(tactic| intro (σ' : Core.CoreStore) (v : Core.Expression.Val)
        (hini : Imperative.InitState Core.Expression _ _ _ _)
        (hty : Imperative.HasVal.valueOfTy (P := Core.Expression) _ _ _))
    | .guard => `(tactic| hoare_intro_guard)
    | .assume => `(tactic| intro (hassume : ∃ _, _))
    | .loop => `(tactic| hoare_open_loop)
    | .call => `(tactic| hoare_open_call)
    | .split => `(tactic| hoare_split_and)
    | .unfold => `(tactic| hoare_unfold_wp)
    | .done => return [g]
  setGoals [g]
  Tactic.withoutRecover (evalTactic tac)
  let mut out := []
  for g' in ← getUnsolvedGoals do
    out := out ++ (← openVc g')
  return out

/-- Introduce a verification condition, the entry implication, and open it into one goal per
condition: each statement of the run is introduced, each loop obligation and each call opened,
each conjunction split. -/
elab "hoare_vcs" : tactic => do
  let ρ := own `ρ
  let hpre := own `hpre
  evalTactic (← `(tactic| (
    intro $ρ:ident $hpre:ident
    hoare_open_pre
    try hoare_unfold_wp)))
  match ← getUnsolvedGoals with
  | g :: rest => setGoals ((← openVc g) ++ rest)
  | [] => pure ()

/-- Evaluate the run's stores and read the conditions, leaving goals over Lean values. The
steps are repeated until none of them reads anything more: a value one statement assigns is a
variable until it is evaluated and substituted, and only then can the next statement's reading
of it evaluate; the value of a `havoc` is read once the value it replaces is known; a condition
is read once its variables are, and what it says may be what a later statement needs, a divisor
that is not zero. So the order of the steps does not decide what is read. At the end each goal
is generalized over the model (`hoare_abstract`). -/
syntax "hoare_lift" : tactic
macro_rules
  | `(tactic| hoare_lift) => `(tactic| (
      hoare_tag_branch
      try hoare_subst
      hoare_assume
      repeat first
        | (hoare_eval at *; try hoare_subst)
        | hoare_nondet_values
        | hoare_read_prev
        | hoare_denote_values
        | hoare_read_conditions
      hoare_post <;> (try with_reducible assumption) <;> hoare_unfreeze <;> (try hoare_abstract)))

end Strata.Hoare
