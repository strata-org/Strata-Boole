/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Lean.Elab.Tactic
import StrataBoole.HoareLogic.Hoare.Contract
import StrataBoole.HoareLogic.Hoare.Call
import StrataBoole.HoareLogic.Lift.Names

/-! # The tactics

* `hoare_wp` walks a statement list with the `wp`-form rules, synthesizing every intermediate
  assertion by unification and discharging the structural side conditions (the declared names,
  the write set, `exitsCoveredByBlocks`) on the concrete AST. At a `while` it builds the
  invariant predicate from the program's `invariant` clauses and reads the body's write set
  (`hoare_loop`); the body is verified under its entry store. It stops at a statement no rule
  covers, leaving that goal open.
* `hoare_contract` opens `Procedure.contractTriple`: the runtime factory `F` of the entry, the
  two blocks around the body, then `hoare_wp`, so that what is left is the implication from
  `entryPre` to the synthesized precondition, which contains the preservation and exit
  obligations of each loop at the loop's entry.
* `hoare_vcs` introduces that implication statement by statement, opens each loop obligation it
  meets (`hoare_open_loop`) and splits the conjunctions the rules leave, so that each
  verification condition is its own goal with the run's store facts as hypotheses; a variable
  the loop does not write is read through the agreement with the entry store (`hagree`).
* `hoare_lift` evaluates the stores and reads the conditions, leaving goals over `Int` and
  `Bool`.

Typical use: `hoare_contract <;> hoare_vcs <;> hoare_lift <;> omega`.

The names in the goals come from the program: `hoare_typed` introduces each integer or Boolean
variable as an `Int` or a `Bool` named like the variable, `hoare_requires` and
`hoare_invariants` lift each clause into a hypothesis named after its label, and the goal tags
read `then.<label>`, `else.<label>`, `step.<label>` (an invariant preserved by the body) and
`exit.<label>` (a condition after a loop), as `StrataBoole/HoareLogic/Lift/Names.lean` defines
them. This file is not a `module`, so its elaborators need no `meta` phase annotations. -/

namespace Strata.Hoare

open Lean Elab Tactic Meta Strata.Lift

/-! ## Reading the goal -/

/-- The statement list of a goal `Triple π params Pre ss Post factory`. -/
def tripleStmts : TacticM Expr := do
  let ty ← instantiateMVars (← getMainTarget)
  unless ty.isAppOfArity ``Core.Logic.Hoare.Triple 6 do
    throwError "hoare: not a triple{indentExpr ty}"
  return ty.getArg! 3

/-- The runtime factory of the entry: the hypothesis `F` that `hoare_contract` introduces. -/
def runtimeFactory : TacticM Expr := do
  let some decl := (← getLCtx).findFromUserName? `F
    | throwError "hoare: no runtime factory `F` in the context; open the contract with \
        `hoare_contract`"
  return decl.toExpr

/-! ## Loops

`while_wp_frame` takes the invariant as a predicate and the body's write set. `hoare_loop` reads
both off the loop statement in the goal: the invariant is `loopInv`, the program's `invariant`
clauses together with a typed binding for every variable the body writes and the loop mentions
without declaring; the write set is what the body assigns, havocs or declares at any depth. A
variable outside the write set keeps its entry value through the loop, so the obligations after
and inside the loop know everything the entry knew about it. -/

/-- The free variables of an expression with their type annotations, after reduction. -/
partial def fvarsOf (e : Expr) : MetaM (List (Expr × Expr)) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Lambda.LExpr.const, _) | (``Lambda.LExpr.bvar, _) | (``Lambda.LExpr.op, _) => return []
  | (``Lambda.LExpr.fvar, #[_, _, x, ty]) =>
    let ty ← whnf ty
    match ty.getAppFnArgs with
    | (``Option.some, #[_, ty]) => return [(x, ty)]
    | _ => return []
  | (``Lambda.LExpr.app, #[_, _, f, a]) => return (← fvarsOf f) ++ (← fvarsOf a)
  | (``Lambda.LExpr.eq, #[_, _, a, b]) => return (← fvarsOf a) ++ (← fvarsOf b)
  | (``Lambda.LExpr.ite, #[_, _, c, t, f]) =>
    return (← fvarsOf c) ++ (← fvarsOf t) ++ (← fvarsOf f)
  | (``Lambda.LExpr.abs, #[_, _, _, _, b]) => fvarsOf b
  | (``Lambda.LExpr.quant, #[_, _, _, _, _, tr, b]) => return (← fvarsOf tr) ++ (← fvarsOf b)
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
        | (``Imperative.Cmd.assert, #[_, _, e, _]) | (``Imperative.Cmd.assume, #[_, _, e, _])
        | (``Imperative.Cmd.cover, #[_, _, e, _]) => vars := vars ++ (← fvarsOf e)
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
`written` that the loop mentions and does not declare, each once, in order of first
occurrence. A variable the body does not write needs no binding: the frame keeps
its entry value. -/
def loopGamma (loop : Expr) (written : List String) : TacticM Expr := do
  let (vars, decls) ← stmtsVars (← mkListLit (← inferType loop) [loop])
  let identTy ← Term.elabType (← `(Core.Expression.Ident))
  let monoTy := mkConst ``Lambda.LMonoTy
  let mut seen : List String := []
  let mut elems : List Expr := []
  for (x, ty) in vars do
    let name ← identName x
    if seen.contains name || decls.contains name || !written.contains name then continue
    seen := seen ++ [name]
    elems := elems ++ [mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) identTy monoTy x ty]
  mkListLit (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) identTy monoTy) elems

/-- Apply `while_wp_frame` to a goal `Triple π params Pre [while …] Post`, with the invariant
`loopInv F Γ inv`, the declared names and the write set read off the statement. The body's
triple is left for the driver, under its entry store `σ₀`. -/
elab "hoare_loop" : tactic => withMainContext do
  let ss ← tripleStmts
  let [s] ← listElems ss | throwError "hoare: not a single statement"
  let s ← whnf s
  let (``Imperative.Stmt.loop, #[_, _, g, _, invs, body, _]) := s.getAppFnArgs
    | throwError "hoare: not a loop"
  let nondet := (← whnf g).isAppOf ``Imperative.ExprOrNondet.nondet
  let D ← declaredNames body
  let M ← writtenNames body
  let Γ ← loopGamma s (← M.mapM fun x => (identName x : MetaM String))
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
elab "hoare_block" : tactic => withMainContext do
  let ss ← tripleStmts
  let [s] ← listElems ss | throwError "hoare: not a single statement"
  let s ← whnf s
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
elab "hoare_ite" : tactic => withMainContext do
  let ss ← tripleStmts
  let [s] ← listElems ss | throwError "hoare: not a single statement"
  let s ← whnf s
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

/-- Apply the call rule to a goal `Triple π params Pre [call …] Post`. The callee is looked up
in the program, and the call's arguments and the callee's formals are computed here, so that the
precondition speaks of one value per argument. The callee must have no body and no `inout`
parameter, and no function may be declared between it and the caller. -/
elab "hoare_call" : tactic => withMainContext do
  let ss ← tripleStmts
  let [s] ← listElems ss | throwError "hoare: not a single statement"
  let s ← whnf s
  let (``Imperative.Stmt.cmd, #[_, _, c]) := s.getAppFnArgs | throwError "hoare: not a call"
  let c ← whnf c
  let (``Imperative.CmdExt.call, #[_, name, _, args, _]) := c.getAppFnArgs
    | throwError "hoare: not a call"
  let ty ← instantiateMVars (← getMainTarget)
  let some proc := (← whnf (mkApp (ty.getArg! 0) name)).app2? ``Option.some |>.map (·.2)
    | throwError "hoare: the program has no procedure{indentExpr name}"
  let lit (e : Expr) : TacticM Term := do
    let elems ← listElems e
    let elemTy := (← whnf (← inferType e)).getArg! 0
    Term.exprToSyntax (← mkListLit elemTy elems)
  let header ← mkAppM ``Imperative.Procedure.header #[proc]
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
    case hchecksTyped => decide
    case hmono => first | rfl | decide
    case hins => rfl
    case houtArgs => rfl
    case hlhs => rfl
    case hinF => rfl
    case hoo => rfl
    case houtF => rfl
    case hbody =>
      first
        | rfl
        | fail "hoare: the callee has a body; only a call of a procedure without a body is \
            supported"
    case hinout =>
      first
        | rfl
        | decide
        | fail "hoare: the callee has an `inout` parameter; this is not supported yet"
    case hinout' => first | rfl | decide
    case hfactory =>
      first
        | exact Strata.Hoare.factoryBeforeProcedure_eq_of_between (by decide) (by decide)
        | fail "hoare: a function or a datatype is declared between the callee and the caller")))

/-! ## The driver -/

/-- Fail with the statement at the head of a `Triple` goal that no rule applied to, or with the
statement an `exit` escapes from when others follow it. After the driver has run to a fixpoint,
such a goal is a statement outside the fragment (`call`, …): say so, instead of leaving a goal the user would read as a failed condition. -/
elab "hoare_check_supported" : tactic => do
  for g in ← getGoals do
    g.withContext do
      let ty ← instantiateMVars (← g.getType)
      if ty.isAppOfArity ``Core.Logic.Hoare.Triple 6 then
        let ss ← whnf (ty.getArg! 3)
        if ss.isAppOfArity ``List.cons 3 then
          let s ← whnf (ss.getArg! 1)
          if s.isAppOf ``Imperative.Stmt.cmd &&
              (← whnf s.appArg!).isAppOf ``Imperative.CmdExt.call then
            throwError "hoare: no rule for the call{indentExpr (ss.getArg! 1)}\n\
              Supported: a call of a procedure without a body and without `inout` parameters, \
              with no function or datatype declared between it and the caller."
          throwError "hoare: no rule for the statement{indentExpr (ss.getArg! 1)}\n\
            Supported: var, :=, havoc, assert, assume, cover, exit, call, if, if *, \{ }, \
            while, while *."
      else if let some t := ty.find? (·.isAppOf ``Imperative.Block.exitsCoveredByBlocks) then
        throwError "hoare: an `exit` leaves a statement that others follow\
          {indentExpr t.getAppArgs.back!}\n\
          Supported: an `exit` at the end of the block it leaves."

/-- Apply the `wp`-form rules until only the entry implication and the loop obligations are
left. A block, a branch or a loop body that declares variables gets the projected form of its
rule, so no `PostWF` side condition is left behind. -/
syntax "hoare_wp" : tactic
macro_rules
  | `(tactic| hoare_wp) => `(tactic| repeat' first
      | apply Strata.Hoare.nil_wp
      | apply Strata.Hoare.set_wp
      | apply Strata.Hoare.havoc_wp
      | apply Strata.Hoare.init_wp
      | apply Strata.Hoare.init_nondet_wp
      | apply Strata.Hoare.assert_wp
      | apply Strata.Hoare.assume_wp
      | apply Strata.Hoare.cover_wp
      | apply Strata.Hoare.exit_wp
      | hoare_ite
      | hoare_block
      | hoare_loop
      | hoare_call
      | apply Strata.Hoare.seq_cons
      | intro (σ₀ : Core.CoreStore)
      | (simp only [Imperative.Block.exitsCoveredByBlocks, Imperative.Stmt.exitsCoveredByBlocks,
          and_self]; done))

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
`hoare_disch`. A division or remainder is read when its divisor is a non-zero literal, or
non-zero by the conditions it stands under. -/
syntax "hoare_denote_core" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| hoare_denote_core $[$loc:location]?) => `(tactic|
      simp (config := { index := false, contextual := true })
        (disch := first
          | exact Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl)
          | hoare_disch
          | (simp only [Strata.Hoare.Denote.denote_lit_int]; decide)
          | (hoare_denote_core; omega)
          | decide) only
        [Strata.Hoare.Denote.denote_add, Strata.Hoare.Denote.denote_sub,
         Strata.Hoare.Denote.denote_mul, Strata.Hoare.Denote.denote_div,
         Strata.Hoare.Denote.denote_mod, Strata.Hoare.Denote.denote_neg,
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
         Strata.Hoare.Denote.denote_op2, Strata.Hoare.Denote.denote_var_sort,
         Strata.Hoare.Denote.denote_eq_sort, Strata.Hoare.Denote.denote_ite_sort,
         Strata.Hoare.Denote.denote_bvar_zero, Strata.Hoare.Denote.denote_bvar_succ,
         Strata.Hoare.Denote.denote_forall_sort, Strata.Hoare.Denote.denote_exists_sort,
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

/-- An expression without the marks `Denote.arg`. -/
partial def dropMarks (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``Strata.Hoare.Denote.arg 4 then some (dropMarks t.appArg!) else none

/-- Drop the marks `Denote.arg` from the goal or from the hypotheses at the location, wherever
they are in the term: an instance argument, which `simp` does not visit, may hold one. -/
elab "hoare_unmark" loc:(Lean.Parser.Tactic.location)? : tactic => do
  let loc := match loc with
    | some l => expandLocation l
    | none => Location.targets #[] true
  withLocation loc
    (fun fv => do
      let g ← getMainGoal
      let ty ← instantiateMVars (← g.withContext fv.getType)
      let ty' := dropMarks ty
      if ty' != ty then replaceMainGoal [← g.replaceLocalDeclDefEq fv ty'])
    (do
      let g ← getMainGoal
      let ty ← instantiateMVars (← g.getType)
      let ty' := dropMarks ty
      if ty' != ty then replaceMainGoal [← g.replaceTargetDefEq ty'])
    (fun _ => pure ())

/-- `hoare_denote_core`, then the marks on the operands are dropped. -/
syntax "hoare_denote" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| hoare_denote $[$loc:location]?) => `(tactic|
      (hoare_denote_core $[$loc:location]?
       try hoare_unmark $[$loc:location]?))

/-- Whether an expression is read through its denotation: it has a binder, an operator that is
not built in, or a variable of a type other than `int` and `bool`. -/
partial def needsDenote (e : Expr) : MetaM Bool := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Lambda.LExpr.abs, _) | (``Lambda.LExpr.quant, _) => return true
  | (``Lambda.LExpr.op, #[_, _, o, _]) =>
    return !Strata.Hoare.Denote.builtinOps.contains (← identName o)
  | (``Lambda.LExpr.fvar, #[_, _, _, ty]) =>
    match (← whnf ty).getAppFnArgs with
    | (``Option.some, #[_, t]) => return !((← isIntTy t) || (← isBoolTy t))
    | _ => return false
  | (``Lambda.LExpr.app, #[_, _, f, a]) => return (← needsDenote f) || (← needsDenote a)
  | (``Lambda.LExpr.eq, #[_, _, a, b]) => return (← needsDenote a) || (← needsDenote b)
  | (``Lambda.LExpr.ite, #[_, _, c, t, f]) =>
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
      let lemma := mkIdent (if isFalse then ``Strata.Hoare.Denote.eval_ff_eq_denote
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
    let hId := mkIdent (Name.mkSimple ("h" ++ name))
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
  let hΓ := mkIdent `hΓ
  let elems ← listElems (← argOf `hΓ 0)
  evalTactic (← `(tactic| simp only [Strata.Hoare.typedVars, ListMap.toList,
    Strata.Hoare.forall_mem_cons_pair, Strata.Hoare.forall_mem_nil_pair, and_true] at $hΓ:ident))
  evalTactic (← `(tactic| try simp (disch := decide) only [Strata.Hoare.Eval.dropVars_of_not_mem]
    at $hΓ:ident))
  bindTyped hΓ elems

/-- Introduce the value each `out` parameter `x` holds at the entry as `x_entry`, typed like an
input, with the store fact `hx`. Works on `hout : outputAsPredicate proc ρ`, with `hwf` in
context; an `inout` parameter is among the inputs and is skipped. -/
elab "hoare_typed_outputs" : tactic => withMainContext do
  let hout := mkIdent `hout
  let hwf := mkIdent `hwf
  let proc ← argOf `hout 0
  let procStx ← Term.exprToSyntax proc
  let ins ← listElems (← Term.elabTerm (← `(($procStx).header.inputs.toList)) none)
  let inNames ← ins.mapM fun e => do identName (← pairElems e).1
  let outs ← listElems (← Term.elabTerm (← `(($procStx).header.outputs.toList)) none)
  for e in outs, i in List.range outs.length do
    let (x, ty) ← withMainContext (pairElems e)
    let name ← identName x
    if inNames.contains name then continue
    let xId := mkIdent (Name.mkSimple (name ++ "_entry"))
    let hId := mkIdent (Name.mkSimple ("h" ++ name))
    let mem ← memProof i
    let cur ← `(Strata.Hoare.output_typed $hwf:ident $hout:ident $mem)
    if ← isIntTy ty then
      evalTactic (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := Strata.Hoare.typed_int_of $cur))
    else if ← isBoolTy ty then
      evalTactic (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := Strata.Hoare.typed_bool_of $cur))
    else
      evalTactic (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := Strata.Hoare.typed_sort_of $cur))
    evalTactic (← `(tactic| try dsimp only at $hId:ident))
  evalTactic (← `(tactic| try clear $hout:ident))

/-- Introduce the entry snapshot of each `inout` parameter `x`: the store fact `hold_x` that the
variable `old x`, which a contract's `old(x)` reads, holds the parameter's entry value. Works on
`hold : oldInoutAsPredicate proc ρ` with the store facts of the inputs in context and the store
named `σ₀`. -/
elab "hoare_old" : tactic => withMainContext do
  let hold := mkIdent `hold
  let σ₀ := mkIdent `σ₀
  let proc ← argOf `hold 0
  let procStx ← Term.exprToSyntax proc
  let inouts ← Term.elabTerm (← `(ListMap.keys ($procStx).header.getInoutParams)) none
  let elems ← listElems inouts
  for e in elems, i in List.range elems.length do
    let name ← identName e
    let hId := mkIdent (Name.mkSimple ("hold_" ++ name))
    let hx := mkIdent (Name.mkSimple ("h" ++ name))
    let mem ← memProof i
    let oldLit := Syntax.mkStrLit (Core.CoreIdent.oldStr ++ name)
    evalTactic (← `(tactic| have $hId:ident : $σ₀:ident (⟨$oldLit, ()⟩ : Core.Expression.Ident) = some _ :=
      ($hold:ident _ $mem).trans $hx:ident))
  evalTactic (← `(tactic| try clear $hold:ident))

/-- Lift each `requires` clause into a hypothesis `h<label>` over Lean values. Works on
`hreq : preAsPredicate factory proc ρ`, with the fact `hfac` about the runtime factory and
the store facts of the inputs in context. -/
elab "hoare_requires" : tactic => withMainContext do
  let hreq := mkIdent `hreq
  let hfac := mkIdent `hfac
  let proc ← argOf `hreq 1
  let procStx ← Term.exprToSyntax proc
  let pres ← Term.elabTerm (← `(($procStx).spec.preconditions.toList)) none
  let elems ← listElems pres
  for e in elems, i in List.range elems.length do
    let (label, _) ← withMainContext (pairElems e)
    let hId := mkIdent (Name.mkSimple ("h" ++ clauseName (← strLit label)))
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
  let hinvs := mkIdent `hinvs
  let some decl := (← getLCtx).findFromUserName? `hinvs
    | throwError "hoare: no hypothesis `hinvs`"
  let ty ← instantiateMVars decl.type
  let .forallE _ _ (.forallE _ memTy _ _) _ := ty
    | throwError "hoare: unexpected shape of `hinvs`{indentExpr ty}"
  let some inv ← memTy.getAppArgs.findM? (fun a => do pure ((← inferType a).isAppOf ``List))
    | throwError "hoare: unexpected shape of `hinvs`{indentExpr ty}"
  let elems ← listElems inv
  for e in elems, i in List.range elems.length do
    let (label, _) ← withMainContext (pairElems e)
    let label ← strLit label
    let hId := mkIdent (Name.mkSimple
      (if label.isEmpty then s!"hinv_{i + 1}" else "h" ++ clauseName label))
    let mem ← memProof i
    evalTactic (← `(tactic| have $hId:ident :=
      Strata.Hoare.clause_eval ($hinvs:ident _ $mem) rfl))
    evalTactic (← `(tactic| try dsimp only [Strata.Hoare.condArg] at $hId:ident))
    evalTactic (← `(tactic| try hoare_read_hyp $hId:ident))
  evalTactic (← `(tactic| try clear $hinvs:ident))

/-- Lift every `assume` the run passed: a hypothesis `∃ world, holds world (condArg ρ label e md)`
becomes `h<label>` over Lean values. An `assume` without a label is `hassume_1`, `hassume_2`, …
in order. Works once the stores the conditions capture are known, so after the run is
evaluated. -/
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
  let mut k := 0
  for (fv, label) in hs do
    let name ← match label with
      | some l =>
        if l.isEmpty then
          k := k + 1
          pure s!"hassume_{k}"
        else
          pure ("h" ++ clauseName l)
      | none =>
        k := k + 1
        pure s!"hassume_{k}"
    let hStx ← withMainContext (Term.exprToSyntax (mkFVar fv))
    let hId := mkIdent (Name.mkSimple name)
    let hw := mkIdent `hw
    let world := mkIdent `world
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
  let mut progress := false
  for fv in hs do
    let (hStx, name) ← withMainContext do
      let ty := (← instantiateMVars (← fv.getDecl).type).consumeMData
      let mut name := (← nondetVarName ty).getD "v"
      while ((← getLCtx).findFromUserName? (Name.mkSimple name)).isSome do
        name := name ++ "'"
      return (← Term.exprToSyntax (mkFVar fv), name)
    let xId := mkIdent (Name.mkSimple name)
    let hv := mkIdent `hv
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
  let hax := mkIdent `hax
  let some decl := (← getLCtx).findFromUserName? `hax | return
  let ty := (← instantiateMVars decl.type).consumeMData
  unless ty.isAppOfArity ``Core.Specification.AxiomsBeforeProcedureDecl 3 do return
  let decls ← listElems (← mkAppM ``Core.Program.declsBeforeProcedure
    #[ty.getArg! 1, ty.getArg! 0])
  for d in decls, i in List.range decls.length do
    let d ← whnf d
    let (``Core.Decl.ax, #[a, _]) := d.getAppFnArgs | continue
    let a ← whnf a
    let (``Core.Axiom.mk, #[name, _]) := a.getAppFnArgs | continue
    let hId := mkIdent (Name.mkSimple (clauseName (← strLit name)))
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
  | (``Lambda.LExpr.app, #[_, _, f, a]) => 1 + exprSize f + exprSize a
  | (``Lambda.LExpr.eq, #[_, _, a, b]) => 1 + exprSize a + exprSize b
  | (``Lambda.LExpr.ite, #[_, _, c, t, f]) => 1 + exprSize c + exprSize t + exprSize f
  | (``Lambda.LExpr.abs, #[_, _, _, _, b]) => 1 + exprSize b
  | (``Lambda.LExpr.quant, #[_, _, _, _, _, _, b]) => 1 + exprSize b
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
  let some decl := (← getLCtx).findFromUserName? `hfac | return
  let ty := (← instantiateMVars decl.type).consumeMData
  let some (_, _, rhs) := ty.eq? | return
  unless rhs.isAppOfArity ``Core.Program.factoryBeforeProcedure 2 do return
  let p := rhs.getArg! 0
  let procName := rhs.getArg! 1
  let decls ← listElems (← mkAppM ``Core.Program.declsBeforeProcedure #[p, procName])
  let mut funcs := []
  for d in decls do
    if let some s ← funcShape? d then funcs := funcs ++ [s]
  if funcs.isEmpty then return
  let hfac := mkIdent `hfac
  for (f, name, params, out) in funcs do
    let hId := mkIdent (Name.mkSimple (name.replace "." "_" ++ "_def"))
    let read ← Tactic.tryCatch
      (Tactic.withoutRecover do withMainContext do
        let F ← Term.exprToSyntax (← runtimeFactory)
        let fStx ← Term.exprToSyntax f
        let pStx ← Term.exprToSyntax p
        let procStx ← Term.exprToSyntax procName
        let isBool ← isBoolTy out
        let isInt ← isIntTy out
        let kind := if isBool then "iff" else if isInt then "int" else "eq"
        let lemma := mkIdent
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
  let some _ := (← getLCtx).findFromUserName? `hcore | return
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
  for s in seqs do
    let sStx ← withMainContext (Term.exprToSyntax s)
    let lctx ← getLCtx
    let name := match s with
      | .fvar fv => (lctx.find? fv).map fun (d : LocalDecl) => d.userName.toString
      | _ => none
    let hId := mkIdent (Name.mkSimple (match name with
      | some n => s!"{n}_length"
      | none => "hlength"))
    evalTactic (← `(tactic| first
      | have $hId:ident := Strata.Hoare.Denote.seqLength_nonneg (F := $F) $(mkIdent `hcore) $sStx
      | skip))

/-- The value of an assignment or a declaration whose right-hand side evaluation cannot read:
the hypothesis `hev : eval F σ e = some v` gives `v` as the value `e` denotes, an `Int`, a
`Bool` or a value of the type of `e` in the model. Fails if it reads nothing. -/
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
  let mut progress := false
  for fv in hs do
    let hStx ← withMainContext (Term.exprToSyntax (mkFVar fv))
    let hv := mkIdent `hv
    let read ← Tactic.tryCatch
      (Tactic.withoutRecover do
        evalTactic (← `(tactic| (
          first
            | have $hv:ident := Eq.mp (Strata.Hoare.Denote.eval_eq_denote_int (by hoare_bound)
                (Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl))) $hStx
            | have $hv:ident := Eq.mp (Strata.Hoare.Denote.eval_eq_denote_bool (by hoare_bound)
                (Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl))) $hStx
            | have $hv:ident := Eq.mp (Strata.Hoare.Denote.eval_eq_denote (by hoare_bound)
                (Lambda.LExpr.typeCheck_to_HasTypeA (by first | decide +kernel | with_unfolding_all rfl)) rfl) $hStx
          try clear $hStx
          try hoare_denote at $hv:ident
          subst $hv:ident)))
        pure true)
      (fun _ => pure false)
    if read then progress := true
  unless progress do throwError "hoare: no value to read through a denotation"

/-- Read the conditions evaluation left as they were, `h : eval F σ e = some (ttVal F)`, once
the values of the run are known: a clause of a callee's contract, an invariant, a guard. -/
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
  let tmp := `hcond_read
  for fv in hs do
    let g ← getMainGoal
    let orig ← g.withContext do pure (← fv.getDecl).userName
    replaceMainGoal [← g.rename fv tmp]
    evalTactic (← `(tactic| try hoare_read_hyp $(mkIdent tmp):ident))
    let g ← getMainGoal
    let cur ← g.withContext do pure ((← getLCtx).findFromUserName? tmp)
    if let some d := cur then replaceMainGoal [← g.rename d.fvarId orig]

/-- Read the value an `out` argument of a call held before the call: the hypothesis
`hprev<i> : σ x = some v` that `hoare_open_call` introduces is rewritten with what the run says
about the slot `x` of `σ`, which gives `v`. Fails if it reads nothing. -/
elab "hoare_read_prev" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let mut hs : List FVarId := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if d.userName.toString.startsWith "hprev" && !d.userName.toString.startsWith "hprevv" then
        hs := hs ++ [d.fvarId]
    return hs
  let mut progress := false
  for fv in hs do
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
    let hv := mkIdent `hv
    let read ← Tactic.tryCatch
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
            try subst_vars)))
        pure true)
      (fun _ => pure false)
    if read then progress := true
  unless progress do throwError "hoare: no value of an `out` argument to read"

/-- Open the hypothesis `hpre` of the entry implication, `entryPre proc F ρ`. The environment `ρ`
is taken apart and its runtime factory replaced by `F`, so that every evaluation in the goal is
at `F`, which `hcore` says is over `Core.Factory`. The inputs are introduced as typed variables,
then the entry values of the outputs, the snapshots of the `inout` parameters and the `requires`
clauses, and last the axioms declared before the procedure. -/
elab "hoare_open_pre" : tactic => withMainContext do
  let hpre := mkIdent `hpre
  let some decl := (← getLCtx).findFromUserName? `hpre | throwError "hoare: no hypothesis `hpre`"
  let ty ← instantiateMVars decl.type
  unless ty.isAppOf ``Strata.Hoare.entryPre do
    throwError "hoare: unexpected precondition{indentExpr ty}"
  let ρ := mkIdent `ρ
  let σ₀ := mkIdent `σ₀
  let f := mkIdent `f
  let hF := mkIdent `hF
  let hfac := mkIdent `hfac
  let hcore := mkIdent `hcore
  let hax := mkIdent `hax
  let hwf := mkIdent `hwf
  let hreq := mkIdent `hreq
  let hold := mkIdent `hold
  let hin := mkIdent `hin
  let hout := mkIdent `hout
  let hΓ := mkIdent `hΓ
  evalTactic (← `(tactic| (
    obtain ⟨⟨$hreq:ident, $hfac:ident, $hold:ident, $hin:ident, $hout:ident⟩, $hax:ident,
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
    hoare_functions)))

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
value named after the variable it is written to, and each `ensures` of the callee is a
hypothesis `h<label>`. Every goal keeps the tag of the goal that was opened. -/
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
  let Qk := mkIdent `Qk
  let hQk := mkIdent `hQk
  let hfac := mkIdent `hfac
  let hax := mkIdent `hax
  let σc := mkIdent `σ_call
  let σE := mkIdent `σ_exit
  let hpostE := mkIdent `hpost_exit
  let houtE := mkIdent `hout_exit
  let hagree := mkIdent `hagree
  let mk (pre : String) (i : Nat) : Ident := mkIdent (Name.mkSimple s!"{pre}{i}")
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
      | (refine Core.Specification.AxiomsBeforeProcedureDecl.callee ?hbefore ?htyped ?hf
          $hax:ident
         case hf => rfl
         case hbefore => decide
         case htyped => decide)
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
  for e in posts, i in List.range posts.length do
    let (label, _) ← withMainContext (pairElems e)
    let hId := mkIdent (Name.mkSimple ("h" ++ clauseName (← strLit label)))
    let mem ← memProof i
    evalTactic (← `(tactic| try (
      have $hId:ident := Strata.Hoare.ensures_eval $hpostE:ident $hfac:ident $mem rfl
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
  let ρ := mkIdent `ρ
  let σ := mkIdent `σ
  let f := mkIdent `f
  let hagree := mkIdent `hagree
  let hpre := mkIdent `hpre
  let hF := mkIdent `hF
  let hΓ := mkIdent `hΓ
  let hinvs := mkIdent `hinvs
  let hguard := mkIdent `hguard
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

/-- Name every goal after its path and the label of its condition; an unlabeled invariant is
`inv_1`, `inv_2`, … in the order written. -/
elab "hoare_tag_clauses" : tactic => do
  let gs ← getGoals
  let mut k := 0
  for g in gs do
    let ty ← instantiateMVars (← g.getType)
    let label ← match goalLabel? ty with
      | some "" => k := k + 1; pure (some s!"inv_{k}")
      | l => pure (l.map clauseName)
    setGoals [g]
    tagClause label
  setGoals gs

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
    ``Imperative.HasVal.value, ``Imperative.SemanticStore, ``Core.CoreStore, ``Imperative.Env,
    ``Lambda.ModeledFactory, ``Imperative.PureExpr.Factory,
    ``Core.Logic.InitEnvWFParams, ``Imperative.Logic.InitEnvWFParams,
    ``Lambda.SemValue, ``Imperative.PureExpr.Val, ``Core.Logic.DenoteValuation]
  let eqHeads : List Name := [``Imperative.Env.store, ``Imperative.Env.factory,
    ``Imperative.PureExpr.eval, ``Lambda.LExpr.denoteEval, ``Lambda.ModeledFactory.factory]
  clearNoise fun d => do
    let ty ← instantiateMVars d.type
    -- a store fact `σ x = some v` about a store variable
    if let some (_, lhs, _) := ty.eq? then
      if let .fvar f := lhs.getAppFn then
        let fty ← instantiateMVars (← f.getDecl).type
        if fty.isConstOf ``Core.CoreStore || fty.isAppOf ``Imperative.SemanticStore then
          return true
    -- the entry value of an output, when nothing mentions it
    if d.userName.toString.endsWith "_entry" then return true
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
  let some fDecl := (← getLCtx).findFromUserName? `F | return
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
read as a proposition over Lean values. -/
syntax "hoare_clause_goal" : tactic
macro_rules
  | `(tactic| hoare_clause_goal) => `(tactic| (
      try intro (_ : _ = Core.Procedure.CheckAttr.Default)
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
      simp only [ListMap.toList, List.forall_mem_cons, Strata.Hoare.forall_mem_cons_elem,
        Strata.Hoare.forall_mem_nil_elem, List.not_mem_nil, false_implies, implies_true,
        true_implies, and_true]
      repeat' constructor
      hoare_tag_clauses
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
      simp only [Strata.Hoare.forall_mem_cons_elem, Strata.Hoare.forall_mem_nil_elem,
        List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      repeat' constructor
      hoare_tag_clauses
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

/-- Dispatch a final goal on its shape. -/
syntax "hoare_post" : tactic
macro_rules
  | `(tactic| hoare_post) => `(tactic| first
      | hoare_post_contract
      | hoare_post_inv
      | (hoare_post_frame; done)
      | hoare_post_formals
      | (hoare_tag_clauses; hoare_clause_goal)
      | skip)

/-! ## The pipeline -/

/-- Open a `Procedure.contractTriple` goal and run `hoare_wp` on it. A procedure without a body
meets its contract by definition, and its goal is closed. -/
syntax "hoare_contract" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| hoare_contract) => `(tactic| first
      | exact Strata.Hoare.contractTriple_abstract _ _ _ _ (by rfl) (by rfl) (by decide)
          (by first | rfl | decide)
      | (refine Strata.Hoare.contract_intro _ _ _ _ _ (by rfl) (by rfl) (by decide) (fun F => ?_)
         apply Strata.Hoare.vc_entry
         hoare_wp
         hoare_check_supported))

/-- Introduce a verification condition, the entry implication or a loop obligation, and split it
into one goal per condition. -/
syntax "hoare_vcs" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| hoare_vcs) => `(tactic| (
      intro ρ hpre
      hoare_open_pre
      try hoare_unfold_wp
      repeat' first
        | (intro (σ' : Core.CoreStore) (v : Core.Expression.Val)
            (hev : Core.Expression.eval _ _ _ = some _)
            (hup : Imperative.UpdateState Core.Expression _ _ _ _))
        | (intro (σ' : Core.CoreStore) (v : Core.Expression.Val)
            (hev : Core.Expression.eval _ _ _ = some _)
            (hini : Imperative.InitState Core.Expression _ _ _ _))
        | (intro (σ' : Core.CoreStore) (v : Core.Expression.Val)
            (hup : Imperative.UpdateState Core.Expression _ _ _ _)
            (hty : Imperative.HasVal.valueOfStoredTy (P := Core.Expression) _ _ _ _))
        | (intro (σ' : Core.CoreStore) (v : Core.Expression.Val)
            (hini : Imperative.InitState Core.Expression _ _ _ _)
            (hty : Imperative.HasVal.valueOfTy (P := Core.Expression) _ _ _))
        | (intro (hguard : Core.Expression.eval _ _ _ = some _))
        | (intro (hassume : ∃ _, _))
        | hoare_open_loop
        | hoare_open_call
        | hoare_split_and))

/-- Evaluate the run's stores and read the conditions, leaving goals over Lean values. The
evaluation is repeated to a fixpoint: a value one statement assigns is a variable until it is
evaluated and substituted, and only then can the next statement's reading of it evaluate; the
value of a `havoc` is read once the value it replaces is known. At the end each goal is
generalized over the model (`hoare_abstract`). -/
syntax "hoare_lift" : tactic
macro_rules
  | `(tactic| hoare_lift) => `(tactic| (
      hoare_tag_branch
      try subst_vars
      repeat first
        | (hoare_eval at *; try subst_vars)
        | hoare_nondet_values
        | hoare_read_prev
        | hoare_denote_values
      hoare_assume
      hoare_read_conditions
      hoare_post <;> (try with_reducible assumption) <;> hoare_unfreeze <;> (try hoare_abstract)))

end Strata.Hoare
