/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Lean.Elab.Tactic
import Strata.Languages.Core.Statement
import StrataBoole.HoareLogic.Reflect.Registry

/-! # Reading the program from a goal, naming the goals

Helpers of the tactics of `StrataBoole/HoareLogic/Hoare`: reading list, pair, string and
identifier literals off a reduced AST, naming a goal after the path to it and the label of the
clause it checks, splitting a conjunction while keeping that name, and clearing the hypotheses a
lifting has consumed. This file is not a `module`, so its elaborators need no `meta`
phase annotations. -/

namespace Strata.Lift

open Lean Elab Tactic Meta

/-! ## Literals of the AST -/

/-- The elements of a list literal, after reduction. -/
partial def listElems (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.cons, #[_, hd, tl]) => return hd :: (← listElems tl)
  | (``List.nil, _) => return []
  | _ => throwError "not a list literal{indentExpr e}"

/-- The two components of a pair, after reduction. -/
def pairElems (e : Expr) : MetaM (Expr × Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => return (a, b)
  | _ => throwError "not a pair{indentExpr e}"

/-- The string of a string literal, after reduction. -/
def strLit (e : Expr) : MetaM String := do
  let e ← whnf e
  match e with
  | .lit (.strVal s) => return s
  | _ => throwError "not a string literal{indentExpr e}"

/-- The name of a Core identifier `⟨name, ()⟩`. -/
def identName (e : Expr) : MetaM String := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Lambda.Identifier.mk, #[_, n, _]) => strLit n
  | _ => throwError "not an identifier{indentExpr e}"

/-- Whether a monomorphic type is `int`. -/
def isIntTy (e : Expr) : MetaM Bool := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Lambda.LMonoTy.tcons, #[n, _]) => return (← strLit n) == "int"
  | _ => return false

/-- Whether a monomorphic type is `bool`. -/
def isBoolTy (e : Expr) : MetaM Bool := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Lambda.LMonoTy.tcons, #[n, _]) => return (← strLit n) == "bool"
  | _ => return false

/-- The expression of a deterministic operand, if it is one. -/
def detExpr? (e : Expr) : MetaM (Option Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Imperative.ExprOrNondet.det, #[_, e]) => return some e
  | _ => return none

/-- A proof that the `i`-th element of a list literal is a member of it. -/
def memProof : Nat → TermElabM (TSyntax `term)
  | 0 => `(List.mem_cons_self ..)
  | n + 1 => do
    let s ← memProof n
    `(List.mem_cons_of_mem _ $s)

/-! ## Names of the tactics' own hypotheses

The tactics introduce hypotheses for themselves: the runtime factory, the facts about the entry,
the store facts of the variables. Such a hypothesis is introduced under a name with a macro
scope, so that the name differs from every name a program declares and from every name a proof
writes, and a goal shows it as inaccessible. The tactics do not find these hypotheses by their
names: each is found by what it states (`OwnHyp` in `Hoare/Tactic.lean`). Only the names made
for the user are plain: a variable, a clause as `h<label>`, the condition of a loop or a branch
as `hguard`. -/

/-- A name with a macro scope for a hypothesis of the tactics' own, shown as `n✝`. -/
def ownName (n : Name) : Name := addMacroScope `Strata.Hoare n 0

/-- `ownName` as an identifier. -/
def own (n : Name) : Ident := mkIdent (ownName n)

/-- The store fact of the variable `x`, shown as `h<x>`: one of the tactics' own, in a scope apart
from `ownName`, since `x` is any name of the program. -/
def storeFact (x : String) : Ident :=
  mkIdent (addMacroScope `Strata.Hoare.Store (Name.mkSimple ("h" ++ x)) 0)

/-- The fact that `old x` holds the entry value of the `inout` parameter `x`, shown as
`hold_<x>`: one of the tactics' own, in a scope apart from `ownName` and `storeFact`. -/
def oldFact (x : String) : Ident :=
  mkIdent (addMacroScope `Strata.Hoare.Old (Name.mkSimple ("hold_" ++ x)) 0)

/-- The first string literal in an expression. -/
def firstStrLit? (e : Expr) : Option String :=
  match e.find? (fun e => e matches .lit (.strVal _)) with
  | some (.lit (.strVal s)) => some s
  | _ => none

/-! ## Goal names

A goal is named after the path to it and the clause it checks: `then.<label>`, `else.<label>`
for the branches of an `if`, `step.<label>` for an invariant the body of a loop re-establishes,
`exit.<label>` for a condition after a loop, `<label>` alone for a condition on the straight path
from the entry. -/

/-- The kinds of clause the lowering labels itself when the program writes no label. -/
def generatedLabelKinds : List String :=
  ["requires", "ensures", "assert", "assume", "cover", "axiom", "lemma", "choose"]

/-- The name of a label of the form the lowering generates, if `label` has that form. The
lowering labels a clause written without a label `<kind>_<counter>_<offset>`, with the kind
after the procedure's name for a `requires` or an `ensures`; `<offset>` is the position of the
clause in the source text. The name drops the offset, which the counter makes redundant, so
that it does not change with the text before the clause. The existence condition of a `choose`
is labeled `choose_<counter>_<offset>_exists`, and its name is `choose_<counter>_exists`. -/
def generatedName? (label : String) : Option String :=
  let digits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit
  let short (parts : List String) : Option (List String) :=
    match parts with
    | offset :: counter :: kind :: front =>
      if digits offset && digits counter && generatedLabelKinds.contains kind then
        some (front.reverse ++ [kind, counter])
      else none
    | _ => none
  match (label.splitOn "_").reverse with
  | "exists" :: rest =>
    (short rest).bind fun parts =>
      if parts.contains "choose" then some ("_".intercalate (parts ++ ["exists"])) else none
  | parts => (short parts).map ("_".intercalate ·)

/-- The label of a clause as a name: the label itself, or, for a label the lowering generated,
the label without the source offset (`generatedName?`).

`written` are the labels the source of the program writes, as `boole_reflect` recorded them. A
label among them is a written one, whatever its form: `lemma_2_1` stays `lemma_2_1`. For a
program without that record, one that `boole_reflect` did not reflect, the form of the label
decides. -/
def clauseName (written : Option (Array String)) (label : String) : String :=
  match generatedName? label with
  | none => label
  | some short =>
    match written with
    | some w => if w.contains label then label else short
    | none => short

/-- The components of a goal's tag that describe the path to it: the branch of an `if` (`then`
and `else`, also as the rule premises `ifTrue` and `ifFalse`) and the obligation of a loop
(`step`, `exit`). -/
def pathTag (tag : Name) : Name :=
  tag.components.filterMap (fun c =>
    if c == `then || c == `ifTrue then some `then
    else if c == `else || c == `ifFalse then some `else
    else if c == `step || c == `exit then some c else none)
  |>.foldl (fun n c => n ++ c) Name.anonymous

/-- Rename the main goal after the path to it. -/
def tagPath : TacticM Unit := do
  let g ← getMainGoal
  g.setTag (pathTag (← g.getTag))

/-- Rename the main goal after the path to it and the label `label`, if any. -/
def tagClause (label : Option String) : TacticM Unit := do
  let g ← getMainGoal
  let base := pathTag (← g.getTag)
  g.setTag (match label with | some s => base ++ Name.mkSimple s | none => base)

/-- Split a conjunction that is one on the surface, leaving the named predicates folded; both
halves keep the goal's name. Fails on anything but a conjunction. -/
def splitAnd : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let tag ← g.getTag
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  unless t.consumeMData.isAppOf ``And do throwError "not a conjunction{indentExpr t}"
  evalTactic (← `(tactic| constructor))
  for g in (← getGoals).take 2 do g.setTag tag

/-! ## Names of the hypotheses made for the user

A hypothesis the tactics make for the user has a plain name, derived from the program: `h<label>`
for a clause, `hguard` for the condition of a loop or a branch, the label of an axiom,
`<f>_def` for the definition of a function. No two hypotheses of a goal have the same name, and
none has the name of a variable, a function or a type of the program: a name that is taken is
primed (`hguard'`, `hguard''`). So every hypothesis can be named in a proof, and which one a name
means does not depend on the order of the hypotheses in the context, which rewriting changes.

A variable keeps its own name. The value a `havoc` or a call gives it is the name primed until
it is new; the value a loop binds it to hides the value it had before the loop. -/

/-- What the tactics know of the program and the procedure a goal is about, from the table of
reflected programs. -/
structure Naming where
  /-- The labels the source writes; `none` for a program `boole_reflect` did not reflect. -/
  written : Option (Array String) := none
  /-- The names of the procedure's variables. -/
  vars : Array String := #[]
  /-- The names of the program's functions and types. -/
  globals : Array String := #[]

/-- The record of the goal `g`: the reflected program whose Core AST the goal or a hypothesis
mentions, and in it the procedure the entry is of, which `entryPre p name …` and
`p.factoryBeforeProcedure name` name. -/
def Naming.of (g : MVarId) : MetaM Naming := g.withContext do
  let env ← getEnv
  let ast? (t : Expr) : Option Strata.Reflect.Reflected :=
    if t.isConst then Strata.Reflect.reflectedOfAst? env t.constName! else none
  let mut types := #[← instantiateMVars (← g.getType)]
  for d in ← getLCtx do
    types := types.push (← instantiateMVars d.type)
  -- the procedure, where the goal names it
  for ty in types do
    let some t := ty.find? fun t =>
      (t.isAppOfArity `Core.Program.factoryBeforeProcedure 2 && (ast? (t.getArg! 0)).isSome) ||
      (t.isAppOf `Strata.Hoare.entryPre && t.getAppNumArgs ≥ 2 && (ast? (t.getArg! 0)).isSome)
      | continue
    let some r := ast? (t.getArg! 0) | continue
    let vars := match t.getArg! 1 with
      | .lit (.strVal name) => (r.procs.find? (·.name == name)).map (·.vars) |>.getD #[]
      | _ => #[]
    return { written := some r.written, vars, globals := r.globals }
  -- the program alone
  for ty in types do
    if let some t := ty.find? fun t => (ast? t).isSome then
      if let some r := ast? t then return { written := some r.written, globals := r.globals }
  return {}

/-- The first of `base`, `base'`, `base''`, … that `taken` does not hold of. -/
def firstFree (base : String) (bound : Nat) (taken : String → Bool) : Name := Id.run do
  let mut name := base
  for _ in [0 : bound] do
    unless taken name do return Name.mkSimple name
    name := name ++ "'"
  return Name.mkSimple name

/-- A name for a hypothesis: the first of `base`, `base'`, `base''`, … that is not a name of the
context `lctx`, not the name of a variable, a function or a type of the program, and not in
`reserved`. -/
def Naming.fresh (n : Naming) (lctx : LocalContext) (base : String)
    (reserved : List String := []) : Name :=
  firstFree base (lctx.size + n.vars.size + n.globals.size + reserved.length + 1) fun name =>
    (lctx.findFromUserName? (Name.mkSimple name)).isSome || n.vars.contains name ||
      n.globals.contains name || reserved.contains name

/-- A name for a value of the variable `x`: `x` itself, primed until it is not a name of the
context nor the name of another variable, of a function or of a type of the program. -/
def Naming.value (n : Naming) (lctx : LocalContext) (x : String) : Name :=
  firstFree x (lctx.size + n.vars.size + n.globals.size + 1) fun name =>
    (lctx.findFromUserName? (Name.mkSimple name)).isSome ||
      (name != x && (n.vars.contains name || n.globals.contains name))

/-- The name of the hypothesis a clause labeled `label` becomes: `h<label>`, primed if that is
taken. `hguard` is kept for the condition of a loop or a branch, so a clause labeled `guard`
is `hguard'`. -/
def Naming.clause (n : Naming) (lctx : LocalContext) (label : String) : Name :=
  n.fresh lctx ("h" ++ clauseName n.written label) ["hguard"]

/-- The context of the main goal, as it is now. -/
def currentLCtx : TacticM LocalContext := do
  (← getMainGoal).withContext getLCtx

/-! ## Clearing -/

/-- A hypothesis whose type is `True`, an application of a constant in `heads`, or an equation
whose left-hand side is an application of a constant in `eqHeads`. -/
def noiseByHead (heads eqHeads : List Name) (d : LocalDecl) : MetaM Bool := do
  let ty ← instantiateMVars d.type
  if ty.isConstOf ``True then return true
  if let .const n _ := ty.getAppFn then
    if heads.contains n then return true
    if n == ``Eq then
      if let #[_, lhs, _] := ty.getAppArgs then
        if let .const m _ := lhs.getAppFn then return eqHeads.contains m
  return false

/-- Clear, in two passes, every hypothesis `isNoise` accepts that nothing depends on. The
predicate runs in the goal's context, so it may look up other hypotheses. -/
def clearNoise (isNoise : LocalDecl → MetaM Bool) : TacticM Unit := do
  for _ in [0, 1] do
    let g ← getMainGoal
    let decls := (← g.getDecl).lctx.decls.toList.filterMap id
    for d in decls.reverse do
      if d.isImplementationDetail then continue
      if ← g.withContext (isNoise d) then
        try
          let g ← getMainGoal
          replaceMainGoal [← g.clear d.fvarId]
        catch _ => pure ()

end Strata.Lift
