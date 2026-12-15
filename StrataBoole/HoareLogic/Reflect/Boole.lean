/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Reflect.Registry
import StrataBoole.HoareLogic.Reflect.TypeCheck
import StrataBoole.HoareLogic.Reflect.ToExpr

/-! # `boole_reflect`: a Boole program's Core AST as Lean terms

`boole_reflect p` type-checks the Boole program `p` and erases the source locations of its
procedures' expressions (`TypeCheck.lean`), then binds the resulting Core AST (`ToExpr.lean`).
Statements about a procedure, such as its contract triple, are made on these definitions; the
program literal carries the functions, axioms and type declarations the procedure's names refer
to.

## Names

The names are a function of the program. For the program `N.p`, a definition of type
`StrataDDM.Program`:

* `N.p_ast : Core.Program` is its Core program, next to the program itself, in whatever
  namespace the command runs;
* `N.p.<name>_ast : Core.Procedure` is its procedure `<name>`, under the program.

So two programs never share a name, whatever their procedures are called, and the names do not
depend on the order of the commands. The argument is the name of a definition: an expression
has no name to bind anything under, and is refused.

A program is reflected once. The reflection is recorded in a table (`Registry.lean`), and a
second `boole_reflect` of the same program is refused. Two files that each reflect one program
cannot be imported together, as two files that each define one constant cannot: the place to
reflect a program is where it is defined, or one file that the others import.

The definitions and the record are added together. A name that is taken is reported before
anything is bound, and a reflection that fails leaves nothing behind.

## The check

The definitions are written out from a value computed by compiled code, and nothing proves
that what is written is that value. So `boole_reflect` checks it: it runs the lowering again
and compares the result with the definitions it has just added (`reflectsFaithfully`). It
fails if they differ. -/

open Lean Elab Command Term

namespace Strata.Reflect

/-- Whether `procs` are, in order, the procedures of the program `coreProgram` computes for
`pgm`, and `ast` is that program. -/
def reflectsFaithfully (pgm : StrataDDM.Program) (procs : List Core.Procedure)
    (ast : Core.Program) : Bool :=
  match coreProgram pgm with
  | .ok cp =>
    decide (cp.decls.filterMap (fun | .proc p _ => some p | _ => none) = procs)
      && decide (ast = cp)
  | .error _ => false

unsafe def evalBoolUnsafe (t : Term) : TermElabM Bool :=
  Term.evalTerm Bool (mkConst ``Bool) t

/-- The value of the term `t : Bool`, computed by compiled code. -/
@[implemented_by evalBoolUnsafe]
opaque evalBool (t : Term) : TermElabM Bool

/-- The program an identifier names: a definition of type `StrataDDM.Program`. -/
def resolveProgram (x : Ident) : CommandElabM Name := do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo x
  let info ← getConstInfo c
  unless ← liftTermElabM <| Meta.isDefEq info.type (mkConst ``StrataDDM.Program) do
    throwErrorAt x "`{x.getId}` is not a Boole program: it is not a definition of type \
      `StrataDDM.Program`"
  return c

/-- The name of the Core program of the program `program`: `N.p_ast` for `N.p`. -/
def programAstName (program : Name) : Name := program.appendAfter "_ast"

/-- The name of the Core procedure `proc` of the program `program`: `N.p.<proc>_ast`. -/
def procedureAstName (program : Name) (proc : String) : Name :=
  program ++ Name.mkSimple s!"{proc}_ast"

/-- Fail if the name `n` is taken: the reflection of `x` binds `what` under it. -/
def checkFree (x : Ident) (n : Name) (what : MessageData) : CommandElabM Unit := do
  if (← getEnv).contains n then
    throwErrorAt x "boole_reflect: the name `{MessageData.ofConstName n}` is taken; the \
      reflection of `{x.getId}` binds {what} under it"

syntax (name := booleReflect) "boole_reflect " term : command

@[command_elab booleReflect] def elabBooleReflect : CommandElab := fun stx => do
  let `(boole_reflect $t:term) := stx | throwUnsupportedSyntax
  let `($x:ident) := t
    | throwErrorAt t "boole_reflect: the argument must be the name of a program, a definition of \
        type `StrataDDM.Program`; an expression has no name to bind its Core program under"
  let program ← resolveProgram x
  if let some r := reflected? (← getEnv) program then
    throwErrorAt x "boole_reflect: `{x.getId}` is reflected already, as \
      `{MessageData.ofConstName r.ast}`"
  let pgm := mkCIdent program
  let prog ← liftTermElabM (evalProgram pgm)
  let ast := programAstName program
  let coreProcs := prog.decls.filterMap fun | .proc p _ => some p | _ => none
  checkFree x ast "its Core program"
  for p in coreProcs do
    let name := p.header.name.name
    checkFree x (procedureAstName program name) m!"its procedure `{name}`"
  let env ← getEnv
  try
    liftTermElabM (addProgramAst ast prog)
    let mut procs : Array ReflectedProc := #[]
    for p in coreProcs do
      let name := p.header.name.name
      let procAst := procedureAstName program name
      liftTermElabM (addProcedureAst procAst p)
      let declared := match p.body with
        | .structured ss _ => Imperative.Block.definedVars ss false
        | _ => []
      let vars := (p.header.inputs.keys ++ p.header.outputs.keys ++ declared).map (·.name)
      procs := procs.push
        { name, ast := procAst, hasBody := !p.body.isAbstract, vars := vars.toArray }
    let procAsts : Array Term := procs.map fun p => mkCIdent p.ast
    let faithful ← liftTermElabM <| evalBool
      (← `(Strata.Reflect.reflectsFaithfully $pgm [$procAsts,*] $(mkCIdent ast)))
    unless faithful do
      throwErrorAt x "boole_reflect: the definitions bound for `{x.getId}` are not the program \
        its lowering computes"
    let written ← liftTermElabM <| evalStrings (← `(Strata.Reflect.writtenLabels $pgm))
    let globals := prog.decls.flatMap fun d =>
      match d with
      | .func .. | .recFuncBlock .. | .type .. => (d.names ++ d.funcNames).map (·.name)
      | _ => []
    modifyEnv (reflectedExt.addEntry ·
      { program, ast, procs, written, globals := globals.eraseDups.toArray })
  catch e =>
    setEnv env
    throw e

end Strata.Reflect
