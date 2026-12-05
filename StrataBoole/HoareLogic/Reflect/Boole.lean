/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Reflect.TypeCheck
import StrataBoole.HoareLogic.Reflect.ToExpr

/-! # `boole_reflect`: a Boole program's Core AST as Lean terms

`boole_reflect p` type-checks the Boole program `p` and erases the source locations of its
procedures' expressions (`TypeCheck.lean`), then binds the resulting Core AST (`ToExpr.lean`):
the whole program as `<p>_ast : Core.Program` when `p` is an identifier, and every procedure as
`<name>_ast : Core.Procedure`. Statements about a procedure, such as its contract triple, are
made on these definitions; the program literal carries the functions, axioms and type
declarations the procedure's names refer to.

The definitions are written out from a value computed by compiled code, and nothing proves
that what is written is that value. So `boole_reflect` checks it: it runs the lowering again
and compares the result with the definitions it has just added (`reflectsFaithfully`). It
fails if they differ. -/

open Lean Elab Command Term

namespace Strata.Reflect

/-- Whether `procs` are, in order, the procedures of the program `coreProgram` computes for
`pgm`, and `ast`, where there is one, is that program. -/
def reflectsFaithfully (pgm : StrataDDM.Program) (procs : List Core.Procedure)
    (ast : Option Core.Program) : Bool :=
  match coreProgram pgm with
  | .ok cp =>
    decide (cp.decls.filterMap (fun | .proc p _ => some p | _ => none) = procs)
      && ast.all fun a => decide (a = cp)
  | .error _ => false

unsafe def evalBoolUnsafe (t : Term) : TermElabM Bool :=
  Term.evalTerm Bool (mkConst ``Bool) t

/-- The value of the term `t : Bool`, computed by compiled code. -/
@[implemented_by evalBoolUnsafe]
opaque evalBool (t : Term) : TermElabM Bool

syntax (name := booleReflect) "boole_reflect " term : command

@[command_elab booleReflect] def elabBooleReflect : CommandElab := fun stx => do
  let `(boole_reflect $t:term) := stx | throwUnsupportedSyntax
  let prog ← liftTermElabM (evalProgram t)
  let ns ← getCurrNamespace
  let mut pgmAst : Term ← `(none)
  if let `($x:ident) := t then
    let pgmName := ns ++ Name.mkSimple s!"{x.getId.eraseMacroScopes.getString!}_ast"
    liftTermElabM (addProgramAst pgmName prog)
    pgmAst ← `(some $(mkCIdent pgmName))
  else
    logWarning "boole_reflect: the program is bound as a whole only when the argument is an \
      identifier; its procedures are bound either way"
  let mut procAsts : Array Term := #[]
  for d in prog.decls do
    if let .proc p _ := d then
      let astName := ns ++ Name.mkSimple s!"{p.header.name.name}_ast"
      liftTermElabM (addProcedureAst astName p)
      procAsts := procAsts.push (mkCIdent astName)
  let faithful ← liftTermElabM <| evalBool
    (← `(Strata.Reflect.reflectsFaithfully $t [$procAsts,*] $pgmAst))
  unless faithful do
    throwError "boole_reflect: the definitions bound for {t} are not the program its lowering \
      computes"

end Strata.Reflect
