/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.HoareLogic.Reflect.Boole
import StrataBoole.HoareLogic.Delab
import StrataBoole.HoareLogic.Hoare.Tactic

/-! # `boole_prove`: from a Boole program to its theorem in one command

```
def pgm : StrataDDM.Program := #strata program Boole; … #end
boole_prove pgm proc
```

reflects `pgm` to Core (`boole_reflect`, once per program), then states and proves the
contract of `proc`: `proc_contract : Procedure.contractTriple pgm_ast params "proc"`, Strata's
own Hoare triple about Core's operational semantics, by `hoare_contract`, `hoare_vcs`,
`hoare_lift`.

Each verification condition the lifting leaves is closed by `omega`, then `grind`; one that
neither closes stays as an unsolved goal, named after its clause, with its hypotheses, which is
what the error of the failing theorem lists. `boole_prove pgm proc with tac` closes the
conditions with `tac` instead. -/

open Lean Elab Command

namespace Strata.Boole

/-- The name a `boole_reflect` of `p` binds, in the current namespace. -/
private def astName (p : Name) : CommandElabM Name := do
  return (← getCurrNamespace) ++ Name.mkSimple s!"{p.eraseMacroScopes.getString!}_ast"

syntax (name := booleProve) "boole_prove " ident ident (" with " tacticSeq)? : command

@[command_elab booleProve] def elabBooleProve : CommandElab := fun stx => do
  let `(boole_prove $pgm:ident $proc:ident $[with $tac:tacticSeq]?) := stx
    | throwUnsupportedSyntax
  let pgmAst ← astName pgm.getId
  unless (← getEnv).contains pgmAst do
    elabCommand (← `(boole_reflect $pgm))
  let procAst ← astName proc.getId
  unless (← getEnv).contains procAst do
    throwErrorAt proc "boole_prove: `{pgm.getId}` declares no procedure `{proc.getId}`"
  let pgmAstId := mkIdent pgmAst
  let procLit := Syntax.mkStrLit proc.getId.eraseMacroScopes.getString!
  let finish ← match tac with
    | some t => pure t
    | none => `(tacticSeq| first | omega | (intros; omega) | grind)
  let name := mkIdent (proc.getId.eraseMacroScopes.appendAfter "_contract")
  elabCommand (← `(command|
    theorem $name (params : Core.Logic.InitEnvWFParams) :
        Core.Logic.Hoare.Procedure.contractTriple $pgmAstId params $procLit := by
      hoare_contract
      all_goals hoare_vcs
      all_goals hoare_lift
      all_goals try ($finish)))

end Strata.Boole
