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
contract of `proc`: `pgm.proc_contract : Procedure.contractTriple pgm_ast params "proc"`,
Strata's own Hoare triple about Core's operational semantics, by `hoare_contract`,
`hoare_vcs`, `hoare_lift`.

The program and its procedures are read from the table of reflected programs
(`Reflect/Registry.lean`), and the theorem is named after both: `pgm.proc_contract`, under the
program, as the procedure's AST is `pgm.proc_ast`. The name does not depend on the namespace
the command runs in, nor on the other programs of the file.

Each verification condition the lifting leaves is closed by `omega`, then `grind`; one that
neither closes stays as an unsolved goal, named after its clause, with its hypotheses, which is
what the error of the failing theorem lists. `boole_prove pgm proc with tac` closes the
conditions with `tac` instead, and reports the error of `tac` on a condition it does not close.
For a procedure without a body the theorem holds by the definition of the triple, and a message
says that its contract is trusted. -/

open Lean Elab Command

namespace Strata.Boole

syntax (name := booleProve) "boole_prove " ident ident (" with " tacticSeq)? : command

@[command_elab booleProve] def elabBooleProve : CommandElab := fun stx => do
  let `(boole_prove $pgm:ident $proc:ident $[with $tac:tacticSeq]?) := stx
    | throwUnsupportedSyntax
  let program ← Strata.Reflect.resolveProgram pgm
  if (Strata.Reflect.reflected? (← getEnv) program).isNone then
    elabCommand (← `(boole_reflect $pgm))
  -- a reflection that failed has reported why
  let some r := Strata.Reflect.reflected? (← getEnv) program | throwAbortCommand
  let procStr := proc.getId.eraseMacroScopes.toString (escape := false)
  let some p := r.procs.find? (·.name == procStr)
    | throwErrorAt proc "boole_prove: `{pgm.getId}` declares no procedure `{proc.getId}`"
  unless p.hasBody do
    logInfo m!"boole_prove: `{procStr}` has no body; its contract is trusted, and the theorem \
      holds by the definition of the triple"
  let finish ← match tac with
    | some t => `(tactic| hoare_finish $t)
    | none => `(tactic| all_goals try (first | omega | (intros; omega) | grind))
  -- The theorem is under the program, whatever the current namespace; it is private when the
  -- program is.
  let thm := mkIdent (`_root_ ++ privateToUserName program ++ Name.mkSimple s!"{procStr}_contract")
  let ast := mkCIdent r.ast
  let procLit := Syntax.mkStrLit procStr
  let statement ← `(Core.Logic.Hoare.Procedure.contractTriple $ast params $procLit)
  let proof ← `(tacticSeq|
    hoare_contract
    all_goals hoare_vcs
    all_goals hoare_lift
    $finish:tactic)
  if isPrivateName program then
    elabCommand (← `(command|
      private theorem $thm (params : Core.Logic.InitEnvWFParams) : $statement := by $proof))
  else
    elabCommand (← `(command|
      theorem $thm (params : Core.Logic.InitEnvWFParams) : $statement := by $proof))

end Strata.Boole
