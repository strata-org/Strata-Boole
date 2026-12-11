/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.Verify

/-! # From Boole source to a type-checked Core program, at elaboration time

`boole_reflect` (`Boole.lean`) starts from the Core program obtained by
`Strata.Boole.typeCheck`, that is `getProgram → toCoreProgram → Core.typeCheck`, before any Core
transform phase: the program Core's verifier works on. This file computes it. The computation
runs compiled code (`Term.evalTerm`): its result is a value in the elaborator, not a term the
kernel can reduce.

The expressions of that program carry their source locations. `coreProgram` replaces the
location of every expression of a procedure by `Core.valueLoc` (`Core.eraseLocs`), as Strata's
own tests of its Hoare logic do: the terms stay small and do not change when the source text
moves. Typing has been checked before, and evaluation ignores locations
(`Core.Expression.eval_eraseLocs`). What is bound, and what every statement about a reflected
procedure is about, is the program with the locations erased. -/

open Lean Elab Term Meta

namespace Strata.Reflect

/-- Lower and type-check; render the error as a string so the result can be evaluated at
elaboration time without naming Strata's message type. -/
def typeCheckStr (p : StrataDDM.Program) : Except String Core.Program :=
  match Strata.Boole.typeCheck p Core.VerifyOptions.quiet with
  | .ok cp => .ok cp
  | .error m => .error (toString (m.format none))

/-- `p` with the source location of every expression of its procedures replaced by
`Core.valueLoc`. Declarations other than procedures are left as they are. -/
def eraseProcedureLocs (p : Core.Program) : Core.Program :=
  { p with decls := p.decls.map fun
      | .proc proc md => .proc (Core.Procedure.mapExprs Core.eraseLocs proc) md
      | d => d }

/-- The program `boole_reflect` binds: lowered, type-checked, locations erased. -/
def coreProgram (p : StrataDDM.Program) : Except String Core.Program :=
  (typeCheckStr p).map eraseProcedureLocs

/-! ## The labels the source writes

The lowering labels a clause written without a label `<kind>_<counter>_<offset>`. The Core
program does not say which of its labels were written and which were made up this way; the
source does. A written label is a `[name]` node of the syntax tree. -/

mutual
/-- The written labels of an operation, added to `acc`. -/
partial def opLabels (o : StrataDDM.Operation) (acc : Array String) : Array String :=
  let acc :=
    if o.name.name == "label" || o.name.name == "declLabel" then
      match (o.args[0]? : Option StrataDDM.Arg) with
      | some (StrataDDM.ArgF.ident _ l) => acc.push l
      | _ => acc
    else acc
  o.args.foldl (fun acc a => argLabels a acc) acc

/-- The written labels of an argument, added to `acc`. -/
partial def argLabels (a : StrataDDM.Arg) (acc : Array String) : Array String :=
  match a with
  | .op o => opLabels o acc
  | .expr e => exprLabels e acc
  | .option _ (some a) => argLabels a acc
  | .seq _ _ l => l.foldl (fun acc a => argLabels a acc) acc
  | _ => acc

/-- The written labels of an expression, added to `acc`. -/
partial def exprLabels (e : StrataDDM.ExprF StrataDDM.SourceRange) (acc : Array String) :
    Array String :=
  match e with
  | .app _ e a => argLabels a (exprLabels e acc)
  | _ => acc
end

/-- The labels the source of `p` writes. -/
def writtenLabels (p : StrataDDM.Program) : Array String :=
  p.commands.foldl (fun acc o => opLabels o acc) #[]

unsafe def evalProgramUnsafe (t : Term) : TermElabM Core.Program := do
  let ty := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) (mkConst ``Core.Program)
  let r ← Term.evalTerm (Except String Core.Program) ty
    (← `(Strata.Reflect.coreProgram $t))
  match r with
  | .ok p => pure p
  | .error m => throwError m!"Core type checking failed: {m}"

/-- The type-checked Core program denoted by the term `t : StrataDDM.Program`, with the
locations of its procedures' expressions erased (`coreProgram`). -/
@[implemented_by evalProgramUnsafe]
opaque evalProgram (t : Term) : TermElabM Core.Program

unsafe def evalStringsUnsafe (t : Term) : TermElabM (Array String) :=
  Term.evalTerm (Array String) (mkApp (mkConst ``Array [.zero]) (mkConst ``String)) t

/-- The value of the term `t : Array String`, computed by compiled code. -/
@[implemented_by evalStringsUnsafe]
opaque evalStrings (t : Term) : TermElabM (Array String)

end Strata.Reflect
