/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Lean.Elab.Command

/-! # The table of reflected programs

`boole_reflect` records every program it reflects: the program, the definition bound to its
Core AST, its procedures, and the labels its source writes. The record is saved with the file,
so a file that imports the reflection reads the same table.

The table is what identifies a reflection. `boole_prove` and the tactics look a program up in
it; none of them builds a name and tests whether a definition of that name exists.

This file is not a `module`, as the elaborators that use it are not. -/

open Lean

namespace Strata.Reflect

/-- A procedure of a reflected program. -/
structure ReflectedProc where
  /-- Its name in the program. -/
  name : String
  /-- The definition bound to its Core AST, a `Core.Procedure`. -/
  ast : Name
  /-- Whether it has a body. The contract of a procedure without one is trusted. -/
  hasBody : Bool
  /-- The names of its variables: its parameters and what its body declares at any depth. -/
  vars : Array String
  deriving Inhabited

/-- A reflected Boole program. -/
structure Reflected where
  /-- The program: a definition of type `StrataDDM.Program`. -/
  program : Name
  /-- The definition bound to its Core AST, a `Core.Program`. -/
  ast : Name
  /-- Its procedures, in the order of the program. -/
  procs : Array ReflectedProc
  /-- The labels its source writes. The lowering labels a clause written without a label
  itself; such a label is not one of these. -/
  written : Array String
  /-- The names of its functions and types, which a goal shows as variables. -/
  globals : Array String
  deriving Inhabited

/-- The reflected programs, by program and by AST. -/
structure Table where
  byProgram : NameMap Reflected := {}
  byAst : NameMap Name := {}
  deriving Inhabited

/-- The table with the record `r`. -/
def Table.insert (t : Table) (r : Reflected) : Table :=
  { byProgram := t.byProgram.insert r.program r, byAst := t.byAst.insert r.ast r.program }

/-- The table of reflected programs, saved with each file that reflects one. -/
initialize reflectedExt : SimplePersistentEnvExtension Reflected Table ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Table.insert
    addImportedFn := fun ess => ess.foldl (fun t es => es.foldl Table.insert t) {}
  }

/-- The record of the program `program`, if `boole_reflect` has reflected it. -/
def reflected? (env : Environment) (program : Name) : Option Reflected :=
  (reflectedExt.getState env).byProgram.find? program

/-- The record of the program whose Core AST is the definition `ast`. -/
def reflectedOfAst? (env : Environment) (ast : Name) : Option Reflected :=
  let t := reflectedExt.getState env
  (t.byAst.find? ast).bind t.byProgram.find?

end Strata.Reflect
