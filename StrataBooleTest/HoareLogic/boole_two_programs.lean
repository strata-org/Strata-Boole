/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline

/-! # Programs and the names of their reflections

The names `boole_reflect` and `boole_prove` give are a function of the program. For the program
`p`, the Core program is `p_ast`, next to `p`; its procedure `main` is `p.main_ast` and the
theorem of `main` is `p.main_contract`, both under `p`. A program is found in the table of
reflected programs, not by a name built for it.

So several programs may declare a procedure of the same name, two programs in two namespaces may
have the same name, a program may have the name of another program's procedure, and neither the
order of the commands nor the namespace they run in changes a name. -/

namespace Strata.BooleTest.TwoPrograms

/-! ## Two programs that declare `main` -/

def first : StrataDDM.Program :=
#strata
program Boole;

procedure main (n : int) returns (r : int)
spec {
  ensures [res]: r == n;
}
{
  r := n;
};
#end

def second : StrataDDM.Program :=
#strata
program Boole;

procedure main (n : int) returns (r : int)
spec {
  ensures [res]: r == n + 1;
}
{
  r := n + 1;
};
#end

/-! `second` is proved first; the names are the same either way. -/

#guard_msgs in
boole_prove second main

#guard_msgs in
boole_prove first main

example : Core.Procedure := first.main_ast
example : Core.Procedure := second.main_ast

example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple first_ast params "main" :=
  first.main_contract params
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple second_ast params "main" :=
  second.main_contract params

/-- error: boole_prove: `second` declares no procedure `other` -/
#guard_msgs in
boole_prove second other

/-! ## Two programs of the same name

`Left.pgm` and `Right.pgm` are two programs, and each has its own Core program and its own
theorem. The `main` of `Right.pgm` does not meet its contract, and its proof fails. -/

namespace Left
def pgm : StrataDDM.Program :=
#strata
program Boole;

procedure main (n : int) returns (r : int)
spec {
  ensures [res]: r == n;
}
{
  r := n;
};
#end
end Left

namespace Right
def pgm : StrataDDM.Program :=
#strata
program Boole;

procedure main (n : int) returns (r : int)
spec {
  ensures [res]: r == n + 1;
}
{
  r := n;
};
#end
end Right

#guard_msgs in
boole_prove Left.pgm main

/--
error: unsolved goals
case res
n : Int
⊢ n = n + 1
-/
#guard_msgs in
boole_prove Right.pgm main

example : Core.Program := Left.pgm_ast
example : Core.Program := Right.pgm_ast
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple Left.pgm_ast params "main" :=
  Left.pgm.main_contract params

/-! ## A program with the name of a procedure

`holder` declares a procedure `late`, and `late` is also a program. The procedure is
`holder.late_ast`, the program `late_ast`. -/

def holder : StrataDDM.Program :=
#strata
program Boole;

procedure late (n : int) returns (r : int)
spec {
  ensures [res]: r == n;
}
{
  r := n;
};
#end

def late : StrataDDM.Program :=
#strata
program Boole;

procedure main (n : int) returns (r : int)
spec {
  ensures [res]: r == n;
}
{
  r := n;
};
#end

#guard_msgs in
boole_prove holder late

#guard_msgs in
boole_prove late main

example : Core.Procedure := holder.late_ast
example : Core.Program := late_ast
example : Core.Procedure := late.main_ast

/-! ## The namespace of the command

A reflection is next to its program, whatever namespace the command runs in. -/

def third : StrataDDM.Program :=
#strata
program Boole;

procedure main (n : int) returns (r : int)
spec {
  ensures [res]: r == n;
}
{
  r := n;
};
#end

namespace Elsewhere

#guard_msgs in
boole_prove third main

end Elsewhere

example : Core.Program := third_ast
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple third_ast params "main" :=
  third.main_contract params

/-! ## What is refused

A program is reflected once, and a theorem is proved once. The argument of `boole_reflect` is
the name of a program: an expression has no name to bind anything under. -/

/--
error: boole_reflect: `first` is reflected already, as `first_ast`
-/
#guard_msgs in
boole_reflect first

/-- error: `Strata.BooleTest.TwoPrograms.first.main_contract` has already been declared -/
#guard_msgs in
boole_prove first main

/--
error: boole_reflect: the argument must be the name of a program, a definition of type `StrataDDM.Program`; an expression has no name to bind its Core program under
-/
#guard_msgs in
boole_reflect (id first)

/--
error: `holder.late_ast` is not a Boole program: it is not a definition of type `StrataDDM.Program`
-/
#guard_msgs in
boole_reflect holder.late_ast

/-! A name the reflection binds may be taken by another definition. That is reported before
anything is bound, so the reflection that fails leaves nothing behind. -/

def taken : StrataDDM.Program :=
#strata
program Boole;

procedure main (n : int) returns (r : int)
spec {
  ensures [res]: r == n;
}
{
  r := n;
};
#end

def taken.main_ast : Nat := 0

/--
error: boole_reflect: the name `taken.main_ast` is taken; the reflection of `taken` binds its procedure `main` under it
-/
#guard_msgs in
boole_reflect taken

/-- error: Unknown identifier `taken_ast` -/
#guard_msgs in
example : Core.Program := taken_ast

end Strata.BooleTest.TwoPrograms
