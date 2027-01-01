# Verifying Boole programs in Lean: the Hoare route

A Boole procedure can be proved correct in Lean as a theorem about its executions: every
execution of the procedure, under the formal semantics of Strata Core, meets its contract.
This is the Hoare route. It is the second way to verify a Boole program, next to the
verification conditions Boole has used so far.

The running example sums the numbers from 1 to `n`. The names in brackets label the
clauses, and both routes report their results under these names.

```
procedure sumTo (n: int) returns (s: int)
spec {
  requires [nonneg]: (n >= 0);
  ensures [total]: (2 * s == n * (n + 1));
}
{
  s := 0;
  for i : int := 1 to n
    invariant [range]: (1 <= i && i <= n + 1)
    invariant [partial]: (2 * s == (i - 1) * i)
  {
    s := s + i;
  }
};
```

In the Lean examples below, `sumPgm` is this program:
`def sumPgm : StrataDDM.Program := #strata program Boole; … #end`.

## The old route and the new route

Both routes start the same way. Boole is translated to Core, the intermediate verification
language of Strata (`toCoreProgram`), and Core has a formal operational semantics written
in Lean.

### The old route: verification conditions

Strata generates one formula per obligation from the Core program: each invariant on loop
entry, each invariant after an arbitrary iteration, each `assert` and each `ensures`. The
formulas are encoded in SMT-LIB and given to a solver.

```lean
#eval Strata.Boole.verify "cvc5" sumPgm
```

For `sumTo` this reports five obligations, and all five pass. The same formulas can also be
proved in Lean. The tactic `gen_smt_vcs_boole` turns the statement that all generated
formulas are valid into one Lean goal per obligation:

```lean
theorem sumTo_vcs : Strata.smtVCsCorrectBoole sumPgm := by
  gen_smt_vcs_boole
  all_goals grind
```

The goal for the invariant `partial` after one iteration is:

```
case insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_1_partial
⊢ ∀ («n@1» «i@1» «s@2» : Int),
    «n@1» ≥ 0 →
      1 ≤ «n@1» + 1 →
        True →
          1 ≤ «n@1» →
            «i@1» ≤ «n@1» →
              1 ≤ «i@1» ∧ «i@1» ≤ «n@1» + 1 →
                2 * «s@2» = («i@1» - 1) * «i@1» →
                  2 * («s@2» + «i@1») = («i@1» + 1 - 1) * («i@1» + 1)
```

The variables are numbered copies of the program's variables, and the hypotheses are the
facts the generator collected on the path to the obligation.

Either way, what is established is that the generated formulas are valid. That the program
is then correct rests on the generator and on the SMT encoding, and neither is proved
correct. With the solver, the solver is trusted too. In Lean the solver is not, but the
step from the encoded formulas to Lean goals is: `#print axioms sumTo_vcs` lists a bridge
axiom that the tactic generates and `native_decide`, next to Lean's standard axioms. The
tactic refuses every formula the bridge does not cover (strata-org/Strata#1488,
strata-org/Strata#1490), which today includes every formula that mentions a datatype.

### The new route: Hoare triples

The contract is stated directly as a Hoare triple over Core's semantics: every execution of
the procedure from a state that satisfies the precondition meets the contract. No formula
is generated. The proof applies rules for assignment, sequence, loop and so on, and each
rule is a theorem, proved once from the semantics. The obligations are the same five, but
they are now goals of a Lean proof of that triple. The goal for the same invariant is:

```
case step.partial
n : Int
hnonneg : n ≥ 0
i s : Int
hrange : 1 ≤ i ∧ i ≤ n + 1
hpartial : 2 * s = (i - 1) * i
hguard : i ≤ n
⊢ 2 * (s + i) = (i + 1 - 1) * (i + 1)
```

The arithmetic is the same on both routes. On the old route it is a formula the generator
produced. On the new route it is a step in a proof about the program's executions.

```mermaid
flowchart TD
    B["Boole program"] -->|toCoreProgram| C["Strata Core program"]
    subgraph old ["Old route: verification conditions"]
        V["VC generation and SMT encoding"] --> S["cvc5, or Lean via gen_smt_vcs_boole"]
    end
    subgraph new ["New route: Hoare triples"]
        H["Core.Logic.Hoare: contract as a triple"] --> T["tactics apply the proved rules"]
        T --> G["lifted goals over Lean values"] --> P["Lean proof"]
    end
    C --> V
    C --> H
    O["Core operational semantics"] -. rules are theorems about it .- H
```

| | Old route | New route |
| --- | --- | --- |
| What is established | the generated formulas are valid | every execution meets the contract |
| Trusted, beyond the translation to Core | Strata's transformation phases, the VC generator, the SMT encoding, and the solver or the bridge into Lean | Core's semantics, the definition of the triple, and the reflection of the program into Lean (see [Trusted base](#trusted-base)) |
| Effort | automatic | a fixed tactic script, then the remaining goals by automation or by hand |
| Coverage | all of Boole with the solver, no datatypes in Lean | a subset, see [What is covered](#what-is-covered) |

## What the theorem says

Strata defines, for each procedure, a proposition called its contract triple. The theorem
for `sumTo` is:

```lean
theorem sumTo_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple sumPgm_ast params "sumTo"
```

`sumPgm_ast` is the Core program obtained from the Boole source. `params` fixes which names
an initial state reserves, and the theorem holds for every choice of it. Unfolded, the
triple says: take any initial state in which the `requires` clauses hold, the axioms
declared before the procedure hold, and every parameter and result has a value of its
declared type. Then, for every execution of the body from that state,

1. every `assert` the execution reaches holds, whether or not the execution finishes, and
2. if the execution finishes, the `ensures` clauses hold in the final state.

An `assume` restricts both: an `assert` is asked only where the assumptions before it
hold, and the `ensures` only for executions whose assumptions hold.

A clause marked `free` is the exception. A `free ensures` is not part of the theorem: it is
not checked on the body. A call of a procedure without a body gets every `ensures` of the
callee as a hypothesis, the `free` ones included, as Core's semantics assumes them. A
`free requires` is asked at every call like any other `requires` (`boole_free.lean`).

Execution means execution under Core's operational semantics, an inductive relation in
Strata with one rule per construct. The theorem quantifies over it directly.

A function declared without a body is not fixed: the theorem holds for every
interpretation of it that satisfies the axioms.

This is partial correctness. Nothing is claimed about termination, which is a separate
proof (see [Next steps](#next-steps)).

Strata proves that a contract triple implies its own notion of a correct procedure, the
one its verifier is specified against
(`procedureAssertsValidOnTraces_of_contractTriple`).

## A proof, step by step

```lean
import StrataBoole.HoareLogic.Pipeline

boole_reflect sumPgm

theorem sumTo_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple sumPgm_ast params "sumTo" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals first | omega | grind
```

1. `boole_reflect sumPgm` runs the translation to Core and Core's type checker, and binds
   the result as the Lean definition `sumPgm_ast`, and each procedure as `sumPgm.<name>_ast`.
   This happens on every build, so the theorem is always about the current source.
2. `hoare_contract` opens the triple and applies the Hoare rules to the body. At a loop it
   takes the invariant from the program. One implication is left: the entry condition
   implies everything the rules ask for.
3. `hoare_vcs` splits that implication into one goal per obligation. These goals still
   speak about Core: about stores, and about what an expression evaluates to in a store.
4. `hoare_lift` turns each goal into ordinary Lean mathematics, with lemmas that say what
   each operator evaluates to: a variable of type `int` becomes an `Int`, Core's `+`
   becomes Lean's `+`, a quantifier becomes a Lean quantifier.
5. The goals that remain are the mathematics of the program, and any Lean method applies:
   `omega`, `grind`, a proof by hand, or lean-smt's `smt`, which calls cvc5 and replays
   the solver's proof in Lean, so the solver finds the proof and Lean checks it.

`boole_prove sumPgm sumTo` does all of this in one command and names the theorem
`sumPgm.sumTo_contract`. `boole_prove sumPgm sumTo with tac` closes the goals with `tac`.

A program is reflected once, and `sumPgm_ast` stands next to `sumPgm` whichever file reflects
it. So a program that several files prove things about is best reflected in the file that
defines it: two files that each reflect an imported program cannot be imported together.

For `sumTo`, lifting leaves five goals: `range` and `partial` for the invariants on loop
entry, `step.range` and `step.partial` for the invariants after one iteration, and
`exit.total` for the postcondition after the loop. A goal is named after the clause it
checks, with the path to it in front: `step.` in a loop body, `exit.` after a loop,
`then.` and `else.` in a branch. A hypothesis `h<label>` is the clause with that label,
and `hguard` is the condition of the loop or branch. A clause without a label is numbered,
as in `inv_1`. The goal `step.partial` is shown in the comparison of the two routes, and
`exit.total` is:

```
case exit.total
n : Int
hnonneg : n ≥ 0
i s : Int
hrange : 1 ≤ i ∧ i ≤ n + 1
hpartial : 2 * s = (i - 1) * i
hguard : ¬i ≤ n
⊢ 2 * s = n * (n + 1)
```

A goal that cannot be closed points at the program. With the factor 2 forgotten in the
postcondition, `ensures [total]: (s == n * (n + 1))`, the proof of `sumTo` stops at:

```
error: unsolved goals
case exit.total
n : Int
hnonneg : n ≥ 0
i s : Int
hrange : 1 ≤ i ∧ i ≤ n + 1
hpartial : 2 * s = (i - 1) * i
hguard : ¬i ≤ n
⊢ s = n * (n + 1)
```

Values of type `int`, `bool` and `bv n` become Lean's `Int`, `Bool` and `BitVec n`. A value
of any other type, such as a sequence or a datatype, stays abstract: its type becomes a
type variable. A function of the program, and an operator that is not lifted, becomes a
function variable. The program's axioms and the definitions of its functions become
hypotheses, named as in the program.

## The benchmark: `sum_of_slice`

`sum_of_slice` comes from dalek-lite, a version of the curve25519-dalek library verified in
Verus. It adds up a slice of scalars modulo the group order. The Boole program is
translated from the Verus source and has a loop with six invariants, a call to
`Scalar_add` in the loop body, a recursive specification function and 19 axioms, 12 of
them the `nat` library's.

| | Old route | New route |
| --- | --- | --- |
| File | `StrataBooleTest/dalek_sum_of_slice.lean` | `StrataBooleTest/HoareLogic/dalek_lift.lean` |
| Result | cvc5 proves all 35 obligations | the contract triple is proved: lifting leaves 7 goals, closed by `smt [*]`, and in a second proof by hand |
| Checked by Lean | no: the formulas mention the `nat` datatype, which the bridge refuses | yes, and the proofs depend on Lean's three standard axioms only |

Both routes check one program, the translator's output: the second file imports it from
the first. `Scalar_add` is declared without a body in it. In the 7 goals the scalars, the
sequences and `nat` are abstract types, and the 19 axioms and the function definitions are
hypotheses.

Still open for `sum_of_slice`:

- The contract of `Scalar_add` is trusted on both routes. Proving it needs its body in
  Boole.
- The 19 axioms are assumed, and nothing shows that they are consistent.
- Termination of the loop is not proved.
- The translation from Verus to Boole is not verified.

## Trusted base

A proved contract triple is checked by Lean's kernel and depends on Lean's three standard
axioms only (`propext`, `Classical.choice`, `Quot.sound`). The tests pin this with
`#print axioms`. For the theorem to mean that the Boole procedure meets its contract,
the following is trusted:

| Trusted | Why | Removed by |
| --- | --- | --- |
| Core's semantics and the definition of the contract triple | They are the statement of the theorem: what an execution is, and what it means to meet a contract. | nothing: this is the specification |
| The Boole front end: the parser, the translation to Core (`toCoreProgram`) and Core's type checker | The theorem is about their output. Boole has no semantics of its own yet. | a semantics for Boole that the translation is proved to preserve |
| The reflection | `boole_reflect` computes that output with compiled code and writes it out as a term, with source locations erased. That the term is the output is checked, not proved: each time, `boole_reflect` runs the translation again and compares the result with the term, also with compiled code. `core_reflect`, which the tests use for programs written in Core, does not make this comparison. | a kernel-checked equality |
| The program's axioms and the definitions of its recursive functions | They are assumed. If nothing satisfies them, the theorem holds vacuously. | a model that satisfies them |
| The contract of a procedure declared without a body | It is assumed at each call. | a body and a proof of its triple |
| The contract as written | The theorem proves this contract, whatever was intended. | |

Not trusted: the tactics, the Hoare rules, the lifting lemmas, `omega`, `grind`, lean-smt
and cvc5. Each only builds a proof term, which the kernel checks for each program.

Not claimed: termination, and the preconditions of functions (see
[Next steps](#next-steps)).

The old route trusts every row of the table as well, except the first and the third. What
it trusts in their place is in the comparison of the two routes.

A change of semantics reaches the proofs as follows. The rules of Core's semantics are the
constructors of an inductive relation, and each Hoare rule is a theorem proved from them.
If the meaning of a Core construct changes, its rule no longer holds as stated. Once the
rule is restated, the tactics produce different goals, and a proof that relied on the old
meaning fails. For Boole, the meaning of a construct is its translation: a different
translation gives a different Core program in the statement of the theorem.

## What is covered

| | Covered | Not yet |
| --- | --- | --- |
| Statements | assignment, declarations with or without a value, `havoc`, `assume`, `assert`, `check`, `choose`, blocks, `if` and `if *`, `while`, `while *` and `for` with invariants, `exit` | an `exit` inside a branch or a loop that leaves an outer block; a function declared inside a body |
| Procedures | `requires` and `ensures`, several results, global variables with `modifies` and `old`, a call of a procedure without a body | a call of a procedure with a body; a call of a procedure with `inout` parameters, so also of one that modifies a global; a call with a function or a datatype declared between callee and caller; a procedure with type parameters |
| Operators lifted to Lean | on `int`: `+`, `-`, `*`, `div`, `mod`, the comparisons; on `bool`: `&&`, `\|\|`, `==>`, `<==>`, `!`; `==`, `if … then … else`, `∀` and `∃` over `int` | the `bv` operators: they stay function variables, so a goal that needs their meaning cannot be closed; the value of `div` and `mod` at zero, which Core leaves open: `a div b` is `if b = 0 then Int.Div a 0 else a / b` where `b` is not known to be non-zero, with `Int.Div` a function variable; a quantifier over `bool`, whose bound variable is not read as a `Bool`; a literal of type `real` |
| Other types and functions | kept abstract, as described under [A proof, step by step](#a-proof-step-by-step): sequences, maps, datatypes, `nat`; equality between two such values; a function or a constructor at any number of arguments | the laws of maps, sequences and datatypes, unless the program states them as axioms; the definition of a function with more than two parameters or with a large body: it gives no hypothesis; `distinct` and `lemma` declarations: they give no hypothesis |

`cover` is accepted and gives no goal: it is a reachability check, which a triple does not
express. How to state it next to a triple is open.

A statement without a rule stops the tactic with an error that names the statement.
Nothing is proved vacuously. A condition the lifting does not read is left as a goal about the
model, which cannot be closed.

## How it is built

Strata provides the logic (`Strata/Languages/Core/Logic/`):

- `Triple`, a Hoare triple over Core's operational semantics. It covers every model of the
  functions in scope: every interpretation of them in which a function with a body is that
  body.
- The rules, each a theorem: `set`, `init`, `havoc`, `assume`, `assert`, `check`, `seq`, `block`,
  `exit_cons`, `ite`, `while_rule` and `Procedure.call_of_contract`.
- `Procedure.contractTriple`, the triple of a procedure's contract described above, with
  `old` snapshots for the parameters a procedure modifies.
- Evaluation of expressions as denotation in the model, with a lemma per built-in operator
  that says what it evaluates to (`Strata/Languages/Core/FactoryOpsEvalProps/`).

Strata's own proofs with these rules are written by hand. This package adds the
automation (`StrataBoole/HoareLogic/`):

| Module | Content |
| --- | --- |
| `Reflect/` | `boole_reflect`: the type-checked Core program of a Boole program as a Lean term |
| `Hoare/Rules.lean`, `Hoare/Proj.lean`, `Hoare/WP.lean` | the rules in weakest-precondition form, proved from Strata's, with `if *`, `while *`, `cover` and blocks that declare variables |
| `Hoare/Contract.lean`, `Hoare/Call.lean` | opening a contract triple; the call of a procedure without a body |
| `Hoare/Tactic.lean` | `hoare_contract`, `hoare_vcs`, `hoare_lift` |
| `Hoare/Lift/`, `HoareLift.lean` | the lifting lemmas, for conditions with and without quantifiers |
| `Lift/Names.lean`, `Delab.lean` | goal names from the program's labels; Core's own notation for the AST inside goals |
| `Pipeline.lean` | `boole_prove` |

The tests are in `StrataBooleTest/HoareLogic/`, and `lake build StrataBoole StrataBooleTest`
builds and checks everything:

| File | Content |
| --- | --- |
| `demo_pipeline.lean` | the tactics one at a time and then as one command, on small programs (`sumTo` among them), and a failing proof |
| `dalek_lift.lean` | `sum_of_slice`, by `smt` and by hand |
| `boole_*.lean` | one feature each, from Boole: calls, `exit`, functions, globals, `smt`, `free` clauses, procedures without a body, the variables a loop writes, clauses without a label, the names of goals and hypotheses, reflection, several programs and their names, a program from an imported file, a private program, equality at a sequence, an abstract type and a datatype, operators with three operands or more, the display of a program inside goals |
| `hoare_*_core.lean` | the tactics on Core programs: calls, a loop over a map, variables a loop does not write, locals, `havoc`, nondeterminism and `cover`, operators, quantifiers |
| `hoare_single_rules.lean` | a contract opened by hand, then one rule at a time: `hoare_block`, `hoare_ite`, `hoare_loop`, `hoare_call`, and `hoare_wp` for the rest |
| `hoare_max2.lean`, `hoare_lift_forall.lean` | a proof and a lifting done by hand against Strata's rules, without the tactics |
| `generic_datatypes.lean` | a prototype of one generic model for all datatypes, with `nat` as the example |

Design decisions:

- Build on Strata's Hoare logic, not on a semantics of our own. The rules are already
  proved against the semantics Strata's verifier is specified against.
- A deep embedding with shallow goals: the program stays data, and the user sees goals
  over Lean values. The goals come from lifting, not from a monadic encoding of the
  program.
- Core first, then Boole. Core is where the proved semantics lives, so a semantics for
  Boole has something to agree with.

## Next steps

- **Calls.** Callees with a body and with `inout` parameters. Strata's rule for a call
  asks that every run of the callee's body writes only its outputs and leaves them typed.
- **Bit-vectors.** Lifting of the `bv` operators to the operations of Lean's `BitVec`.
- **Termination.** Strata has total-correctness triples (`HoareTotal.lean`,
  `Procedure.contractTripleTotal`), and `TripleWith.of_partial_of_true` gives the total
  triple from the partial one and a total triple with postcondition `True`. So
  termination needs a measure per loop and leaves the partial proof unchanged.
- **Consistency of the axioms.** Show that a model of the program's functions and axioms
  exists, which rules out a triple that holds vacuously. For a recursive function this
  includes its termination. For `nat`, the library's axioms would then be proved of the
  intended natural numbers and no longer assumed. Datatypes in the model come from one
  generic carrier (strata-org/Strata#1493).
- **Function preconditions.** A precondition of a function is an annotation, and the
  function is total in the model. So reading a sequence out of bounds is not an error for
  the triple. The checks the old route makes for this are a separate property, to be
  stated beside the triple.
- **A semantics for Boole**, with a proof that the translation to Core preserves it. This
  removes the translation from the trusted base. It matters most where the translation
  does real work: global variables, `old`, `nat` and `for` loops. This work has started.

## Strata changes this route relies on

The package pins a strata-org/Strata main that has all of the following.

| Change | Gives the route |
| --- | --- |
| strata-org/Strata#1498 | rules for `havoc`, `assume`, `assert` and a declaration without a value |
| strata-org/Strata#1492 | public unfolding lemmas for quantifiers and binders, for lifting |
| strata-org/Strata#1499 | the contract triple assumes the axioms declared before the procedure, and a proved triple gives Strata's notion of correctness |
| strata-org/Strata#1501 | the callee's axioms at a call from the caller's entry, and a frame rule for facts about the functions in scope |
| strata-org/Strata#1502, landed as commit `66cf4e299` | the constructors, testers and destructors of a datatype among the functions visible to a procedure |
| strata-org/Strata#1506 | evaluation lemmas for sequences and the Boolean connectives |
| strata-org/Strata#1507 | evaluation lemmas for integer division and remainder |

strata-org/Strata#1493 (datatypes in the SMT denotation, with the generic carrier) is open.
Nothing here needs it yet. It is the first step for the old route to take datatypes into
Lean, and its carrier is the one for the models of Next steps.

## Related work

Strata now has a tactic of its own for contracts, `gen_hoare_vcs`, added after the Strata
commit this package uses. It does not prove the contract of the program as written. Strata's
verifier first rewrites a program: a loop becomes checks of its invariant, and a call becomes
the assumption of the callee's `ensures`. `gen_hoare_vcs` proves the contract of the rewritten
program. That the original program then meets its contract depends on the rewriting being
correct; Strata proves this for some of the rewrites, but it is not part of this theorem. The
tactic also runs the rewriting code and accepts its result through `native_decide`, which adds
an axiom to the proof. The route described here proves the contract of the program before any
rewriting, handles loops and calls with Strata's proved rules, and adds no axiom.

Other approaches to program verification inside Lean:

- [Foundational Multi-Modal Program Verifiers (Loom, POPL'26)](https://ilyasergey.net/assets/pdf/papers/loom-popl26.pdf):
  a framework for verifiers on a shallow monadic embedding, which derives the generator of
  verification conditions from the monad.
- [Velvet (CAV'26)](https://ilyasergey.net/assets/pdf/papers/velvet-cav26.pdf): a
  verifier in the style of Dafny inside Lean.
- [ilyasergey/lean-vcgen-tutorial](https://github.com/ilyasergey/lean-vcgen-tutorial): a
  tutorial that builds a generator of verification conditions for a deeply embedded
  language with Lean's `vcgen`.
