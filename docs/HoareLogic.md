# Verifying Boole programs in Lean

## Goal

Verify Boole programs in Lean with proofs that are sound by construction. Today's Lean
path, `gen_smt_vcs_boole`, trusts the VC generator, the SMT encoding and a bridge axiom;
strata-org/Strata#1488 showed it could prove `False`, and strata-org/Strata#1490 closed
that by refusing every VC the denotation does not cover. This route aims to trust only
Core's semantics and Lean (see Trusted base). Its goals range over Lean values, so Lean
tactics work on them without a solver. Boole programs reach it through their lowering to
Core.

```mermaid
flowchart TD
    B["Boole program"] -->|toCoreProgram| C["Strata Core program"]
    subgraph solver ["Solver path"]
        V["VC generation and SMT encoding"] --> S["cvc5, or Lean via lean-smt"]
    end
    subgraph lean ["Lean path"]
        H["Core.Logic.Hoare: contract as a triple"] --> T["tactic applies the proved rules"]
        T --> G["lifted goals over Lean values"] --> P["Lean proof"]
    end
    C --> V
    C --> H
    O["Core operational semantics"] -. rules are theorems about it .- H
```

## What Strata provides

`Strata/Languages/Core/Logic/` is a Hoare logic for Core over Core's own operational
semantics:

- `Triple π params Pre ss Post factory`, quantified over every model of `factory`
  (`Lambda.Interp`). A model satisfies the factory's axioms. One is shown to exist for
  Core's own factory (`Core.factoryInterp`: maps as functions, sequences as lists, sets as
  predicates), none for a program's.
- Proved rules: `cmd`, `set`, `init`, `seq`, `block`, `exit_cons`, `ite`, `while_rule`
  (partial correctness) and `Procedure.call_of_contract`.
- `Procedure.contractTriple`: `requires` and `ensures` as the triple to prove, with `old`
  snapshots and typed parameters and clauses. Its factory is Core's operators plus the
  functions declared before the procedure, with or without body
  (`Program.factoryBeforeProcedure`). Datatype declarations add their constructors,
  testers and destructors (strata-org/Strata#1502). Its
  precondition assumes the axioms declared before the procedure
  (`AxiomsBeforeProcedureDecl`), since strata-org/Strata#1499.
- Strata's notion of correctness, `ProcedureAssertsValidOnTraces.denote`: every assertion
  on every run is valid and the postconditions hold, from entry environments satisfying
  the axioms declared before the procedure (`AxiomsBeforeProcedureDecl`).
  The partial triple also asks that the assertions of every finite execution hold,
  finished or not, so a proved contract triple gives all of this notion
  (`procedureAssertsValidOnTraces_of_contractTriple`) without a termination premise. The
  rules kept their signatures; only proofs that unfold the triple change.
- Denotational evaluation (since November 2026): `Expression.eval` is `LExpr.denoteEval`
  over the factory and a model of it, and stores hold semantic values. Lifting lemmas
  exist for `+`, `-`, `*` and the comparisons on `int`, three `bv16` operators, free
  variables, `==` and `if` (`IntEvalProps.lean`, `BitVecEvalProps.lean`), with a generic
  one for any binary operator that has a concrete evaluation (`eval_app2_op`).

Its tests prove procedures by hand, with `native_decide` for facts about the AST, among
them ones with axioms, datatypes, maps and sequences. There is no automation and its
authors plan none: the triple is their specification of partial correctness, and
generating verification conditions against it is open to others. So the tactic is ours to
build, on a stable target.

## Plan

1. **Tactic.** Prove Strata's contract triple. Its precondition has the axioms declared
   before the procedure, as Strata's notion of correctness assumes them, and a proved
   triple gives all of that notion (`procedureAssertsValidOnTraces_of_contractTriple`).
   Apply the rules
   backwards and discharge their side conditions: `exitsCoveredByBlocks`, and `PostWF` for
   a block that declares nothing, by evaluation on the concrete AST; `PostWF` for a block
   with declarations from `denoteEval_congr`, since a postcondition does not read the
   variables the block drops; and for a call `bodyFrame` and `bodyOutputsTyped`, which are
   facts about every run of the callee's body. The rules for `assume`, `assert`, `havoc`
   and a declaration without initialiser came with strata-org/Strata#1498. The result is one
   goal per `assert`, loop invariant and `ensures`, over the store. This is `core_vcgen`
   of the `StrataBoole/Deep/` experiment (fork branch `exp/deep-embedding`), retargeted to
   Strata's `Triple`.
2. **Lifting.** Turn each goal into a proposition over Lean values: a store slot of type
   `int` is an `Int`, and evaluating an operator on values is the Lean operation. These are
   lemmas in Strata, next to its `IntEvalProps`.
   - Done: the integer operators and comparisons, equality and conditionals.
   - In review: the Boolean connectives, `Sequence.length`, `select` and `select!` with the
     facts their axioms give in every model, and that the factory of any procedure
     resolves the built-ins as `Core.Factory` does (strata-org/Strata#1506); `div` and
     `mod` at a non-zero divisor (strata-org/Strata#1507).
   - In `StrataBoole/HoareLogic/HoareLift.lean`, until Strata has them: the Boolean of an integer
     equality, reading a variable of the store inside a denotation, and a function as its
     body from a factory lookup.
   - The `bv` operators and conversions and `Map` follow when a program needs them.

   Lifting a clause takes five steps, done by hand once in
   `StrataBooleTest/HoareLogic/hoare_lift_forall.lean` for a quantified clause of the shape
   `dalek_sum_of_slice` has:
   1. evaluation to `true` is the denotation being `true`
      (`LExpr.denoteEval_eq_ofBool_iff`);
   2. the store types the variables as the clause does, so annotating changes nothing
      (`LExpr.annotateFvars_eq_self`);
   3. Strata's `denotes` tactic computes the denotation: a quantifier becomes a Lean `∀`,
      the body a term in the model's operators;
   4. a variable read from the store is the value the store holds
      (`HoareLift.fvarVal_of_store`);
   5. the built-in operators are their Lean operations (the `_opInterp_of_lookup` lemmas),
      and a user function is its body where the proof needs it
      (`HoareLift.opInterp_of_body`).

   So the lemmas for the benchmark are there once the two pull requests merge, and what is
   left of this step is the tactic that runs the five steps. Its code has to live in a
   module that imports Strata's denotation modules with `import all`, since `denotes` and
   its lemmas are internal to them.

   This is `core_lift` of the same experiment.
3. **Boole entry.** `Strata.Boole.typeCheck` gives the type-checked Core program of a
   `#strata program Boole` block as a Lean term, and the triple is stated on its
   procedures, as in `hoare_max2.lean`. A reflection command on a fork branch wraps this.
4. **The model, in Strata.** Not needed to prove a triple, needed to trust one.
   - Datatypes: done upstream. Constructors, testers and destructors are in the visible
     factory (`Program.factoryBeforeProcedure` folds with `Decl.addToRuntimeFactory`,
     strata-org/Strata#1502), and the model's datatype laws are disjointness, injectivity,
     inversion and induction.
   - A model exists for a program's factory with its axioms, built on the carrier
     (Decisions). This rules out a vacuous triple, and proves the `nat` bridge axioms of
     the intended `nat` instead of assuming them. A model holds every function to its
     body, so termination of recursive functions belongs here: a terminating definition
     always has a solution, a non-terminating one may have none.
   - At a call, the callee's axioms are shown in the callee's entry store
     (`call_of_contract` asks for them). For axioms that read no variable and a callee
     declared no later than the caller, they follow from the caller's entry
     (`AxiomsBeforeProcedureDecl.callee`, strata-org/Strata#1501), and
     `Hoare.frame_factory` carries the caller's entry assumption to each call.
   - Function preconditions, stated beside the triple. A precondition is an annotation and
     a function stays total, so the triple holds without it; the checks the solver path
     makes, such as sequence bounds, are a separate property.
   - Rules for nondeterministic `if` and `while`.
5. **Boole semantics.** A Boole interpreter proved to agree with `toCoreProgram`, so that
   Boole has a meaning in its own terms and the lowering is proved, not trusted. It
   follows steps 1 to 3 because the agreement theorem needs Core's semantics on the other
   side. It is not for running programs; Strata's `StatementEval.lean` does that. Its
   prerequisites are merged (strata-org/Strata-Boole#25, #26). Candidate: Velvet's
   nondeterministic state monad with its VC generator.

Milestones: `max2`, the counting loop of `demo.lean`, a loop over a sequence, `find_max`,
then the benchmark below.

## Decisions

- Build on `Core.Logic.Hoare`, not on a semantics of our own. `Deep/`'s `Exec` is not
  connected to Core's semantics, and an interpreter with an adequacy proof would redo what
  Strata's rules already prove.
- Core first, then Boole: Core is where the proved semantics lives, so a Boole semantics
  has something to agree with.
- Goals over Lean values come from lifting, not from a monadic encoding, so
  `Std.Do`/`mvcgen` is off the path.
- Failure is never vacuous: a construct the tactic cannot handle leaves its goal open.
- Termination is a separate proof. The tactic proves the partial triple. Strata has
  total-correctness triples since November 2026 (`Core.Logic.HoareTotal`,
  `Procedure.contractTripleTotal`, a `while_rule` with a natural-number measure), and
  `TripleWith.of_partial_of_true` gives the total triple from the partial one and a total
  triple with postcondition `True`. So termination needs only a measure per loop, reuses
  the partial proof unchanged, and follows the benchmark.
- Datatypes: keep Strata's approach of stating their laws as conditions on every model,
  and supply the model from one generic carrier, a single inductive of constructor
  applications with a well-sortedness predicate (`DT.Carrier`, strata-org/Strata#1493,
  written for the SMT denotation). `nat` is its `pos`/`nat` with `toInt` by structural
  recursion. Per-program Lean inductives (strata-org/Strata#1480, closed) are not used: the SMT
  path's goals must equal its denotation, which is over the carrier too. Readable goals
  are notation added later.
- This is a deep embedding with shallow goals: the program stays data, and the user sees
  goals over Lean values.

## Coverage

| Core | State |
| --- | --- |
| assignments, `init` with or without a value, `havoc`, `assert`, `assume`, blocks, `exit`, deterministic `if` and `while`, `call` | rules exist |
| `if *`, `while *`, loop measures, `cover` | to add |
| `int`, `bool`, `bv n` | lifted: `+`, `-`, `*` and comparisons on `int`, `&&`, `\|\|`, three `bv16` operators; the rest to add (step 2) |
| `Map`, `Sequence`, `Set`, `string` | constrained in every model; lifting to add (step 2) |
| functions, with or without body | in the model |
| `axiom` | through `AxiomsBeforeProcedureDecl` (step 1); assumed until step 4 |
| datatypes, `nat` | constructors, testers and destructors in the visible factory (strata-org/Strata#1502), with disjointness, injectivity, inversion and induction |

## Target: `dalek_sum_of_slice`

`StrataBooleTest/dalek_sum_of_slice.lean` is the program this route has to reach. On this
branch it is checked on the solver path only, with all 36 obligations passing as on the
frozen demo branch; the demo's kernel stage relied on the trusted bridge of
`gen_smt_vcs_boole` and is not carried over. On the current Strata it type checks, both
contracts pass `contractChecksTyped`, and caller and callee see the same factory, as
`call_of_contract` requires.

| It uses | Step |
| --- | --- |
| a `for` loop with six invariants and a `call`, `exit`, `assume`, two declarations without initialiser | 1 |
| `&&`, `==>`, `<=`, `<`, `Sequence` `select` and `length`, a quantified `requires` and invariant, functions to unfold (`Scalar_add_req`, `scalar_congruent_nat` and those they call) | 2 |
| 19 axioms, 12 of them the `nat` library's | assumed until 4 |

- `nat` is used only through its library and those axioms, so the proof should need no
  datatype reasoning and does not wait on step 4.
- `as_uint`, `select!` and the byte arithmetic occur only in the body of `u8_32_as_nat`,
  which the proof does not open. `Int.Mod` enters through the `nat` library's axiom for
  `nat.mod`, not through the procedure.
- The callee is trusted. Its body gives the result an arbitrary value and assumes each
  `ensures` (`assume [trusted_k]`), so a call can run and what the callee promises is
  its contract. A body `assume false` would also meet the contract, but a call runs the
  callee's body, and every obligation of the caller after the first call would hold
  vacuously.
- Lifted goals stay within what lean-smt closes (`Int`, `Bool`, `BitVec`): sequences as
  a length and an index function, `nat` through `nat.toInt`.

## Trusted base

What a proved triple rests on, beyond Lean's kernel, Core's semantics and the contract as
written:

| Trusted today | Removed by |
| --- | --- |
| the Boole to Core lowering | step 5 |
| the contract of a procedure declared without a body: its `ensures` are assumed at every call and never checked, as in Boogie; its `requires` are still checked at every call (`StrataBooleTest/HoareLogic/boole_trusted.lean`) | giving the procedure a body and proving its contract |
| the program's axioms, and that a model of the program with them exists, which for recursive functions includes their termination | step 4 |
| the Lean compiler, through `native_decide` on facts about the AST | kernel-checked facts in the tactic |

Function preconditions and the termination of loops are not assumed: the partial triple
does not claim them, and each is a separate proof (step 4 and Decisions).

The solver path trusts the lowering and the axioms too, and in addition Strata's
transformation pipeline, the SMT encoding and the solver. The tactic needs no adequacy
theorem: it builds a proof from rules that are theorems about the semantics, and the
kernel checks that proof for each program.

## Status

- Everything this document describes is in `StrataBoole/HoareLogic/`, with its tests in
  `StrataBooleTest/HoareLogic/`.
- Steps 1 to 3 are automated for integer programs. `boole_prove pgm proc`
  (`StrataBoole/HoareLogic/Pipeline.lean`) proves `Procedure.contractTriple` for a
  procedure of a Boole program with `hoare_contract`, `hoare_vcs`, `hoare_lift` and `omega`
  or `grind`. The milestone is reached: `max2` and the counting loop of `demo.lean`
  (`StrataBooleTest/HoareLogic/demo_pipeline.lean`).
- `hoare_contract` and `hoare_vcs` apply weakest-precondition rules proved from Strata's,
  `if *` and `while *` included (`StrataBoole/HoareLogic/Hoare/`), and leave one goal per
  `assert`, invariant and `ensures`, named after its clause.
- `hoare_lift` (`StrataBoole/HoareLogic/Hoare/Lift/`) lifts the `int` and `bool`
  built-ins, `==`, `if … then … else` and `∀`/`∃` over `int` to Lean propositions. A value
  of any other type and an operator without a Lean counterpart are read in the model, and
  the goal is then generalized over the model, so they end as type and function variables.
  The axioms and the function definitions declared before the procedure are hypotheses.
- Also covered: `exit` at the end of its block, `call` of a procedure without a body,
  `bool` parameters, `bv` literals.
- `sum_of_slice` of the dalek benchmark is proved
  (`StrataBooleTest/HoareLogic/dalek_lift.lean`), its goals closed by lean-smt's `smt`.
  `Scalar_add` is declared without a body there, which lowers to an abstract procedure:
  its contract is trusted.
- Not covered yet: `call` of a procedure with a body, `inout` arguments of a call, loop
  measures, the `bv` operators, `choose`.
- `max2` is proved against Strata's triple by hand (`StrataBooleTest/HoareLogic/hoare_max2.lean`):
  `contractTriple_of_core_typed`, then `block`, `block`, `ite` and `set`, side conditions
  by `native_decide`, operators lifted with Strata's lemmas (`IntEvalProps`,
  `BoolEvalProps`) and `StrataBoole/HoareLogic/HoareLift.lean`. It is the specification of the tactic for straight-line
  bodies with `if`.
- What the hand proof settled: under the module system, facts about factory entries need
  `import all` and `simp`, not `rfl`. Typing derivations no longer have to be written:
  Strata's lemmas take the evaluation of the subterms.
- Risk: discharging the side conditions is the bulk of step 1. Strata's hand proof of a
  two-branch `if` is some 25 lines, its call test some 1400 lines for three procedures.
- `StrataBooleTest/HoareLogic/generic_datatypes.lean` is a first prototype of the carrier.

## Strata changes for this route

This branch pins the `integration/lean-route` branch of the fork: Strata main plus the
pull requests below that are still open, strata-org/Strata#1501, strata-org/Strata#1493,
strata-org/Strata#1506, strata-org/Strata#1507 and strata-org/Strata#1483. The pin returns
to strata-org/Strata when they merge.

| Change | State | Used by |
| --- | --- | --- |
| strata-org/Strata#1498: rules `init_nondet`, `havoc`, `assume`, `assert`, and the forms of the last two that read a condition by evaluation | merged | step 1 |
| strata-org/Strata#1492: public unfolding lemmas for quantifiers and binders | merged | quantifier lifting in step 2 |
| strata-org/Strata#1499: the contract triple assumes the axioms declared before the procedure, and a proved triple gives the contract of Strata's notion of correctness | merged | step 1 |
| strata-org/Strata#1501: the callee's axioms at a call from the caller's entry, and a frame rule for facts about the factory | open | calls in step 1 |
| strata-org/Strata#1502: the constructors, testers and destructors of a datatype in the factory visible to a procedure | merged | datatypes in step 4 |
| strata-org/Strata#1493: datatypes in the SMT denotation, with the generic carrier | open, in review | the SMT path now, the model of step 4 later |
| strata-org/Strata#1506: evaluation lemmas for sequences and the Boolean connectives, and the built-ins in the factory of any procedure | open | step 2 |
| strata-org/Strata#1507: evaluation lemmas for integer division and remainder | open | step 2 |
| strata-org/Strata#1496: `Map` and `Sequence` statements had no execution, and models did not have to satisfy their axioms | closed, fixed upstream by the denotational evaluation | step 2 |
| strata-org/Strata#1490: the SMT path refuses the VCs its denotation does not cover | merged | Goal |

The integration branch also carries strata-org/Strata#1483, which concerns the solver path
only. Of step 4, the datatype functions are merged (strata-org/Strata#1502); the rest has
no pull request yet.

## Open questions

- `cover` is a reachability check, not a Hoare fact. How to state it?
- Goal names: carry the program's clause names into the goals the tactic leaves.
- Program models (step 4): how to show that a model of a program's factory and axioms
  exists. Agree the shape with Strata before building.
- Trusted procedures: `Triple` runs a callee's body, so a trusted callee needs a body that
  assumes its contract (Target). That body can go once Core's semantics gives a bodyless
  procedure a meaning.

## Sources

- [Velvet (CAV'26)](https://ilyasergey.net/assets/pdf/papers/velvet-cav26.pdf)
- [Foundational Multi-Modal Program Verifiers (Loom, POPL'26)](https://ilyasergey.net/assets/pdf/papers/loom-popl26.pdf)
- [ilyasergey/lean-vcgen-tutorial](https://github.com/ilyasergey/lean-vcgen-tutorial)
