# Verifying dalek-lite in Lean: results and open work

The goal is a second backend for Verus. A Verus function counts as verified when Lean's kernel
accepts a proof of its contract. No solver is trusted: cvc5 searches for a proof, and Lean checks
it. What remains trusted is the translation from Verus to Core, Core's semantics, and the contracts
that are assumed without a proof, such as those of `external_body` functions (see
[HoareLogic.md](HoareLogic.md#trusted-base)).

This document reports the first run of the whole pipeline on dalek-lite (2026-12-16) and lists every
gap we know of, by component. Each gap has an identifier, such as B9. Gaps marked **open** have no
pull request yet and are free to pick up; see [Order of work](#order-of-work) for what matters most.
Open a draft pull request when you start, so that two people do not work on the same gap.

## The pipeline

```
Verus SST log --Strata-Rust--> Boole program --Hoare route--> Lean goals --lean-smt `smt`--> proof
```

The Hoare route is a sequence of Lean tactics, described in [HoareLogic.md](HoareLogic.md):
`hoare_contract` states the contract of a procedure, `hoare_vcs` splits it into goals, and
`hoare_lift` turns these into goals about ordinary Lean values.

dalek-lite was built with the Verus commit that Strata-Rust pins (`1b51b47a2`). The run used the
`main` branches and these pull requests, all open at the time, and nothing else:

| Pull request | What it does | State |
| --- | --- | --- |
| [Strata-Rust #2](https://github.com/strata-org/Strata-Rust/pull/2) | Writes the program as Boole (`--emit-boole`) | merged |
| [Strata-Rust #3](https://github.com/strata-org/Strata-Rust/pull/3) | Writes clips as functions; without it some terms grow exponentially | approved, not merged |
| [Strata-Rust #4](https://github.com/strata-org/Strata-Rust/pull/4) | Writes a callee whose body is not in the log without a body, so that a call uses its contract | merged |
| [Strata-Boole #39](https://github.com/strata-org/Strata-Boole/pull/39) | Lifts equality at sequences, datatypes and abstract types | open |
| [Strata-Boole #40](https://github.com/strata-org/Strata-Boole/pull/40) | Reads the forms Core prints (`out` parameters, `int.add` and similar) | open |

## Results

| Stage | Functions |
| --- | --- |
| Executable functions and lemmas with a body | 1,410 (329 executable, 1,081 lemmas) |
| Read by Strata-Rust | 1,021 |
| Written as a Boole program | 1,009 (262 executable, 747 lemmas) |
| Accepted by Boole's type checker | 1,009 |
| Of these, with something to prove | 973 (262 executable, 711 lemmas) |
| **Proved in Lean** | **5** (1 executable, 4 lemmas) |

The 36 functions with nothing to prove are lemmas whose whole body is `admit()`.

Each function had one hour, 24 GB of memory and 120 s per `smt` call. This is where the 973 end:

| Where it stops | Executable | Lemmas | Total | Gap |
| --- | --- | --- | --- | --- |
| Reading the program (`#strata`, `boole_reflect`): time | 12 | 0 | 12 | B7 |
| `hoare_contract`: loop left through `exit` | 20 | 0 | 20 | B5 |
| `hoare_contract`: call of a procedure with a body | 1 | 5 | 6 | B6 |
| `hoare_vcs`: time or memory | 215 | 63 | 278 | B1 |
| `hoare_lift`: time or memory | 1 | 226 | 227 | B2 |
| `hoare_lift`: error | 0 | 4 | 4 | B8 |
| `smt`: cannot read the goal | 7 | 290 | 297 | B3, B4, B10 |
| `smt`: no proof found in time | 0 | 80 | 80 | R1, B9, S1 |
| `smt`: time or memory | 5 | 39 | 44 | S2 |
| Proved | 1 | 4 | 5 | |

Three things stand out.

1. **Executable functions stop on program size.** 215 of 262 run out of time or memory in
   `hoare_vcs`. Their programs are large (2.9 MB at the median), because a program carries the
   declarations of its whole module. None of the 251 programs above 500 KB reached `smt`.
2. **Lemmas stop on the number of statements.** Among programs under 500 KB, 360 of 387 with
   fewer than 30 statements reach `smt`; of the 88 with 100 statements or more, none does. Every
   goal carries the axioms of the program, and they are lifted again for each goal.
3. **One term that is not lifted loses the whole goal.** If a hypothesis still mentions Strata's
   model after `hoare_lift`, `smt` cannot read it. In the goals of 27 of the 297 functions we found
   three causes, often together: an unreduced `fun` (24), a quantifier used as a Boolean (19), and
   `%` or `div` (13).

### With Strata-Boole #41

[Strata-Boole #41](https://github.com/strata-org/Strata-Boole/pull/41), opened after the run, lifts
all three kinds of term. We ran 57 functions again with it: the 40 quickest of the 297 that `smt`
could not read, 10 of the 80 without a proof in time, and the 7 that had a proof (the 5 above and 2
`admit()` lemmas).

- `smt` now reads the goals of all 40. One is proved (`lemma_field_add_comm`); the other 39 get no
  proof in time.
- All 7 earlier proofs still hold.

49 of the 57 now stop at `smt`. Their programs show what is missing:

| What is missing | Of the 49 | Of the 973 | Gap |
| --- | --- | --- | --- |
| The contract of a called lemma, so one goal is `false` | 22 | 442 | R1 |
| The postcondition of a called procedure (functions not counted under R1) | 21 | 446 | B9 |
| The meaning of bit operations | 5 | 5 | R8 |
| None of these | 1 | 80 | |

A function in the B9 row can still be proved if it does not need the postcondition. More solver time
does not help: we ran the 22 functions of the B9 row and the last row once more with 600 s per `smt`
call, and none got a proof.

## Open work

### Strata-Rust

The translation is in `StrataRustFrontEnd/SstToCore.lean`.

| | Gap | Functions | Status |
| --- | --- | --- | --- |
| R1 | **Contracts missing from the module log.** Most are vstd arithmetic lemmas, such as `lemma_mod_bound`. Verus's log does not declare them, so Strata-Rust writes a stub with `requires false`. The contract has to come from a log of vstd, or Verus has to write it into the module log | 442 | open |
| R2 | **Write only the declarations a function needs.** With `--only`, the program still has the axioms and types of its whole module. Smaller programs would help B1 and B7 most | all | open |
| R3 | **Functions that are not read.** The reasons are in the next table | 389 | open |
| R4 | **Functions that are read but not written:** a bitwise operator on an unbounded integer (5), a closure nested in a closure (3), an unsatisfied `Clone` bound (1), no reason given (3) | 12 | open |
| R5 | **Skipped spec functions** (recursive ones, `choose`) become uninterpreted: callers know their type but not their value | about 120 | open |
| R6 | **Not supported**, by its own documentation: `async`, executable closures, `dyn Trait`, nested spec closures, `open_atomic_invariant` | not counted | open |
| R7 | **No build runs on a pull request**, and 19 fixtures fail against the Strata version that `main` pins | | open |
| R8 | **`by (bit_vector)`.** Inside a body, Strata-Rust refuses the function (counted in R3). On a whole lemma, such as `lemma_u8_bit_or_is_plus`, it ignores the annotation and writes bit operations without a meaning; it should at least report this. See [Bit-vectors](#bit-vectors) | 144 + 5 | open |

Why functions are not read (R3):

| Reason | Executable | Lemmas |
| --- | --- | --- |
| `assert ... by (bit_vector)` (see R8) | 32 | 112 |
| Recursive lemma (its `decreases` check) | | 117 |
| `by (nonlinear_arith)` | | 42 |
| Array literal | 18 | 20 |
| Broadcast lemma with a body | | 25 |
| `choose` | | 15 |
| Loop condition with side effects | 7 | |
| `&str` | 1 | |

Array literals, `choose` and `by (nonlinear_arith)` look like the easiest to start with; the last
can become an ordinary assertion. Strata-Rust reports every function it does not read and assumes
nothing in its place.

### Strata-Boole

The rules and tactics are in `StrataBoole/HoareLogic/Hoare/`.

| | Gap | Functions | Status |
| --- | --- | --- | --- |
| B1 | **Cost of `hoare_vcs`.** It takes 7 minutes at the median of the functions that finish it. More memory alone does not help: four functions that ran out of it in `hoare_vcs` or `hoare_lift` did not finish with 80 GB and two hours either | 278 | open |
| B2 | **Cost of `hoare_lift`.** The first thing to try is to lift the axioms once per program, not once per goal | 227 | open |
| B3 | **`%` and `div` by a divisor that may be zero**, such as `% p()`. Core gives them a meaning only for a non-zero divisor. They are now lifted to a conditional on the divisor | see finding 3 | [PR #41](https://github.com/strata-org/Strata-Boole/pull/41) |
| B4 | **A `fun` applied to its arguments**, as in vstd's shift axioms | see finding 3 | [PR #41](https://github.com/strata-org/Strata-Boole/pull/41) |
| B5 | **Loops left through `exit`**, which is how Strata-Rust writes every loop | 20 | open |
| B6 | **Calls of a procedure with a body.** Strata has the rule (`Procedure.call_of_contract`); the tactics do not use it yet | 6 | open |
| B7 | **Reading a program from a file.** Lean's `#strata` block takes 14 s at the median and up to 40 minutes, and 10 programs do not finish. Read from a file, all 1,009 are accepted, but Boole has no command for this yet | 12 | open |
| B8 | **`%` by a variable whose value `hoare_lift` has not read yet** is an error. #41 may fix this; the four functions have not been run again | 4 | open |
| B9 | **A caller does not learn a callee's `free ensures`.** Strata-Rust marks the postconditions of a callee without a body as `free`. Strata's semantics assumes them after a call, but the call rule in `Call.lean` passed on only the others. The rule is now proved from the semantics and gives all of them. A `free requires` is still asked at a call, although the semantics assumes it there without a check | 446 | [PR #45](https://github.com/strata-org/Strata-Boole/pull/45), draft |
| B10 | **A quantifier used as a Boolean**, such as one side of an equivalence in vstd's typing axioms for sequences | see finding 3 | [PR #41](https://github.com/strata-org/Strata-Boole/pull/41) |
| B11 | **Other goals that `smt` cannot read:** a conditional of type `bool`, a function passed as an argument, and a bit-vector variable in a program without functions or abstract types. Examples are in `StrataBooleTest/FeatureRequests/hoare_route_gaps.lean` | not counted | open |
| B12 | **Bit-vector operators are not lifted.** See [Bit-vectors](#bit-vectors) | needed for R8 | open |

### lean-smt

| | Gap | Status |
| --- | --- | --- |
| S1 | **`%` and `div`.** The version we use cannot check cvc5's reasoning about them. Every wrapping operation uses `% 2^w` | Fixed upstream ([lean-smt #269](https://github.com/ufmg-smite/lean-smt/pull/269)); needs D3 |
| S2 | **Cost with many hypotheses.** 44 functions run out of time or memory in `smt`. Passing only the relevant hypotheses, not all of them (`[*]`), would help | open |
| S3 | **Bit-vector proofs.** The version we use proves none of our test lemmas. Version `6750ec1` proves some; what is left is under [Bit-vectors](#bit-vectors) | partly fixed upstream ([lean-smt #302](https://github.com/ufmg-smite/lean-smt/pull/302)), needs D3; the rest is open |

### Strata and Strata-DDM

| | Gap | Status |
| --- | --- | --- |
| D1 | **Type names with one dot are not read** (415 programs). The run renamed these types in the program text instead | [Strata-DDM PR #18](https://github.com/strata-org/Strata-DDM/pull/18); then Strata and Strata-Boole have to move to the new version |
| D2 | **`Sequence.select` on a field of a parametric datatype** does not type check | [Strata-DDM PR #17](https://github.com/strata-org/Strata-DDM/pull/17) |
| D3 | **Update to Lean 4.37**, which the newest lean-smt needs (its last version on Lean 4.36 is `6750ec1`). The order is Strata-DDM, Strata, Strata-Boole; all three are on 4.35 | open |
| D4 | **Update Strata-Boole to the current Strata.** Strata-Boole uses Strata `669642412`; `main` is 235 commits ahead, on the same Lean version. The Hoare route has to be ported: the semantics of a call, the call rule and the contract triple changed, and an `assert` is now also assumed by what follows it. D1, D2 and D3 reach Strata-Boole only after this | open |

### Bit-vectors

Verus treats machine integers as integers with bounds, and Strata-Rust does the same. Bit-vectors
are needed only for `by (bit_vector)`: 144 functions with such a block (32 of them executable) and 5
lemmas proved this way as a whole. The target is Lean's own type `BitVec`, which lean-smt reads
directly. Three parts are needed:

1. **Strata-Rust (R8)** writes the fact as a statement about bit-vectors, not about integers.
2. **Strata-Boole (B12)** lifts Core's `bv` operators to those of `BitVec`. Core already defines
   them by the `BitVec` functions, and types and literals are lifted. As with B3, a shift by the
   full width or more and a division by zero need care, because Core gives them no meaning.
3. **lean-smt (S3)** proves the goal. We tested version `6750ec1` (Lean 4.36). It proves
   `a | (b << k) = a + (b << k)`, under the conditions of `lemma_u8_bit_or_is_plus`, at 8 and 16
   bits. It does not yet prove `x | 0 = x` or `(a | b) & m = (a & m) | (b & m)`, because the proof
   step `BV_POLY_NORM_EQ` is not supported, and it times out on
   `(a | b) >> c = (a >> c) | (b >> c)` at 64 bits.

Lean's `bv_decide` proves the first of these at 8 and 64 bits today, but it adds an axiom to each
proof, so such a function would not count as proved here.

## Order of work

1. **B3, B4, B10** (PR #41): the first obstacle for most goals that reach `smt`.
2. **B9** (PR #45) **and R1**: 888 of the 973 functions call something whose contract is missing
   or not passed on. Few of them can be proved before both are done.
3. **D4**, then **D3**, which brings **S1**: many of the goals that #41 makes readable contain `%`.
   D4 comes first because the Lean update starts from the current Strata.
4. **B1, B2, R2**: the cost of the 505 functions that stop in `hoare_vcs` and `hoare_lift`.
5. **B5, B6, B7**.
6. **R3**, easiest first, and bit-vectors (**R8, B12, S3**). B12 does not depend on the steps above.

We repeat the run after each of the first four steps, because each step reveals gaps that the
earlier one hides.

## Reproducing the numbers

Use the `main` branches and the pull requests above that are still open. For each function, write
its Boole program from the log of its module. Verus writes the logs with `--log vir-sst` (see the
README of Strata-Rust).

```
lake exe StrataVerusIngest <module>-sst.vir --only <function> --emit-boole out.st
```

This writes `out.st.32` and `out.st.64`, for the two pointer widths. Put the 64-bit program into a
Lean file in Strata-Boole:

```lean
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline
import Smt
import Smt.Real
open Strata

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def pgm : StrataDDM.Program :=
#strata
<the program>
#end

boole_reflect pgm

theorem contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple pgm_ast params "<procedure>" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  all_goals smt (timeout := .some 120) [*]

#print axioms contract
```

Run it with a large stack and the cvc5 library (`.dylib` on macOS):

```
lake env lean --tstack=1000000 --plugin=.lake/packages/cvc5/.lake/build/lib/libcvc5_cvc5.so <file>.lean
```

A function counts as proved when Lean reports no error and `#print axioms` lists only `propext`,
`Classical.choice` and `Quot.sound`.
