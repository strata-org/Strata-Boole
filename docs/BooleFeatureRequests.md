# Boole Feature Request Inventory

This document tracks the selected Boole feature-request seeds. Most seeds live in
[`StrataBooleTest/FeatureRequests/`](../StrataBooleTest/FeatureRequests), including
several that are now fully implemented; a few have moved to
[`StrataBooleTest/`](../StrataBooleTest/).

## Implemented feature requests

- **Extensional equality** (#684)
  - `a =~= b` lowers to `∀ i : k . a[i] == b[i]`.
  - Remaining gaps: named map synonyms, sequences (strata-org/Strata-Boole#18),
    higher-order extensionality.
- **Array axiomatization as standalone SMT-IR pass** (#795)
  - Post-encoding pass rewrites Array-theory SMT-IR to `Map` sorts with read-over-write axioms (generated only for type pairs used); fixes type-mismatch bug for datatypes with `Map` fields.
- **Nested `for`-loop lowering** (range-style: `for i in 0..N`)
  - Fresh Core block labels prevent inner loops from shadowing the enclosing `"for"` label; loop elimination havocs only loop-carried variables.
  - Benchmark: [`square_matrix_multiply.lean`](../StrataBooleTest/square_matrix_multiply.lean).
  - Note: covers `for i in 0..N` range loops only. Iterator-based `for x in iter.iter()` is a separate gap (#23).
- **Bitvector loop variables** (`for i : bvN := init to limit`)
  - `for_to_by` and `for_downto_by` dispatch guard/step/increment to `Bv{N}.ULe/Add/Sub` when the loop variable is a bitvector type instead of `int`.
  - Benchmark: [`sha256_compact_indexed.lean`](../StrataBooleTest/FeatureRequests/sha256_compact_indexed.lean).
- **Early return** (#871)
  - `exit functionName;` exits the labeled Core block wrapping the procedure body, acting as an early return.
  - Benchmark: [`early_return.lean`](../StrataBooleTest/FeatureRequests/early_return.lean).
- **Bitwise operators on `bvN` types** (#970)
  - `&`, `|`, `^`, `>>` (UShr), `>>s` (SShr), `<<`, `~` lower to `Bv{N}.And/Or/Xor/UShr/SShr/Shl/Not` Core ops.
  - `bvWidth` helper extracts the bit-width from the Boole type and dispatches to the right-sized op.
  - Benchmark: [`bitvector_ops.lean`](../StrataBooleTest/FeatureRequests/bitvector_ops.lean) (X25519 scalar clamping with `bv8` `&` and `|`).
- **Bitvector comparisons** (#1075)
  - Unsigned (`<`, `<=`, `>`, `>=`) lower to `Bv{N}.ULt/ULe/UGt/UGe` via `toBvCmpOp` (plain comparisons on bitvector operands default to unsigned).
  - Signed (`<s`, `<=s`, `>s`, `>=s`) lower to `Bv{N}.SLt/SLe/SGt/SGe`.
  - Benchmark: [`bitvector_ops.lean`](../StrataBooleTest/FeatureRequests/bitvector_ops.lean).
- **Mutual recursion** (#599, #1167)
  - `rec function ... ;` blocks work for structural recursion over datatypes and for `int`-typed functions with `decreases`.
  - Remaining gap: int-recursive functions are opaque UFs — functional properties (e.g. `even(1) == false`) cannot be proved without unfolding axioms. Blocked by Gap #1 (`opaque`/`reveal`).
  - Benchmark: [`mutual_recursion.lean`](../StrataBooleTest/FeatureRequests/mutual_recursion.lean).
- **`choose` (Hilbert ε)**
  - Statement form: `w := ε z : T . pred(z)` desugars to `assert ∃ z : T . pred(z); havoc w; assume pred[z/w]`.
  - The existence assertion guards soundness: without it, an unsatisfiable `pred` silently becomes `assume false`, making every downstream obligation a false positive.
  - Function form (Strata-Boole #4): `function f(params) : R := ε z . pred(z, params)` declares a total uninterpreted `f` with the guarded axiom `∀ params, (∃ z, pred(z, params)) → (∀ z, z = f(params) → pred(z, params))`.
  - Function choice follows Verus semantics: establish existence to obtain the predicate guarantee, e.g. with `requires ∃ z . pred(z, params)`. If no witness exists, the result is arbitrary and imposes no predicate guarantee.
  - Benchmark: [`choose_operator.lean`](../StrataBooleTest/FeatureRequests/choose_operator.lean).
- **`decreases` annotation on functions, procedures, and `for` loops**
  - Parsing/forwarding implemented (#1075): accepted in function preconds, `spec {}` blocks, procedure headers, and `for v := init to/downto limit` loops; the `for`-loop measure is forwarded to the Core while-loop measure field and actively verified.
  - `decreases` on functions (structural): termination verification implemented (#1092).
  - `decreases <int expr>` on `rec function`: implemented (#1167). Non-negativity and strict-decrease obligations generated at each call site. Int-recursive functions are pure UFs in SMT — functional properties (e.g. `even(1) == false`) cannot be proved without unfolding axioms; blocked by Gap #1.
  - `decreases` on procedures: `decr : Option Measure` parameter on `boole_procedure`, reusing Core's existing `Measure` category; currently parsed and silently dropped.
  - Benchmark: [`decreases_metadata.lean`](../StrataBooleTest/FeatureRequests/decreases_metadata.lean).
- **`Sequence T` type and slicing ops**
  - All 8 Core inherited ops wired up; wrappers added for `Sequence.skip`, `Sequence.dropFirst`, `Sequence.subrange`.
  - Typed empty-sequence constants: `Sequence.empty_bv8/bv16/bv32/bv64/int`. Each needs a distinct token — 0-ary polymorphic `Sequence.empty` has no arguments to infer the type from.
  - Recursive spec functions over sequences: `decreases Sequence.length(s)` supported (#1167); `reconstruct` seed now active.
  - Sequence literals: `Sequence.of_bv8/bv16/bv32/bv64/int[v0, …, vn]` lower to a left fold of `Sequence.build` over the typed empty constant. The empty literal `Sequence.of_<ty>[]` keeps its element type (#1214).
  - Benchmarks: [`seq_slicing.lean`](../StrataBooleTest/FeatureRequests/seq_slicing.lean), [`seq_empty_literal.lean`](../StrataBooleTest/FeatureRequests/seq_empty_literal.lean).
- **Sequence literals `[e0, e1, ..., en]`**
  - `[e0, ..., en]` lowers to a left fold of `Sequence.build` over `Sequence.empty<T>`. The element type is taken from the first element (`T` in `seq_lit`), so polymorphic literals such as `[x, y]` with `x : T` work.
  - Remaining gaps: 
    - Empty literal `[]` not possible, as type cannot be inferred.
    - A literal cannot start a statement that accepts an optional label. (`assert [x] == [x]`, `requires`, `ensures`), because `[` is parsed as the beginning of a label. workarounds: parenthesized literal `assert ([x] == [x])` or supplying the label `assert [lbl]: [x] == [x];`
  - Tests: [`sequence_literals.lean`](../StrataBooleTest/sequence_literals.lean).
- **Inline `let`-block postconditions**
  - `ensures ({ let x = e; ... })` now lowers correctly; enables dalek-lite's `mul_clamped` postcondition style.
  - Benchmark: [`embedded_postcondition.lean`](../StrataBooleTest/embedded_postcondition.lean).
- **Lambda abstraction and application**
  - `fun x : T => body` lowers to nested Core `.abs` nodes; `(f)(x)` lowers to `.app () f x`.
  - Remaining gap: first-class function values as procedure parameters / local variables still need abstract-type encoding for the SMT path.
  - Benchmark: [`lambda_closure.lean`](../StrataBooleTest/FeatureRequests/lambda_closure.lean).
- **Local `function` declarations inside procedures**
  - A local function is a local variable bound to a lambda, as in Core; it can capture variables in scope. Type parameters and preconditions on local functions are rejected, and `inline` on them is ignored.
  - Benchmark: [`local_functions.lean`](../StrataBooleTest/local_functions.lean).
- **SMT-LIB 2.7 cast operators** (`e as_int`, `e as_sint`, `e as_bv{n}`) (Gap #6)
  - `e as_int` → `Bv{n}.ToUInt` → SMT-LIB 2.7 `ubv_to_int` (unsigned); widths 1/8/16/32/64/128.
  - `e as_sint` → `Bv{n}.ToInt` → SMT-LIB 2.7 `sbv_to_int` (signed); widths 1/8/16/32/64/128.
  - `e as_bv{n}` → `Int.ToBv{n}` → SMT-LIB 2.7 `(_ int_to_bv n)` (truncating mod 2^n); widths 1/8/16/32/64/128.
  - Benchmarks: [`cast_expr.lean`](../StrataBooleTest/cast_expr.lean), [`widening_casts.lean`](../StrataBooleTest/widening_casts.lean), [`cast_all_directions.lean`](../StrataBooleTest/cast_all_directions.lean), [`cast_nested.lean`](../StrataBooleTest/cast_nested.lean).
- **Native `nat`** (Gap #8; Strata-Boole #10, #14; Strata #1439)
  - `nat` and `pos` are grammar-level types; `nat_toInt`, `nat_fromInt`, `nat_add/sub/mul/div/mod`, `nat_lt/le/gt/ge` are in scope in every Boole program.
  - Encoding: binary datatypes `pos` (`xH`, `xO`, `xI`) and `nat` (`N0`, `Npos`), built programmatically (`natCorePreamble`, `Verify.lean`) and injected only when a program uses `nat`/`pos`. `StrataBoole/Nat.lean` is the readable spec, not used by the implementation.
  - `nat.toInt`, `nat.fromInt` and the operators have no bodies and are defined by axioms. Bodies were inlined as SMT macros, which forced a case split at every `nat.toInt` use and a `fromInt(toInt …)` round trip at every `+`; on dalek `sum_of_slice` 3 obligations timed out. With axioms it verifies 43/43.
  - Counterexamples: `natCandidatePhase` validates cvc5's candidate model and promotes it to `❌ fail`.
  - Gap: `pos.toInt`/`pos.fromInt` are UF + axioms, not `define-fun-rec`, so cvc5 cannot evaluate them during model search and some false obligations return `❓ unknown` (sound, no model). `nat_counterexample.lean` Test 2. Fix, both parts needed: the encoder's `define-fun-rec` opt-in (Strata #1478) and a re-query of the unknown obligation without axioms that uses it (Strata-Boole follow-up).
  - Benchmarks: [`nat_native.lean`](../StrataBooleTest/nat_native.lean), [`nat_detection.lean`](../StrataBooleTest/nat_detection.lean), [`nat_counterexample.lean`](../StrataBooleTest/nat_counterexample.lean), [`nat_counterexample_extended.lean`](../StrataBooleTest/nat_counterexample_extended.lean).
- **`option`, `pair` and `matches` in spec expressions** (Gap #14)
  - Grammar-level types `option T`, with `some(e)`, `none<T>`, `isSome`, `isNone`, `get`, `getOrElse`,
    and `pair A B` with `(a, b)`, `fst`, `snd`, `isPair`. As for `nat`, the datatypes are injected only when they are used.
  - Pattern matching conditions `e matches P`, `e matches P && body` and `e matches P ==> body`, with patterns `_`, `none`, `x : T`, `some(p)`, `(p, q)` and `C(p, ...)` for user datatypes. Patterns can be nested.
    - Lowering to testers on selector paths and pattern variables are substituted by their selector paths in the body:
    - `e matches P(x)` → `isP(e)`
    - `e matches P(x) && body` → `isP(e) ∧ body[x := sel_P(e)]`
    - `e matches P(x) ==> body` → `isP(e) ==> body[x := sel_P(e)]`
  - Pattern matching expression lowering to nested if then else expressions, with testers as conditions and pattern variables substituted in expression through selector paths.
    - `match e { P(x) => expr, pat2 => expr2, _ => def_expr}` → `if (isP(e)) then expr[x := sel_P(e)] else (if (isP2(e)) then expr2[x := sel_P(e)] else def_expr)`
  - Pattern variables must carry a type annotation, which is checked against the field type.
  - Top level constructor patterns are checked for exhaustiveness. Incomplete patterns throw an error and require a wildcard pattern with a default expression.
  - Gaps:
    - VC generation for the Lean verification path with `gen_smt_vcs_boole` when parameterized datatypes `option T` or `pair A B` are used.
    - exhaustiveness checking for nested constructor patterns
  - Tests:
    - [`pair_native.lean`](../StrataBooleTest/pair_native.lean): native pair construction and operations.
    - [`option_native.lean`](../StrataBooleTest/option_native.lean): constructors, testers, getters, and invalid `get`.
    - [`option_pair_detection.lean`](../StrataBooleTest/option_pair_detection.lean): on-demand option/pair datatype injection across expression positions.
    - [`matches_expr.lean`](../StrataBooleTest/matches_expr.lean): positive, negative, nested, quantified, and precedence cases.
    - [`match_expr.lean`](../StrataBooleTest/match_expr.lean): match-expression lowering and top-level exhaustiveness behavior.
    - [`option_matches.lean`](../StrataBooleTest/FeatureRequests/option_matches.lean): end-to-end option/pair spec example.
  - Benchmarks: [`option_matches.lean`](../StrataBooleTest/FeatureRequests/option_matches.lean), [`option_native.lean`](../StrataBooleTest/option_native.lean), [`pair_native.lean`](../StrataBooleTest/pair_native.lean), [`matches_expr.lean`](../StrataBooleTest/matches_expr.lean)
- **Struct/record types with named field access** (Gap #13)
  - struct declaration syntax `struct T {f1 : ty1, f2 : ty2, ...}`
    lowered to `datatype T {MkT(f1 : ty1, f2 : ty2, ...)}` and registered as an opaque type. Accessor functions `T..fn(s)` and tester function `T..isMkT(s)` created during lowering, but not visible to the elaborator. Parametrized structs possible using `struct S (T : Type) {f1 : T, ...}`.
  - struct literals can be created using `new T {f1 := expr1, f2 := expr2, ...}`, by assigning expressions to concrete field names or using the order of expressions with `new T {expr1, expr2, ...}`. Empty literals also possible using `new T {}`
    literals are lowered to `MkT(expr1, expr2, ...)`
  - struct field access with `struct->field:type`. Syntax using `struct.field` still open, requires Strata-DDM resolution of `id.id` and metadata for struct registration during elaboration. Lowered to `T..<field>(expr)`
  - struct field update with `struct->(f1 := e)` returns a struct (of type T) with the specified field set to `expr` and every other field assigned old values of struct
    `MkT(f1 := e, T..f2(struct), ...)`
  - literals, field access and field updates can also be applied to single constructor datatypes 
  - type aliases (`type S := Struct`) for structs are not supported 
  - Tests: 
    - [`struct_declaration`](../StrataBooleTest/struct_declaration.lean) 
    - [`struct_field_access`](../StrataBooleTest/FeatureRequests/struct_field_access.lean)
- **Constant map / array `mapConst<K>(v)` and array literal `#[e0, e1, ..., en]` syntax** (Gap #15):
  - **Constant / repeat initializer `mapConst<K>(v)`**:
    - Uses Core's `mapConst<K>(v)` directly, lowers to `Map K T` (`Map.Const v`), `T` is inferred from `v` 
  - **Array literal `#[x, y, z, ...]`**: 
    - Non-empty literal lowering to an uninterpreted base map updated at indices `0..n-1` (`Map.put`)
    - Base map `$__array_base : Map int T` is injected in the preamble when an array literal is used  
    - Out-of-bounds indices are provably equal across literals (`a[i] == b[i]`), concrete values outside `0..n-1` are unspecified.
  - **Mutable write-back `arr[i] := v`**: Already supported via `Map.put`
  - Test: [`array_literals`](../StrataBooleTest/array_literals.lean)

## Semantic preservation requests

1. **Generic `opaque` / `reveal`**: Lower priority. Preserve reveals for generic spec functions instead of dropping them. Also blocks functional reasoning about int-recursive functions: without unfolding axioms, `even` and `odd` are opaque UFs and concrete values like `even(1) == false` cannot be proved. The fix is to auto-emit defining equations as SMT assertions (bounded by a trigger) when `decreases` is present — the same mechanism as Dafny's `reveal` and Verus's `reveal_with_fuel`. See [`mutual_recursion.lean`](../StrataBooleTest/FeatureRequests/mutual_recursion.lean) for a concrete example.
2. **`hide`**: Lower priority. Emit a real hiding boundary so a revealed body does not stay globally visible.
3. **`reveal_with_fuel`**: Lower priority. Preserve the requested fuel amount instead of lowering it to an unrestricted reveal.
4. **`closed` visibility**: Lower priority. Keep closed spec-function bodies hidden across module boundaries.
5. **Overflow guards**: Lower priority. Preserve `HasType`-style arithmetic overflow checks if Verus-specific guards are worth modeling directly.
6. **SMT-LIB 2.7 cast operators** (`as_int`, `as_sint`, `as_bv{n}`): Implemented.
7. **`decreases` metadata**: Implemented.

## Type/model requests

8. **Native `nat` support**: Implemented (#10, #14). Remaining: some false obligations return `❓ unknown` instead of a counterexample (see the entry above).
9. **Missing model types**: Add or standardize support for model types such as `Cell`, `Atomic`, `Thread`, `Rwlock`, `Unit`, and `Arithmetic_overflow`.
10. **On-demand stdlib/pervasive stubs**: Some pervasive stubs may be droppable after pruning translation output.
11. **Sequence slicing**: Implemented. Int-based termination for recursive seq functions: implemented (#1167).
12. **Generic/category typing cleanup**: Reduce `nat`/`int`/bitvector width mismatches and generic type-shape mismatches in the type-checker.
13. **Struct/record types with named field access**: Boole struct declarations, named/positional struct literals, typed field selectors (`s->field:T`), field updates, and nested field access are implemented. Remaining: direct Rust-style `.field` syntax.
14. **`Option<T>` in spec functions**: Implemented. Remaining: Lean VC generation in Core for parameterized datatypes and nested constructor pattern exhaustiveness.
15. **Fixed-size array `[T; N]` syntax / array literal `#[...]`** (#795): SMT backend resolved by PR #795., array literal (`#[...]`) and constant map (`mapConst<K>(v)`) implemented, mutable write back `arr[i] := v` was already supported:
    - **Remaining**: Optional fixed-length type alias sugar `[T; N]` (currently modeled as unbounded `Map int T`).
    - Confirmed in sha256: `[u32; 64]`, `[u32; 16]`, `[u8; 64]`, `[0u32; 16]`, `K32: [u32; 64] = [...]`.
    - Note: `FieldElement51.limbs: [u64; 5]` handled by Gap #13, not this gap.
16. **Slice types and slice indexing**: `&[T]` and `&[T; N]` — length, indexing, sub-slicing. Distinct from sequence slicing (#11): slices are runtime-sized Rust borrows. Confirmed in sha256: `blocks: &[[u8; 64]]`, `blocks[k]`, `to_u32s(&blocks[k])`.
29. **`Set T` is reserved but unusable**: `Set` is one of Strata's known type names, so a Boole program cannot declare a `Set` of its own (`type Set (T : Type);` is rejected as reserved), and `Grammar.lean` provides no `Set` type former to use instead. A program needing sets must declare an abstract type under a different name; [`sha256_compact_indexed.lean`](../StrataBooleTest/FeatureRequests/sha256_compact_indexed.lean) uses `AbstractSet` for this reason. Either expose `Set` in the grammar, or stop reserving the name.

## Expressiveness requests

17. **Higher-order / lambda / closure support**: Implemented. Remaining gap: first-class function values as procedure parameters or local variables.
18. **`choose`**: Implemented, as a statement with an existence obligation and as a total function declaration with an existence-guarded axiom.
19. **Mutual recursion / forward references**: Implemented for datatypes (#599) and `int` (#1167). Remaining gap: functional reasoning about int-recursive functions blocked by Gap #1 (unfolding axioms).
20. **Trait-spec symbol resolution**: Preserve trait-spec symbols across module boundaries.
21. **Trait / interface with spec and proof methods**: `interface` declarations bundling `spec function` and `lemma` members, with `matches` pattern syntax in `ensures` and `external_body`-style trusted bodies. Confirmed as the backbone of Vest combinators.
22. **Reusable math spec support**: `pow2`, summation, and modular arithmetic helpers for functional specs; avoids re-axiomatising arithmetic in each seed.
23. **Rust iterator protocol lowering** (`for x in iter.iter()`): Leaves symbols undefined — `Iter_Traits_Iterator_Iterator_next`, `Pervasive_ghost_decrease/invariant`, `Std_specs_Slice_spec_slice_iter`, `Option_option..isOption_option_Some`; loop locals `VERUS_iter/exec_iter/ghost_iter`. Distinct from `for i in 0..N` (implemented). Confirmed in sha256: `for block in blocks.iter()`.

## Robustness requests

24. **Datatype constructor/selector verification robustness**: Improve solver/type-checker handling for richer datatype VCs that are already emitted faithfully. The small selector/constructor seed passes; the remaining issue is larger datatype examples whose generated VCs still fail.
25. **Complex recursive type shapes**: Support more nested recursive datatype shapes during type-checking.
26. **Non-Boole SST artifacts**: Decide whether `RevealString` / `Air`-style statements need first-class treatment or an explicit erase/lower policy.

## Bitvector requests

27. **`by (bit_vector)` proof mode**: Route pure bitvector sub-goals to a bitvector decision procedure automatically. Confirmed in Vest LEB128 (`assert(...) by (bit_vector)`).
28. **`bv` rotate_left / rotate_right as primitives**: Currently emitted as `(x >> n) | (x << (w - n))` with `requires 1 <= n < w`; SMT-LIB 2 has native ops. Confirmed in sha256: `rotate_right` with n ∈ {2, 6, 7, 11, 13, 17, 18, 19, 22, 25}.

## Boole seed examples

The table below tracks all seeds regardless of location.

| Definition | Primary request(s) | Source | Current status |
| --- | --- | --- | --- |
| [`datatypes_and_selectors.lean`](../StrataBooleTest/FeatureRequests/datatypes_and_selectors.lean) | Datatype constructor/selector robustness (#24) | Verus `guide/datatypes`, `adts`; VLIR `rec_adt_structural` | Basic seed passes; richer cases still active |
| [`abstract_types_and_stubs.lean`](../StrataBooleTest/FeatureRequests/abstract_types_and_stubs.lean) | Missing model types (#9), stdlib/pervasive stubs (#10) | Verus `guide/quants`, `broadcast_proof`, `guide/higher_order_fns` | Active; `Sequence` lowering now implemented; primary gaps: Thread, Cell, Rwlock model types and pervasive stubs |
| [`nat_int_boundary.lean`](../StrataBooleTest/FeatureRequests/nat_int_boundary.lean) | Native `nat` (#8), widening coercions (#6) | Verus `quantifiers`, `guide/integers`, `power_of_2`; VLIR `rec_adt_structural` | Implemented; seed still uses an abstract `nat` with explicit coercions — port to native `nat` open |
| [`nat_native.lean`](../StrataBooleTest/nat_native.lean) | Native `nat` (#8) | Grammar-level `nat`/`pos` operator surface; counterexample battery in `nat_counterexample*.lean` | Implemented; counterexample gap as above |
| [`map_extensionality.lean`](../StrataBooleTest/FeatureRequests/map_extensionality.lean) | Extensional equality | Verus `guide/ext_equal` | Implemented (#684, #795); named synonyms and non-map types still open |
| [`overflow_guard.lean`](../StrataBooleTest/FeatureRequests/overflow_guard.lean) | Overflow guards (#5) | Verus `guide/overflow`, `overflow` | Lower priority |
| [`opaque_reveal_hide.lean`](../StrataBooleTest/FeatureRequests/opaque_reveal_hide.lean) | `opaque`/`reveal` (#1), `hide` (#2), `closed` (#4) | Verus `generics`, `test_expand_errors`, `debug_expand`, `modules` | Lower priority |
| [`reveal_with_fuel.lean`](../StrataBooleTest/FeatureRequests/reveal_with_fuel.lean) | `reveal_with_fuel` (#3) | Verus `test_expand_errors`, `recursion` | Lower priority |
| [`early_return.lean`](../StrataBooleTest/FeatureRequests/early_return.lean) | Early return | Verus SST `return` translation gap from `differential_status.md` | Implemented (#871) |
| [`widening_casts.lean`](../StrataBooleTest/widening_casts.lean) | SMT-LIB 2.7 cast operators (#6) | Verus `guide/integers`, `quantifiers`, `statements` | Implemented |
| [`cast_expr.lean`](../StrataBooleTest/cast_expr.lean) | SMT-LIB 2.7 cast operators (#6) | dalek-lite `scalar.rs` B2/B5 | Implemented |
| [`cast_all_directions.lean`](../StrataBooleTest/cast_all_directions.lean) | SMT-LIB 2.7 cast operators (#6) | All three cast directions | Implemented |
| [`cast_nested.lean`](../StrataBooleTest/cast_nested.lean) | SMT-LIB 2.7 cast operators (#6), `decreases` preservation (#7) | dalek-lite `bytes_seq_as_nat` / `seq_as_nat_52` (B2) | Implemented |
| [`choose_operator.lean`](../StrataBooleTest/FeatureRequests/choose_operator.lean) | `choose` (#18) | Verus `trigger_loops` (`choose_example`, `quantifier_example`) | Implemented (#1075; function form: Strata-Boole #4); existence guard implemented; guarded-law and countermodel specifications pass |
| [`higher_order_encoding.lean`](../StrataBooleTest/FeatureRequests/higher_order_encoding.lean) | Higher-order values (#17) | Verus `fun_ext`, `trait_for_fn` | Active |
| [`lambda_closure.lean`](../StrataBooleTest/FeatureRequests/lambda_closure.lean) | Lambda / closure (#17) | Local reduced Rust/Verus-style lambda example | Implemented (#1075); remaining gap: first-class function values as procedure parameters/variables |
| [`mutual_recursion.lean`](../StrataBooleTest/FeatureRequests/mutual_recursion.lean) | Mutual recursion (#19) | Verus `guide/recursion`; VLIR `mutual_recursion`, `recursion` | Implemented for datatypes (#599) and `int` (#1167); functional reasoning blocked by Gap #1 (unfolding axioms) |
| [`decreases_metadata.lean`](../StrataBooleTest/FeatureRequests/decreases_metadata.lean) | `decreases` preservation (#7) | Verus `proposal-rw2022`, `rw2022_script`, `recursion`; VLIR `LoopSimpleWithSpec` | Implemented (#1092, #1167); procedure `decreases` parsed, silently dropped |
| [`horner_poly_eval.lean`](../StrataBooleTest/FeatureRequests/horner_poly_eval.lean) | Reusable math spec (#22) | CLRS Horner’s rule, Exercise 2.3 | Type-checks; full math spec still open |
| [`embedded_postcondition.lean`](../StrataBooleTest/embedded_postcondition.lean) | Inline `let`-binding blocks in `ensures` clauses | dalek-lite `montgomery.rs` `mul_clamped`, `mul_bits_be` | Implemented (#1075) |
| [`montgomery_loop_invariant.lean`](../StrataBooleTest/FeatureRequests/montgomery_loop_invariant.lean) | Relational loop invariants over two co-evolving variables | dalek-lite `montgomery.rs` `mul_bits_be` (Montgomery ladder) | Linear arithmetic case: implemented (#1075); elliptic curve case: open — requires group-law axioms (Costello-Smith 2017, eq. 4); whether cvc5 closes the invariant with those axioms is untested |
| [`bitvector_ops.lean`](../StrataBooleTest/FeatureRequests/bitvector_ops.lean) | Bitwise operators on `bvN` types | dalek-lite `scalar_specs.rs` | Implemented (#970) |
| [`bitvector_proof_mode.lean`](../StrataBooleTest/FeatureRequests/bitvector_proof_mode.lean) | `by (bit_vector)` proof mode (#27) | VeruSAGE-Bench Vest `leb128` | Active |
| [`seq_slicing.lean`](../StrataBooleTest/FeatureRequests/seq_slicing.lean) | Sequence slicing (#11) | dalek-lite `scalar_specs.rs`, `core_specs.rs`; Vest `leb128`, `repetition` | Implemented (#1075, #1167) |
| [`seq_empty_literal.lean`](../StrataBooleTest/FeatureRequests/seq_empty_literal.lean) | Sequence literals (#11): typed empty literal | Regression for `Sequence.of_<ty>[]` losing its element type | Implemented (#1214) |
| [`scalar_reduce.lean`](../StrataBooleTest/FeatureRequests/scalar_reduce.lean) | `reduce()` spec axiom for B2 (`Scalar::from_bytes_mod_order_wide`) | dalek-lite `scalar.rs` | Implemented (#1075) |
| [`struct_field_access.lean`](../StrataBooleTest/FeatureRequests/struct_field_access.lean) | Structs and Rust-style field access (#13) | dalek-lite `field_specs.rs`, `edwards_specs.rs` | Struct operations implemented; `.field` syntax still active |
| [`trait_spec_methods.lean`](../StrataBooleTest/FeatureRequests/trait_spec_methods.lean) | Trait / interface with spec methods (#21) | VeruSAGE-Bench Vest `SecureSpecCombinator` | Active |
| [`option_matches.lean`](../StrataBooleTest/FeatureRequests/option_matches.lean) | `Option<T>` in spec functions (#14) | VeruSAGE-Bench Vest `SecureSpecCombinator`, `leb128` | Implemented: Boole `option`, `pair`, and `matches` lowering to testers and selectors. Lean proof-mode VC coverage and nested exhaustiveness TODO |
| [`sha256_compact_indexed.lean`](../StrataBooleTest/FeatureRequests/sha256_compact_indexed.lean) | Iterator protocol lowering (#23), array syntax (#15), slice types (#16), `bv` rotate primitives (#28) | RustCrypto SHA-256 compact port (indexed `Sequence` encoding) | Active — all 17 VCs pass (#1075); open gaps: iterator protocol (#23), slice types (#16) |
| [`hoare_route_gaps.lean`](../StrataBooleTest/FeatureRequests/hoare_route_gaps.lean) | Gaps of the Hoare route: call of a procedure with a type parameter, `bool`-valued conditional, `Sequence.select` on a field of a parametric datatype, a function given as an argument, a bit-vector variable in a program without a function | dalek-lite, run of the Hoare route over its executable functions | Active (strata-org/Strata-DDM#16, ufmg-smite/lean-smt#291) |
