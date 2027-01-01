/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.DDMTransform.Grammar -- shake: keep
import StrataDDM.Integration.Lean.HashCommands -- shake: keep
import StrataDDM.BuiltinDialects.Init

---------------------------------------------------------------------

public section
namespace Strata

---------------------------------------------------------------------
---------------------------------------------------------------------

/- DDM support for parsing and pretty-printing Boole -/
-- Extended version with support for:
-- ✓ Multiple invariants
-- ✓ For loops down to
-- Division operator `/`
-- ✓ Array assignment syntax
-- ✓ Quantifier syntax (forall, exists)
-- Simple procedure calls
-- Summation expressions
-- Structures and records (basic support)

#dialect
dialect Boole;

// ── Built-in binary nat/pos types ────────────────────────────────────────────
// Declared BEFORE `import Core;` so Core's `command_typedecl` rule is not yet
// in scope — avoiding the parser ambiguity between `Core.command_typedecl` and
// `StrataDDL.typeCommand` that both match `type nat;`.
// The binary nat encoding is automatically injected into the SMT query by
// `Strata.Boole.verify` when grammar-level nat is detected.
type nat;
type pair (a: Type, b : Type);
type option (T : Type);

import Core;

fn nat_toInt   (n : nat)         : int  => "nat_toInt"   "(" n ")";
fn nat_fromInt (x : int)         : nat  => "nat_fromInt" "(" x ")";
fn nat_add     (a : nat, b : nat): nat  => "nat_add"     "(" a ", " b ")";
fn nat_sub     (a : nat, b : nat): nat  => "nat_sub"     "(" a ", " b ")";
fn nat_mul     (a : nat, b : nat): nat  => "nat_mul"     "(" a ", " b ")";
fn nat_div     (a : nat, b : nat): nat  => "nat_div"     "(" a ", " b ")";
fn nat_mod     (a : nat, b : nat): nat  => "nat_mod"     "(" a ", " b ")";
fn nat_lt      (a : nat, b : nat): bool => "nat_lt"      "(" a ", " b ")";
fn nat_le      (a : nat, b : nat): bool => "nat_le"      "(" a ", " b ")";
fn nat_gt      (a : nat, b : nat): bool => "nat_gt"      "(" a ", " b ")";
fn nat_ge      (a : nat, b : nat): bool => "nat_ge"      "(" a ", " b ")";

// Boole's global variables declarations and modifies clauses are converted into
// inout parameters in Core.
@[scope(b)]
op command_var (b : Bind) : Command =>
  @[prec(10)] "var " b ";\n";

op modifies_spec (nms : CommaSepBy Ident) : SpecElt => "modifies " nms ";\n";

// Boole keeps the `returns` syntax for procedure declarations, while Core
// uses `out`/`inout` parameter modifiers.
op boole_procedure (name : Ident,
                    typeArgs : Option TypeArgs,
                    @[scope(typeArgs)] b : Bindings,
                    @[scope(b)] ret : Option MonoDeclList,
                    @[scope(ret)] decr : Option Measure,
                    @[scope(ret)] s: Option Spec,
                    @[scope(ret)] body : Option Block) :
  Command =>
  @[prec(10)] "procedure " name typeArgs b " returns " "(" ret ")\n"
              decr s body ";\n";

// ── DDM id.id parsing ambiguity ──────────────────────────────────────────────
// The DDM init dialect parses `id.id` as a `qualifiedIdentExplicit` before
// Expr-level trailing rules apply.  A bare dot therefore means "field access
// on the left-hand identifier", not "separator between two sub-expressions".
// Two recurring patterns work around this:
//   • Use `" :: "` as the separator in binders (choose, forall/exists).
//   • Quote the full qualified name as a single string token (Sequence.xxx,
//     datatype testers) so the DDM never sees a bare dot between identifiers.
// ─────────────────────────────────────────────────────────────────────────────

// choose assignment: `w := ε z : T . pred(z);`
// Lowers to: `assert ∃ z : T . pred(z); havoc w; assume pred[z/w];`
// The `. ` separator is normalized to `::` before parsing (see StrataDDM.Elab).
// Both forms are accepted; `::` still works as well.
op choose_assign (lhs : Ident, v : MonoBind, @[scope(v)] pred : bool) : Statement =>
  lhs " := ε " v " :: " pred ";";

// choose function declaration: `function f(params) : R := ε z . pred(z, params);`
// Lowers to: uninterpreted f + axiom ∀ params, (∃ z, pred(z, params)) →
// (∀ z, z = f(params) → pred(z, params)). Has an existence guard.
// `@[scope(b)] v` makes b's parameter names available in v's type and (via the scope chain
// @[scope(v)]) in pred, so pred can reference both z (bvar 0) and all params (bvars 1..n).
@[declareFn(name, b, r)]
op command_choosefndef (name : Ident,
                        typeArgs : Option TypeArgs,
                        @[scope(typeArgs)] b : Bindings,
                        @[scope(typeArgs)] r : Type,
                        @[scope(b)] v : MonoBind,
                        @[scope(v)] pred : bool) : Command =>
  "function " name typeArgs b " : " r " :=\n  ε " v " :: " pred ";\n";

// Boole keeps the `call lhs := f(args)` syntax for calls with outputs.
// Unit calls (no outputs) use Core's `call_statement` with `callArgExpr` args.
op boole_call_statement (vs : CommaSepBy Ident, f : Ident, expr : CommaSepBy Expr) : Statement =>
   "call " vs " := " f "(" expr ")" ";\n";

fn ext_equal (tp : Type, a : tp, b : tp) : bool => @[prec(15)] a " =~= " b;

// Polymorphic comparison operators — Core's grammar removed these in favour of
// typed variants (int.le, bv8.uLe, …), but Boole preserves the user-facing
// infix syntax and dispatches to the appropriate Core op in toCoreExpr.
fn le (ty : Type, a : ty, b : ty) : bool => @[prec(15)] a " <= " b;
fn lt (ty : Type, a : ty, b : ty) : bool => @[prec(15)] a " < "  b;
fn ge (ty : Type, a : ty, b : ty) : bool => @[prec(15)] a " >= " b;
fn gt (ty : Type, a : ty, b : ty) : bool => @[prec(15)] a " > "  b;

// Polymorphic arithmetic operators — likewise removed from Core in favour of
// type-specific named forms (int.add, bv8.add, …). Boole restores the infix
// surface syntax and lowers to the appropriate Core op in toCoreExpr.
fn neg_expr (tp : Type, a : tp) : tp => "-" a;
fn add_expr (tp : Type, a : tp, b : tp) : tp => @[prec(25), leftassoc] a " + " b;
fn sub_expr (tp : Type, a : tp, b : tp) : tp => @[prec(25), leftassoc] a " - " b;
fn mul_expr (tp : Type, a : tp, b : tp) : tp => @[prec(30), leftassoc] a " * " b;
fn div_expr (tp : Type, a : tp, b : tp) : tp => @[prec(30), leftassoc] a " div " b;
fn mod_expr (tp : Type, a : tp, b : tp) : tp => @[prec(30), leftassoc] a " mod " b;

// Bitvector bitwise and shift operators — same story.
fn bvnot  (tp : Type, a : tp) : tp => "~" a;
fn bvand  (tp : Type, a : tp, b : tp) : tp => @[prec(20), leftassoc] a " & "    b;
fn bvor   (tp : Type, a : tp, b : tp) : tp => @[prec(20), leftassoc] a " | "    b;
fn bvxor  (tp : Type, a : tp, b : tp) : tp => @[prec(20), leftassoc] a " ^ "    b;
fn bvshl  (tp : Type, a : tp, b : tp) : tp => @[prec(20), leftassoc] a " << "   b;
fn bvushr (tp : Type, a : tp, b : tp) : tp => @[prec(20), leftassoc] a " >> "   b;
fn bvsshr (tp : Type, a : tp, b : tp) : tp => @[prec(20), leftassoc] a " ashr " b;
fn bvsdiv (tp : Type, a : tp, b : tp) : tp => @[prec(20), leftassoc] a " sdiv " b;
fn bvsmod (tp : Type, a : tp, b : tp) : tp => @[prec(20), leftassoc] a " smod " b;

// Bitvector signed comparison operators.
fn bvslt (tp : Type, a : tp, b : tp) : bool => @[prec(15)] a " slt " b;
fn bvsle (tp : Type, a : tp, b : tp) : bool => @[prec(15)] a " sle " b;
fn bvsgt (tp : Type, a : tp, b : tp) : bool => @[prec(15)] a " sgt " b;
fn bvsge (tp : Type, a : tp, b : tp) : bool => @[prec(15)] a " sge " b;

// Bitvector-to-int cast operators — lower to Bv{n}.ToUInt / Bv{n}.ToInt.
fn as_uint (T : Type, e : T) : int => "as_uint" "(" e ")";
fn as_sint (T : Type, e : T) : int => "as_sint" "(" e ")";

// Unicode dotted quantifiers are normalized earlier in `Strata.DDM.Elab`.
// This keeps modern surface syntax such as `∀ x . P` working while the DDM
// grammar continues to elaborate through the legacy `::` separator.
fn forall_unicode (d : DeclList, @[scope(d)] b : bool) : bool =>
  "∀ " d " :: " b:3;
fn exists_unicode (d : DeclList, @[scope(d)] b : bool) : bool =>
  "∃ " d " :: " b:3;
fn forall_unicodeT (d : DeclList, @[scope(d)] triggers : Triggers, @[scope(d)] b : bool) : bool =>
  "∀ " d " :: " triggers indent(2, b:3);
fn exists_unicodeT (d : DeclList, @[scope(d)] triggers : Triggers, @[scope(d)] b : bool) : bool =>
  "∃ " d " :: " triggers indent(2, b:3);

// Let-expression in spec/ensures context: `let v := value in body`.
// Lowers by substituting the value for the bound variable in the body expression.
fn let_in_expr (v : MonoBind, value : Expr, @[scope(v)] body : bool) : bool =>
  @[prec(2)] "let " v " := " value " in " body:2;

// Sequence operations — Verus-style additions not present in Core Grammar.
//
// Core Grammar already provides (via "Sequence.xxx" qualified keywords):
//   Sequence.length(s), Sequence.select(s,i), Sequence.take(s,n),
//   Sequence.drop(s,n), Sequence.append(s1,s2), Sequence.build(s,v),
//   Sequence.update(s,i,v), Sequence.contains(s,v)
//
// The `"Sequence.xxx" "(" ... ")"` pattern is used deliberately: the full
// qualified name is a single string token, so the DDM never sees a bare dot
// between two identifiers.  This avoids the `qualifiedIdentExplicit` ambiguity
// that would break `s ".skip(" n ")"` method-call style (the DDM's init
// dialect parses `id.id` as a qualified ident before Expr-level trailing
// rules can apply).
//
// Typed empty-sequence constants. `Sequence.empty` is 0-ary polymorphic which
// the DDM parser cannot resolve without arguments, so each element type uses
// a distinct token `Sequence.empty_<type>`.
//
// To add a new element type: extend this list AND update the
// `.seq_empty_*` match in `Verify.lean`'s `toCoreExpr`.
// TODO: remove these in favour of a single `Sequence.empty : Sequence T`
// when DDM supports 0-ary polymorphic resolution (tracking: #1157).
fn seq_empty_bv8  () : Sequence (bv W8)  => "Sequence.empty_bv8";
fn seq_empty_bv16 () : Sequence (bv W16) => "Sequence.empty_bv16";
fn seq_empty_bv32 () : Sequence (bv W32) => "Sequence.empty_bv32";
fn seq_empty_bv64 () : Sequence (bv W64) => "Sequence.empty_bv64";
fn seq_empty_int  () : Sequence int  => "Sequence.empty_int";

// Sequence literals: Sequence.of_bv32[v0, v1, ..., vn]
// Lowers to a left-fold of seq_build over seq_empty.
fn seq_of_bv8  (vs : CommaSepBy Expr) : Sequence (bv W8)  => "Sequence.of_bv8["  vs "]";
fn seq_of_bv16 (vs : CommaSepBy Expr) : Sequence (bv W16) => "Sequence.of_bv16[" vs "]";
fn seq_of_bv32 (vs : CommaSepBy Expr) : Sequence (bv W32) => "Sequence.of_bv32[" vs "]";
fn seq_of_bv64 (vs : CommaSepBy Expr) : Sequence (bv W64) => "Sequence.of_bv64[" vs "]";
fn seq_of_int  (vs : CommaSepBy Expr) : Sequence int  => "Sequence.of_int["  vs "]";
fn seq_skip (A : Type, s : Sequence A, n : int) : Sequence A =>
  "Sequence.skip" "(" s ", " n ")";
fn seq_drop_first (A : Type, s : Sequence A) : Sequence A =>
  "Sequence.dropFirst" "(" s ")";
fn seq_subrange (A : Type, s : Sequence A, lo : int, hi : int) : Sequence A =>
  "Sequence.subrange" "(" s ", " lo ", " hi ")";


category LiteralListRest;
op lit_rest(@[nonempty] rest : CommaSepBy Expr) : LiteralListRest => ", " rest:0;
fn seq_lit (T : Type, expr : T, rest : Option LiteralListRest) : Sequence T => "[" expr:0 rest "]";
fn array_lit (T : Type, expr : T, rest : Option LiteralListRest) : Map int T => "#[" expr:0 rest "]";

// -- Option
fn option_some   (T: Type, elem: T)   : option T => "some(" elem ")";
fn option_none   (T: Type)            : option T => "none<" T ">";
fn option_isSome (T: Type, o : option T) : bool  => "isSome(" o ")";
fn option_isNone (T: Type, o : option T) : bool  => "isNone(" o")";
fn option_get    (T: Type, o : option T) : T     => "get(" o ")";
fn option_getOrElse (T: Type, o : option T, d : T) : T => "getOrElse(" o ", " d ")";

// -- Pair
fn pair_mk  (A: Type, B: Type, a: A, b: B)   : pair A B => "(" a ", " b ")";
fn pair_isPair (A: Type, B : Type, p : pair A B ) : bool => "isPair(" p ")";
fn pair_fst (A: Type, B: Type, p: pair A B ) : A => "fst(" p ")";
fn pair_snd (A: Type, B: Type, p: pair A B ) : B => "snd(" p ")";

// -- Struct
// -- Lowers a struct `Name` to a datatype with one generated constructor `MkName`
category StructField;
@[declare(name, ty)]
op struct_field (name : Ident, ty : Type) : StructField => name ": " ty;

category StructFields;
@[scope(fields)]
op struct_fields (fields : CommaSepBy StructField) : StructFields => fields;

@[declareType(name, some typeParams)]
op command_struct (name : Ident, typeParams : Option Bindings, @[scopeTVar(typeParams)] fields : StructFields) : Command =>
  "struct " name typeParams " { " fields " }" ";";

// -- Struct literals
// -- Lowers to constructor of T: `MkT(name : e, ...)' - requires that T has exactly one constructor
category FieldInit;
op field_init (name : Ident, e : Expr) : FieldInit => name " := " e:0;
op field_init_list (name : Ident, e : Expr, rest : FieldInit) : FieldInit => name " := " e:0 ", " rest:0;
fn struct_literal (T: Type, fields : FieldInit) : T => "new " T "{" fields "}";
// -- Lowers to constructor of T by instantiating assigning the expressions to the fields in order
fn struct_literal_pos (T: Type, exprs : CommaSepBy Expr) : T => "new " T "{" exprs "}";

// -- Struct field accessors
// -- can be used on any single-constructor datatype
fn field_update (S : Type, s : S, T : Type, e : T, f : Ident) : S => s "->(" f " := " e ")";
fn field_selector (R : Type, S : Type, s : S, f : Ident) : R => s "->" f " : " R;


category Pattern;
op pattern_wild : Pattern => "_";
op pattern_none : Pattern => "none";
@[declare(x, tp)]
op pattern_var(x : Ident, tp: Type) : Pattern => x ":" tp;
@[scope(b)]
op pattern_pair(a : Pattern, @[scope(a)] b : Pattern) : Pattern => "(" a ", " b ")";
@[scope(val)]
op pattern_some(val : Pattern) : Pattern => "some(" val ")";
@[scope(args)]
op pattern_ctor(name: Ident, args: CommaSepBy Pattern) : Pattern => name "(" args ")";

fn matches_expr_and(T: Type, expr: T, pattern : Pattern, @[scope(pattern)] cond : bool) : bool =>
  @[prec(15)] expr:15 " matches " pattern " && " cond:9;
fn matches_expr_impl(T: Type, expr: T, pattern : Pattern, @[scope(pattern)] cond : bool) : bool =>
  @[prec(15)] expr:15 " matches " pattern " ==> " cond:4;
fn matches_expr(T: Type, expr: T, pattern : Pattern) : bool =>
  @[prec(15)] expr " matches " pattern;

category MatchRest;
op match_tail_arm (pat: Pattern, @[scope(pat)] body : Expr) : MatchRest => ", " pat " => " body:0;

fn match_expr (R: Type, T: Type, expr: T, pat : Pattern, @[scope(pat)] body : R, rest : Seq MatchRest) : R =>
  @[prec(3)] "match " expr:15 " { " pat " => " body:0 rest " }";


category Step;
op step(e: Expr) : Step =>
  " by " e;

op for_statement (v : MonoBind, init : Expr,
  @[scope(v)] guard : bool, @[scope(v)] step : Expr,
  @[scope(v)] invs : Invariants, @[scope(v)] body : Block) : Statement =>
  "for " "(" v " := " init "; " guard "; " step ")" invs body:0;

op for_to_by_statement (v : MonoBind, init : Expr, limit : Expr,
  @[scope(v)] step : Option Step, @[scope(v)] decr : Option Measure,
  @[scope(v)] invs : Invariants, @[scope(v)] body : Block) : Statement =>
  "for " v " := " init " to " limit step decr invs body:0;

op for_down_to_by_statement (v : MonoBind, init : Expr, limit : Expr,
  @[scope(v)] step : Option Step, @[scope(v)] decr : Option Measure,
  @[scope(v)] invs : Invariants, @[scope(v)] body : Block) : Statement =>
  "for " v " := " init " downto " limit step decr invs body:0;

category Program;
op prog (commands : SpacePrefixSepBy Command) : Program =>
  commands;

#end

---------------------------------------------------------------------

end Strata
end
