/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
public import StrataBoole.HoareLogic.Hoare.Lift.Eval
public import Strata.DL.Lambda.Denote.LExprDenoteSubst
public import Strata.Languages.Core.FactoryOpsEvalProps.SeqEvalProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.LExprWF
import Strata.DL.Lambda.LExprWFProps

/-! # Denoting Core conditions under binders

A condition with a quantifier cannot be read by the evaluation lemmas of `Eval.lean`: its body
mentions a bound variable, which no store binds. Evaluation is denotation in the model of the
runtime factory, so such a condition is read at the level of `Lambda.LExpr.denote` instead.
`eval_tt_eq_denote` crosses from "the condition evaluates to `true`" to "its denotation is
`true`", and the lemmas here read the denotation node by node: an operator is its
interpretation in the model, which is the Lean operation whenever the runtime factory is over
`Core.Factory`; a free variable is the value the store binds it to; a quantifier over `int` is
the Lean quantifier over `Int`, with the body read at the valuation extended by the bound value.

`TyDenote tc vt (tcons "bool" [])` is `Bool` by computation, not by a reducible unfolding, so an
equation between a denotation and a `Bool` does not type check at the transparency `simp` works
at. `toBool` and `toInt` make the conversion a term.

As in `Eval.lean`, every lemma is stated for any source location on every node and with the
types spelled as the lowering writes them. Each takes the typing witnesses of the sub-expressions
as hypotheses; a caller supplies them by type checking (`Lambda.LExpr.typeCheck_to_HasTypeA`). -/

public section

namespace Strata.Hoare.Denote

open _root_.Core _root_.Lambda

local notation "tInt" => LMonoTy.tcons "int" []
local notation "tBool" => LMonoTy.tcons "bool" []
local notation "tArrow" a:max b:max => LMonoTy.tcons "arrow" [a, b]

/-- A denotation at `bool`, as a `Bool`. -/
@[expose] def toBool {tc : TyConstrInterp} {vt : TyVarVal} (x : TyDenote tc vt tBool) : Bool := x

/-- A denotation at `int`, as an `Int`. -/
@[expose] def toInt {tc : TyConstrInterp} {vt : TyVarVal} (x : TyDenote tc vt tInt) : Int := x

/-- An `Int` as a value of the sort `int`, the form a bound integer takes in a valuation. -/
@[expose] def ofInt {tc : TyConstrInterp} {vt : TyVarVal} (v : Int) : TyDenote tc vt tInt := v

/-! ## Nodes, in any model

Stated with Strata's abbreviations for the types (`LMonoTy.int`, `LMonoTy.arrow`), which is how
its unfolding lemmas of `denote` rewrite. -/

section Nodes

variable {tc : TyConstrInterp} {op : OpInterp tc} (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
variable {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
variable {m m' m'' : ExpressionMetadata}

/-- A binary operator: its interpretation at the denotations of the operands. -/
private theorem denote_app2 {name : String} {a b c : LMonoTy} {e₁ e₂ : Expression.Expr}
    (h₁ : LExpr.HasTypeA Δ e₁ a) (h₂ : LExpr.HasTypeA Δ e₂ b)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨name, ()⟩ (some (.arrow a (.arrow b c)))) e₁) e₂) c) :
    LExpr.denote (T := CoreLParams) tc op fv vt bv
        (.app m (.app m' (.op m'' ⟨name, ()⟩ (some (.arrow a (.arrow b c)))) e₁) e₂) c h
      = (op name ((LMonoTy.arrow a (.arrow b c)).substTyVars vt)
          : SortDenote tc (a.substTyVars vt) → SortDenote tc (b.substTyVars vt) →
            SortDenote tc (c.substTyVars vt))
          (LExpr.denote (T := CoreLParams) tc op fv vt bv e₁ a h₁) (LExpr.denote (T := CoreLParams) tc op fv vt bv e₂ b h₂) := by
  have hop' : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ
      (.op m'' ⟨name, ()⟩ (some (.arrow a (.arrow b c)))) (.arrow a (.arrow b c)) := .op
  have happ1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ
      (.app m' (.op m'' ⟨name, ()⟩ (some (.arrow a (.arrow b c)))) e₁) (.arrow b c) :=
    .app hop' h₁
  rw [Lambda.denote_app bv happ1 h₂ h, Lambda.denote_app bv hop' h₁ happ1, Lambda.denote_op]

/-- A unary operator: its interpretation at the denotation of the operand. -/
private theorem denote_app1 {name : String} {a c : LMonoTy} {e : Expression.Expr}
    (h₁ : LExpr.HasTypeA Δ e a)
    (h : LExpr.HasTypeA Δ (.app m (.op m' ⟨name, ()⟩ (some (.arrow a c))) e) c) :
    LExpr.denote (T := CoreLParams) tc op fv vt bv (.app m (.op m' ⟨name, ()⟩ (some (.arrow a c))) e) c h
      = (op name ((LMonoTy.arrow a c).substTyVars vt)
          : SortDenote tc (a.substTyVars vt) → SortDenote tc (c.substTyVars vt))
          (LExpr.denote (T := CoreLParams) tc op fv vt bv e a h₁) := by
  have hop' : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ
      (.op m' ⟨name, ()⟩ (some (.arrow a c))) (.arrow a c) := .op
  rw [Lambda.denote_app bv hop' h₁ h, Lambda.denote_op]

/-- An equality holds exactly when its operands denote the same value. -/
private theorem denote_eq_iff {τ : LMonoTy} {e₁ e₂ : Expression.Expr}
    (h₁ : LExpr.HasTypeA Δ e₁ τ) (h₂ : LExpr.HasTypeA Δ e₂ τ)
    (h : LExpr.HasTypeA Δ (.eq m e₁ e₂) .bool) :
    ((LExpr.denote (T := CoreLParams) tc op fv vt bv (.eq m e₁ e₂) .bool h : Bool) = true)
      ↔ LExpr.denote (T := CoreLParams) tc op fv vt bv e₁ τ h₁ = LExpr.denote (T := CoreLParams) tc op fv vt bv e₂ τ h₂ := by
  constructor
  · intro htrue
    exact Classical.byContradiction fun hne => by
      rw [Lambda.denote_eq_false bv h₁ h₂ h hne] at htrue
      exact Bool.false_ne_true htrue
  · intro heq
    exact Lambda.denote_eq_true bv h₁ h₂ h heq

/-- An `Int` as a value of the sort `int`, at Strata's spelling of the type. -/
private def ofIntA {tc : TyConstrInterp} {vt : TyVarVal} (v : Int) : TyDenote tc vt .int := v

private theorem denote_forall_int_iff {name : String} {tr body : Expression.Expr}
    (hb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (.int :: Δ) body .bool)
    (h : LExpr.HasTypeA Δ (.quant m .all name (some .int) tr body) .bool) :
    ((LExpr.denote (T := CoreLParams) tc op fv vt bv (.quant m .all name (some .int) tr body) .bool h : Bool) = true)
      ↔ ∀ v : Int,
          (LExpr.denote (T := CoreLParams) tc op fv vt (.cons (ofIntA v) bv) body .bool hb : Bool) = true := by
  constructor
  · intro hall v
    refine Classical.byContradiction fun hv => ?_
    have hf := Lambda.denote_quant_all_false bv hb h (ofIntA v) (Bool.eq_false_iff.mpr hv)
    rw [hf] at hall
    exact Bool.false_ne_true hall
  · intro hall
    exact Lambda.denote_quant_all_true bv hb h (fun x => hall x)

private theorem denote_exists_int_iff {name : String} {tr body : Expression.Expr}
    (hb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (.int :: Δ) body .bool)
    (h : LExpr.HasTypeA Δ (.quant m .exist name (some .int) tr body) .bool) :
    ((LExpr.denote (T := CoreLParams) tc op fv vt bv (.quant m .exist name (some .int) tr body) .bool h : Bool) = true)
      ↔ ∃ v : Int,
          (LExpr.denote (T := CoreLParams) tc op fv vt (.cons (ofIntA v) bv) body .bool hb : Bool) = true := by
  constructor
  · intro hex
    refine Classical.byContradiction fun hnone => ?_
    have hall : ∀ x : TyDenote tc vt .int,
        (LExpr.denote (T := CoreLParams) tc op fv vt (.cons x bv) body .bool hb : Bool) = false :=
      fun x => Bool.eq_false_iff.mpr (fun hx => hnone ⟨x, hx⟩)
    rw [Lambda.denote_quant_exist_false bv hb h hall] at hex
    exact Bool.false_ne_true hex
  · rintro ⟨v, hv⟩
    exact Lambda.denote_quant_exist_true bv hb h (ofIntA v) hv

private theorem denote_fvar_int_abbr [TyConstrInterp.AllInhabited tc] {σ : CoreStore}
    {x : CoreIdent} {n : Int} (hx : σ x = some (SemValue.ofInt tc n))
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.read m x (some .int)) .int) :
    (LExpr.denote (T := CoreLParams) tc op (ValStore.fvarVal (T := CoreLParams) tc σ) vt bv
      (.read m x (some .int)) .int h : Int) = n := by
  rw [Lambda.denote_fvar]
  show (ValStore.fvarVal (T := CoreLParams) tc σ x (LMonoTy.int.substTyVars vt) : Int) = n
  simp only [ValStore.fvarVal, hx, Option.bind_some]
  have hr : (SemValue.ofInt tc n).read tc (LMonoTy.int.substTyVars vt) = some n :=
    SemValue.read_self (SemValue.ofInt tc n)
  rw [hr]
  rfl

private theorem denote_fvar_bool_abbr [TyConstrInterp.AllInhabited tc] {σ : CoreStore}
    {x : CoreIdent} {p : Bool} (hx : σ x = some (SemValue.ofBool tc p))
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.read m x (some .bool)) .bool) :
    (LExpr.denote (T := CoreLParams) tc op (ValStore.fvarVal (T := CoreLParams) tc σ) vt bv
      (.read m x (some .bool)) .bool h : Bool) = p := by
  rw [Lambda.denote_fvar]
  show (ValStore.fvarVal (T := CoreLParams) tc σ x (LMonoTy.bool.substTyVars vt) : Bool) = p
  simp only [ValStore.fvarVal, hx, Option.bind_some]
  have hr : (SemValue.ofBool tc p).read tc (LMonoTy.bool.substTyVars vt) = some p :=
    SemValue.read_self (SemValue.ofBool tc p)
  rw [hr]
  rfl

private theorem denote_forall_iff {name : String} {tr body : Expression.Expr} {qty : LMonoTy}
    (hb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (qty :: Δ) body .bool)
    (h : LExpr.HasTypeA Δ (.quant m .all name (some qty) tr body) .bool) :
    ((LExpr.denote (T := CoreLParams) tc op fv vt bv (.quant m .all name (some qty) tr body) .bool h : Bool) = true)
      ↔ ∀ v : TyDenote tc vt qty,
          (LExpr.denote (T := CoreLParams) tc op fv vt (.cons v bv) body .bool hb : Bool) = true := by
  constructor
  · intro hall v
    refine Classical.byContradiction fun hv => ?_
    have hf := Lambda.denote_quant_all_false bv hb h v (Bool.eq_false_iff.mpr hv)
    rw [hf] at hall
    exact Bool.false_ne_true hall
  · intro hall
    exact Lambda.denote_quant_all_true bv hb h (fun x => hall x)

private theorem denote_exists_iff {name : String} {tr body : Expression.Expr} {qty : LMonoTy}
    (hb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (qty :: Δ) body .bool)
    (h : LExpr.HasTypeA Δ (.quant m .exist name (some qty) tr body) .bool) :
    ((LExpr.denote (T := CoreLParams) tc op fv vt bv (.quant m .exist name (some qty) tr body) .bool h : Bool) = true)
      ↔ ∃ v : TyDenote tc vt qty,
          (LExpr.denote (T := CoreLParams) tc op fv vt (.cons v bv) body .bool hb : Bool) = true := by
  constructor
  · intro hex
    refine Classical.byContradiction fun hnone => ?_
    have hall : ∀ x : TyDenote tc vt qty,
        (LExpr.denote (T := CoreLParams) tc op fv vt (.cons x bv) body .bool hb : Bool) = false :=
      fun x => Bool.eq_false_iff.mpr (fun hx => hnone ⟨x, hx⟩)
    rw [Lambda.denote_quant_exist_false bv hb h hall] at hex
    exact Bool.false_ne_true hex
  · rintro ⟨v, hv⟩
    exact Lambda.denote_quant_exist_true bv hb h v hv

private theorem denote_fvar_sort [TyConstrInterp.AllInhabited tc] {σ : CoreStore}
    {x : CoreIdent} {T : LMonoTy} {a : TyDenote tc vt T}
    (hx : σ x = some ⟨tc, T.substTyVars vt, a⟩)
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.read m x (some T)) T) :
    LExpr.denote (T := CoreLParams) tc op (ValStore.fvarVal (T := CoreLParams) tc σ) vt bv
      (.read m x (some T)) T h = a := by
  rw [Lambda.denote_fvar]
  show ValStore.fvarVal (T := CoreLParams) tc σ x (T.substTyVars vt) = a
  simp only [ValStore.fvarVal, hx, Option.bind_some]
  have hr : (⟨tc, T.substTyVars vt, a⟩ : SemValue).read tc (T.substTyVars vt) = some a :=
    SemValue.read_self _
  rw [hr]
  rfl

end Nodes

/-! ## Leaves, equality, conditionals and binders -/

section Leaves

variable {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal}
variable {Δ : List LMonoTy} {bv : BVarVal tc vt Δ}
variable {m : ExpressionMetadata}

theorem denote_lit_int {i : Int}
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.const m (.intConst i)) tInt) :
    toInt (LExpr.denote (T := CoreLParams) tc op fv vt bv (.const m (.intConst i)) tInt h) = i :=
  Lambda.denote_intConst tc op fv vt bv h

theorem denote_lit_bool {b : Bool}
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.const m (.boolConst b)) tBool) :
    toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv (.const m (.boolConst b)) tBool h) = b :=
  Lambda.denote_boolConst tc op fv vt bv h

/-- A bit-vector literal is the `BitVec` it writes. -/
theorem denote_lit_bv {n : Nat} {b : BitVec n}
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.const m (.bitvecConst n b)) (.bitvec n)) :
    LExpr.denote (T := CoreLParams) tc op fv vt bv (.const m (.bitvecConst n b)) (.bitvec n) h = b :=
  Lambda.denote_bitvecConst tc op fv vt bv h

/-- An integer variable, read from a store that binds it to an integer of the model. -/
theorem denote_var_int [TyConstrInterp.AllInhabited tc] {σ : CoreStore} {x : CoreIdent} {n : Int}
    (hx : σ x = some (SemValue.ofInt tc n))
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.read m x (some tInt)) tInt) :
    toInt (LExpr.denote (T := CoreLParams) tc op (ValStore.fvarVal (T := CoreLParams) tc σ) vt bv
      (.read m x (some tInt)) tInt h) = n :=
  denote_fvar_int_abbr vt bv hx h

/-- A Boolean variable, read from a store that binds it to a Boolean of the model. -/
theorem denote_var_bool [TyConstrInterp.AllInhabited tc] {σ : CoreStore} {x : CoreIdent}
    {p : Bool} (hx : σ x = some (SemValue.ofBool tc p))
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.read m x (some tBool)) tBool) :
    toBool (LExpr.denote (T := CoreLParams) tc op (ValStore.fvarVal (T := CoreLParams) tc σ) vt bv
      (.read m x (some tBool)) tBool h) = p :=
  denote_fvar_bool_abbr vt bv hx h

/-- Equality of two integer operands, as the Boolean it denotes. -/
theorem denote_eq_int {e₁ e₂ : Expression.Expr}
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ (.eq m e₁ e₂) tBool) :
    toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv (.eq m e₁ e₂) tBool h)
      = decide (toInt (LExpr.denote (T := CoreLParams) tc op fv vt bv e₁ tInt h₁)
        = toInt (LExpr.denote (T := CoreLParams) tc op fv vt bv e₂ tInt h₂)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact denote_eq_iff fv vt bv h₁ h₂ h

theorem denote_eq_bool {e₁ e₂ : Expression.Expr}
    (h₁ : LExpr.HasTypeA Δ e₁ tBool) (h₂ : LExpr.HasTypeA Δ e₂ tBool)
    (h : LExpr.HasTypeA Δ (.eq m e₁ e₂) tBool) :
    toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv (.eq m e₁ e₂) tBool h)
      = decide (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv e₁ tBool h₁)
        = toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv e₂ tBool h₂)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact denote_eq_iff fv vt bv h₁ h₂ h

theorem toInt_cond (b : Bool) (x y : TyDenote tc vt tInt) :
    toInt (cond b x y) = cond b (toInt x) (toInt y) := by
  cases b <;> rfl

theorem toBool_cond (b : Bool) (x y : TyDenote tc vt tBool) :
    toBool (cond b x y) = cond b (toBool x) (toBool y) := by
  cases b <;> rfl

/-- A conditional expression at `int` is the conditional of its branches. -/
theorem denote_ite_int {c t e : Expression.Expr}
    (hc : LExpr.HasTypeA Δ c tBool)
    (ht : LExpr.HasTypeA Δ t tInt) (he : LExpr.HasTypeA Δ e tInt)
    (h : LExpr.HasTypeA Δ (.ite m c t e) tInt) :
    toInt (LExpr.denote (T := CoreLParams) tc op fv vt bv (.ite m c t e) tInt h)
      = cond (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv c tBool hc))
          (toInt (LExpr.denote (T := CoreLParams) tc op fv vt bv t tInt ht))
          (toInt (LExpr.denote (T := CoreLParams) tc op fv vt bv e tInt he)) :=
  (congrArg toInt (Lambda.denote_ite (bvarVal := bv) hc ht he h)).trans (toInt_cond _ _ _)

theorem denote_ite_bool {c t e : Expression.Expr}
    (hc : LExpr.HasTypeA Δ c tBool)
    (ht : LExpr.HasTypeA Δ t tBool) (he : LExpr.HasTypeA Δ e tBool)
    (h : LExpr.HasTypeA Δ (.ite m c t e) tBool) :
    toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv (.ite m c t e) tBool h)
      = cond (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv c tBool hc))
          (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv t tBool ht))
          (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv e tBool he)) :=
  (congrArg toBool (Lambda.denote_ite (bvarVal := bv) hc ht he h)).trans (toBool_cond _ _ _)

/-! ### Bound variables and quantifiers

A quantifier in a clause binds a variable its body reads as `bvar 0` (an enclosing binder's
variable as `bvar 1`, and so on). Its denotation at `bool` is the Lean quantifier over the
values of the bound type, with the body read at the valuation extended by the value. Only
integer bound variables are lifted. -/

/-- The innermost bound integer. -/
theorem denote_bvar_zero_int {τs : List LMonoTy} {bv : BVarVal tc vt τs} {v : Int}
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (tInt :: τs) (.bvar m 0) tInt) :
    toInt (LExpr.denote (T := CoreLParams) tc op fv vt (.cons (ofInt v) bv) (.bvar m 0) tInt h) = v := by
  unfold toInt
  rw [Lambda.denote_bvar]
  rfl

/-- A bound integer of an enclosing binder. -/
theorem denote_bvar_succ_int {τ : LMonoTy} {τs : List LMonoTy} {bv : BVarVal tc vt τs}
    {x : TyDenote tc vt τ} {i : Nat}
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (τ :: τs) (.bvar m (i + 1)) tInt)
    (h' : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) τs (.bvar m i) tInt) :
    toInt (LExpr.denote (T := CoreLParams) tc op fv vt (.cons x bv) (.bvar m (i + 1)) tInt h)
      = toInt (LExpr.denote (T := CoreLParams) tc op fv vt bv (.bvar m i) tInt h') := by
  unfold toInt
  rw [Lambda.denote_bvar, Lambda.denote_bvar]
  rfl

/-- A universal quantifier over `int`. -/
theorem denote_forall_int {name : String} {tr body : Expression.Expr}
    (hb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (tInt :: Δ) body tBool)
    (h : LExpr.HasTypeA Δ (.quant m .all name (some tInt) tr body) tBool) :
    (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv (.quant m .all name (some tInt) tr body) tBool h) = true)
      = ∀ v : Int, toBool (LExpr.denote (T := CoreLParams) tc op fv vt (.cons (ofInt v) bv) body tBool hb) = true :=
  propext (denote_forall_int_iff fv vt bv hb h)

/-- An existential quantifier over `int`. -/
theorem denote_exists_int {name : String} {tr body : Expression.Expr}
    (hb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (tInt :: Δ) body tBool)
    (h : LExpr.HasTypeA Δ (.quant m .exist name (some tInt) tr body) tBool) :
    (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv (.quant m .exist name (some tInt) tr body) tBool h) = true)
      = ∃ v : Int, toBool (LExpr.denote (T := CoreLParams) tc op fv vt (.cons (ofInt v) bv) body tBool hb) = true :=
  propext (denote_exists_int_iff fv vt bv hb h)

end Leaves

section Operators

variable {f : Expression.Factory} {fv : FreeVarVal CoreLParams f.model.tcInterp} {vt : TyVarVal}
variable {Δ : List LMonoTy} {bv : BVarVal f.model.tcInterp vt Δ}
variable {m m' m'' : ExpressionMetadata} {e₁ e₂ : Expression.Expr}

/-! ## Operators, in the model of a runtime factory over `Core.Factory` -/

/-! ### Integer arithmetic -/

theorem denote_add (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Add", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
      tInt) :
    toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Add", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
        tInt h)
      = toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
        + toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂) :=
  (denote_app2 (a := .int) (b := .int) (c := .int) fv vt bv h₁ h₂ h).trans
    (Core.intAdd_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intAdd) _ _)

theorem denote_sub (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Sub", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
      tInt) :
    toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Sub", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
        tInt h)
      = toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
        - toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂) :=
  (denote_app2 (a := .int) (b := .int) (c := .int) fv vt bv h₁ h₂ h).trans
    (Core.intSub_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intSub) _ _)

theorem denote_mul (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Mul", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
      tInt) :
    toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Mul", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
        tInt h)
      = toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
        * toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂) :=
  (denote_app2 (a := .int) (b := .int) (c := .int) fv vt bv h₁ h₂ h).trans
    (Core.intMul_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intMul) _ _)

/-- Division, at a divisor that denotes a non-zero integer. -/
theorem denote_div (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Div", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
      tInt)
    (hb : toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂) ≠ 0) :
    toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Div", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
        tInt h)
      = toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
        / toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂) :=
  (denote_app2 (a := .int) (b := .int) (c := .int) fv vt bv h₁ h₂ h).trans
    (Core.intDiv_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intDiv) _ _ hb)

theorem denote_mod (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Mod", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
      tInt)
    (hb : toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂) ≠ 0) :
    toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Mod", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
        tInt h)
      = toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
        % toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂) :=
  (denote_app2 (a := .int) (b := .int) (c := .int) fv vt bv h₁ h₂ h).trans
    (Core.intMod_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intMod) _ _ hb)

/-! ### Division and remainder at any divisor

Core defines `/` and `%` at a non-zero divisor only. At zero the value is the one the model gives
the operator there, about which nothing is known. `orAt0 b u x` is `u` at the divisor `b = 0` and `x`
elsewhere; it is `x` where the divisor is known not to be zero, and a conditional otherwise. -/

/-- `x`, unless the divisor `b` is zero, and then `u`. -/
@[expose] def orAt0 (b u x : Int) : Int := if b = 0 then u else x

theorem orAt0_of_ne {b : Int} (u x : Int) (hb : b ≠ 0) : orAt0 b u x = x := ite_eq_right hb

theorem orAt0_eq (b u x : Int) : orAt0 b u x = if b = 0 then u else x := rfl

theorem denote_div_any (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Div", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
      tInt) :
    toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Div", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
        tInt h)
      = orAt0 (toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂))
          (toInt ((f.model.opInterp "Int.Div" ((tArrow tInt (tArrow tInt tInt)).substTyVars vt)
              : TyDenote f.model.tcInterp vt tInt → TyDenote f.model.tcInterp vt tInt →
                TyDenote f.model.tcInterp vt tInt)
            (ofInt (toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)))
            (ofInt 0)))
          (toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
            / toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂)) := by
  by_cases hb : toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂) = 0
  · rw [orAt0_eq, ite_eq_left hb, ← hb]
    exact denote_app2 (a := .int) (b := .int) (c := .int) fv vt bv h₁ h₂ h
  · rw [orAt0_of_ne _ _ hb]
    exact denote_div hfac h₁ h₂ h hb

theorem denote_mod_any (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Mod", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
      tInt) :
    toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Mod", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) e₁) e₂)
        tInt h)
      = orAt0 (toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂))
          (toInt ((f.model.opInterp "Int.Mod" ((tArrow tInt (tArrow tInt tInt)).substTyVars vt)
              : TyDenote f.model.tcInterp vt tInt → TyDenote f.model.tcInterp vt tInt →
                TyDenote f.model.tcInterp vt tInt)
            (ofInt (toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)))
            (ofInt 0)))
          (toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
            % toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂)) := by
  by_cases hb : toInt (LExpr.denote f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂) = 0
  · rw [orAt0_eq, ite_eq_left hb, ← hb]
    exact denote_app2 (a := .int) (b := .int) (c := .int) fv vt bv h₁ h₂ h
  · rw [orAt0_of_ne _ _ hb]
    exact denote_mod hfac h₁ h₂ h hb

theorem denote_neg (hfac : Eval.OverCore f.factory) (h₁ : LExpr.HasTypeA Δ e₁ tInt)
    (h : LExpr.HasTypeA Δ (.app m (.op m' ⟨"Int.Neg", ()⟩ (some (tArrow tInt tInt))) e₁) tInt) :
    toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.op m' ⟨"Int.Neg", ()⟩ (some (tArrow tInt tInt))) e₁) tInt h)
      = - toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁) :=
  (denote_app1 (a := .int) (c := .int) fv vt bv h₁ h).trans
    (Eval.intNeg_opInterp_of_lookup f.model (hfac _ _ Eval.coreFactory_intNeg) _)

/-! ### Integer comparisons -/

theorem denote_lt (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Lt", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) e₁) e₂)
      tBool) :
    toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Lt", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) e₁) e₂)
        tBool h)
      = decide (toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
        < toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂)) :=
  (denote_app2 (a := .int) (b := .int) (c := .bool) fv vt bv h₁ h₂ h).trans
    (Core.intLt_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intLt) _ _)

theorem denote_le (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Le", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) e₁) e₂)
      tBool) :
    toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Le", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) e₁) e₂)
        tBool h)
      = decide (toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
        ≤ toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂)) :=
  (denote_app2 (a := .int) (b := .int) (c := .bool) fv vt bv h₁ h₂ h).trans
    (Core.intLe_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intLe) _ _)

theorem denote_gt (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Gt", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) e₁) e₂)
      tBool) :
    toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Gt", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) e₁) e₂)
        tBool h)
      = decide (toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
        > toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂)) :=
  (denote_app2 (a := .int) (b := .int) (c := .bool) fv vt bv h₁ h₂ h).trans
    (Core.intGt_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intGt) _ _)

theorem denote_ge (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tInt) (h₂ : LExpr.HasTypeA Δ e₂ tInt)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Int.Ge", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) e₁) e₂)
      tBool) :
    toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Int.Ge", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) e₁) e₂)
        tBool h)
      = decide (toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tInt h₁)
        ≥ toInt (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tInt h₂)) :=
  (denote_app2 (a := .int) (b := .int) (c := .bool) fv vt bv h₁ h₂ h).trans
    (Core.intGe_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intGe) _ _)

/-! ### Boolean connectives -/

theorem denote_and (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tBool) (h₂ : LExpr.HasTypeA Δ e₂ tBool)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Bool.And", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) e₁) e₂)
      tBool) :
    toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Bool.And", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) e₁) e₂)
        tBool h)
      = (toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tBool h₁)
        && toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tBool h₂)) :=
  (denote_app2 (a := .bool) (b := .bool) (c := .bool) fv vt bv h₁ h₂ h).trans
    (Core.boolAnd_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_boolAnd) _ _)

theorem denote_or (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tBool) (h₂ : LExpr.HasTypeA Δ e₂ tBool)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Bool.Or", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) e₁) e₂)
      tBool) :
    toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Bool.Or", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) e₁) e₂)
        tBool h)
      = (toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tBool h₁)
        || toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tBool h₂)) :=
  (denote_app2 (a := .bool) (b := .bool) (c := .bool) fv vt bv h₁ h₂ h).trans
    (Core.boolOr_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_boolOr) _ _)

theorem denote_implies (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tBool) (h₂ : LExpr.HasTypeA Δ e₂ tBool)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Bool.Implies", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) e₁) e₂)
      tBool) :
    toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Bool.Implies", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) e₁) e₂)
        tBool h)
      = (!toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tBool h₁)
        || toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tBool h₂)) :=
  (denote_app2 (a := .bool) (b := .bool) (c := .bool) fv vt bv h₁ h₂ h).trans
    (Core.boolImplies_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_boolImplies) _ _)

theorem denote_equiv (hfac : Eval.OverCore f.factory)
    (h₁ : LExpr.HasTypeA Δ e₁ tBool) (h₂ : LExpr.HasTypeA Δ e₂ tBool)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨"Bool.Equiv", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) e₁) e₂)
      tBool) :
    toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.app m' (.op m'' ⟨"Bool.Equiv", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) e₁) e₂)
        tBool h)
      = (toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tBool h₁)
        == toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₂ tBool h₂)) :=
  (denote_app2 (a := .bool) (b := .bool) (c := .bool) fv vt bv h₁ h₂ h).trans
    (Eval.boolEquiv_opInterp_of_lookup f.model (hfac _ _ Eval.coreFactory_boolEquiv) _ _)

theorem denote_not (hfac : Eval.OverCore f.factory) (h₁ : LExpr.HasTypeA Δ e₁ tBool)
    (h : LExpr.HasTypeA Δ (.app m (.op m' ⟨"Bool.Not", ()⟩ (some (tArrow tBool tBool))) e₁) tBool) :
    toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv
        (.app m (.op m' ⟨"Bool.Not", ()⟩ (some (tArrow tBool tBool))) e₁) tBool h)
      = !toBool (LExpr.denote (T := CoreLParams) f.model.tcInterp f.model.opInterp fv vt bv e₁ tBool h₁) :=
  (denote_app1 (a := .bool) (c := .bool) fv vt bv h₁ h).trans
    (Core.boolNot_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_boolNot) _)

end Operators

/-! ## Operators that are not built in, and values of other sorts

A function the program declares, or a built-in function with no Lean operation here, is read as
its interpretation in the model, applied to the denotations of its arguments. A variable of a
type other than `int` and `bool` is read as the value of that type the store binds it to
(`Eval.sortVal`), and equality, conditionals and quantifiers are read at any type.

These lemmas match the nodes the lemmas above match. Each asks that the operator is not one of
`builtinOps`, or the type not `int` or `bool`, so that the lemmas above apply where they can.

An argument of such an operator is marked `arg`. At `int` or `bool` the mark is where the
denotation is read as an `Int` or a `Bool` again (`arg_int`, `arg_bool`); elsewhere it is
dropped once the reading is done. -/

/-- The operators read as Lean operations. -/
@[expose] def builtinOps : List String :=
  ["Int.Add", "Int.Sub", "Int.Mul", "Int.Div", "Int.Mod", "Int.Neg", "Int.Lt", "Int.Le",
   "Int.Gt", "Int.Ge", "Bool.And", "Bool.Or", "Bool.Implies", "Bool.Equiv", "Bool.Not"]

/-- An argument of an operator that is not built in, or an operand at a type other than `int`
and `bool`. -/
@[expose] def arg {tc : TyConstrInterp} {vt : TyVarVal} {T : LMonoTy} (x : TyDenote tc vt T) :
    TyDenote tc vt T := x

/-- A `Bool` as a value of the sort `bool`. -/
@[expose] def ofBool {tc : TyConstrInterp} {vt : TyVarVal} (b : Bool) : TyDenote tc vt tBool := b

theorem arg_int {tc : TyConstrInterp} {vt : TyVarVal} (x : TyDenote tc vt tInt) :
    arg x = ofInt (toInt x) := rfl

theorem arg_bool {tc : TyConstrInterp} {vt : TyVarVal} (x : TyDenote tc vt tBool) :
    arg x = ofBool (toBool x) := rfl

theorem toInt_ofInt {tc : TyConstrInterp} {vt : TyVarVal} (v : Int) :
    toInt (ofInt (tc := tc) (vt := vt) v) = v := rfl

theorem toBool_ofBool {tc : TyConstrInterp} {vt : TyVarVal} (b : Bool) :
    toBool (ofBool (tc := tc) (vt := vt) b) = b := rfl

section Opaque

variable {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal}
variable {Δ : List LMonoTy} {bv : BVarVal tc vt Δ}
variable {m m' m'' : ExpressionMetadata}

/-- A constant that is not built in: its interpretation. -/
theorem denote_op0 {name : String} {c : LMonoTy} (_hname : name ∉ builtinOps)
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.op m ⟨name, ()⟩ (some c)) c) :
    LExpr.denote (T := CoreLParams) tc op fv vt bv (.op m ⟨name, ()⟩ (some c)) c h = op name (c.substTyVars vt) := by
  rw [Lambda.denote_op]

/-- A unary operator that is not built in: its interpretation at the argument. -/
theorem denote_op1 {name : String} {a c : LMonoTy} {e : Expression.Expr}
    (_hname : name ∉ builtinOps) (h₁ : LExpr.HasTypeA Δ e a)
    (h : LExpr.HasTypeA Δ (.app m (.op m' ⟨name, ()⟩ (some (tArrow a c))) e) c) :
    LExpr.denote (T := CoreLParams) tc op fv vt bv (.app m (.op m' ⟨name, ()⟩ (some (tArrow a c))) e) c h
      = (op name ((tArrow a c).substTyVars vt) : TyDenote tc vt a → TyDenote tc vt c)
          (arg (LExpr.denote (T := CoreLParams) tc op fv vt bv e a h₁)) :=
  denote_app1 fv vt bv h₁ h

/-- A binary operator that is not built in: its interpretation at the arguments. -/
theorem denote_op2 {name : String} {a b c : LMonoTy} {e₁ e₂ : Expression.Expr}
    (_hname : name ∉ builtinOps) (h₁ : LExpr.HasTypeA Δ e₁ a) (h₂ : LExpr.HasTypeA Δ e₂ b)
    (h : LExpr.HasTypeA Δ
      (.app m (.app m' (.op m'' ⟨name, ()⟩ (some (tArrow a (tArrow b c)))) e₁) e₂) c) :
    LExpr.denote (T := CoreLParams) tc op fv vt bv
        (.app m (.app m' (.op m'' ⟨name, ()⟩ (some (tArrow a (tArrow b c)))) e₁) e₂) c h
      = (op name ((tArrow a (tArrow b c)).substTyVars vt)
          : TyDenote tc vt a → TyDenote tc vt b → TyDenote tc vt c)
          (arg (LExpr.denote (T := CoreLParams) tc op fv vt bv e₁ a h₁)) (arg (LExpr.denote (T := CoreLParams) tc op fv vt bv e₂ b h₂)) :=
  denote_app2 fv vt bv h₁ h₂ h

/-- Whether the operator at the head of an application is one that is not built in. -/
@[expose] def headNotBuiltin : Expression.Expr → Bool
  | .op _ o _ => !builtinOps.contains o.name
  | .app _ f _ => headNotBuiltin f
  | _ => false

/-- A function applied to its last operand. It has a name of its own while a condition is read,
so that the function is an argument `simp` reads; once it is read the application is plain
again. -/
@[expose] def applyLast {tc : TyConstrInterp} {vt : TyVarVal} {a c : LMonoTy}
    (f : TyDenote tc vt a → TyDenote tc vt c) (x : TyDenote tc vt a) : TyDenote tc vt c := f x

/-- An operator that is not built in, at three operands or more: what it denotes at all operands
but the last, applied to the last. The first operands are read by this lemma again, or by
`denote_op2` once two are left. The type of the last operand is found with the typing of the
others. -/
theorem denote_opN {a c : LMonoTy} {f e₁ e₂ e₃ : Expression.Expr}
    (_hhead : headNotBuiltin f = true)
    (hf : LExpr.HasTypeA Δ (.app m' (.app m'' f e₁) e₂) (tArrow a c))
    (h₃ : LExpr.HasTypeA Δ e₃ a)
    (h : LExpr.HasTypeA Δ (.app m (.app m' (.app m'' f e₁) e₂) e₃) c) :
    LExpr.denote tc op fv vt bv (.app m (.app m' (.app m'' f e₁) e₂) e₃) c h
      = applyLast (a := a) (c := c)
          (LExpr.denote tc op fv vt bv (.app m' (.app m'' f e₁) e₂) (tArrow a c) hf)
          (arg (LExpr.denote tc op fv vt bv e₃ a h₃)) :=
  Lambda.denote_app bv hf h₃ h

/-- A variable of any type, read from a store that binds it to a value of that type. -/
theorem denote_var_sort [TyConstrInterp.AllInhabited tc] {σ : CoreStore} {x : CoreIdent}
    {T : LMonoTy} {a : TyDenote tc vt T} (_hT : T ≠ tInt ∧ T ≠ tBool)
    (hx : σ x = some ⟨tc, T.substTyVars vt, a⟩)
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.read m x (some T)) T) :
    LExpr.denote (T := CoreLParams) tc op (ValStore.fvarVal (T := CoreLParams) tc σ) vt bv
      (.read m x (some T)) T h = a :=
  denote_fvar_sort vt bv hx h

/-- A bit-vector variable, read from a store that binds it to a `BitVec`. Apart from
`denote_var_sort`: a literal is of type `BitVec n`, which is the type of a value of `bv n` only
once that type is unfolded, and `simp` does not unfold it when it takes the value from the
slot. -/
theorem denote_var_bv [TyConstrInterp.AllInhabited tc] {σ : CoreStore} {x : CoreIdent}
    {n : Nat} {b : BitVec n}
    (hx : σ x = some ⟨tc, (LMonoTy.bitvec n).substTyVars vt, b⟩)
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.read m x (some (.bitvec n)))
      (.bitvec n)) :
    LExpr.denote (T := CoreLParams) tc op (ValStore.fvarVal (T := CoreLParams) tc σ) vt bv
      (.read m x (some (.bitvec n))) (.bitvec n) h = b :=
  denote_fvar_sort vt bv hx h

open Classical in
/-- Whether two values of a type other than `int` and `bool` are equal. It has a name of its
own while a condition is read: to rewrite an operand under `decide (x = y)`, `simp` asks for a
`Decidable` instance of the equality it rewrites to, and an arbitrary type has none. So it is
also not read as the proposition `x = y` before the operands are read. Once they are, it is
`decide (x = y)` again. -/
@[expose] noncomputable def eqSort {α : Type} (x y : α) : Bool := decide (x = y)

theorem eqSort_eq_true {α : Type} (x y : α) : (eqSort x y = true) = (x = y) := by
  simp [eqSort]

/-- Equality of two operands at a type other than `int` and `bool`. -/
theorem denote_eq_sort {τ : LMonoTy} {e₁ e₂ : Expression.Expr}
    (h₁ : LExpr.HasTypeA Δ e₁ τ) (h₂ : LExpr.HasTypeA Δ e₂ τ) (_hτ : τ ≠ tInt ∧ τ ≠ tBool)
    (h : LExpr.HasTypeA Δ (.eq m e₁ e₂) tBool) :
    toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv (.eq m e₁ e₂) tBool h)
      = eqSort (arg (LExpr.denote (T := CoreLParams) tc op fv vt bv e₁ τ h₁))
        (arg (LExpr.denote (T := CoreLParams) tc op fv vt bv e₂ τ h₂)) := by
  rw [Bool.eq_iff_iff, eqSort_eq_true]
  exact denote_eq_iff fv vt bv h₁ h₂ h

/-- A conditional expression at a type other than `int` and `bool`. -/
theorem denote_ite_sort {τ : LMonoTy} {c t e : Expression.Expr}
    (hc : LExpr.HasTypeA Δ c tBool) (ht : LExpr.HasTypeA Δ t τ) (he : LExpr.HasTypeA Δ e τ)
    (_hτ : τ ≠ tInt ∧ τ ≠ tBool) (h : LExpr.HasTypeA Δ (.ite m c t e) τ) :
    LExpr.denote (T := CoreLParams) tc op fv vt bv (.ite m c t e) τ h
      = cond (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv c tBool hc))
          (arg (LExpr.denote (T := CoreLParams) tc op fv vt bv t τ ht)) (arg (LExpr.denote (T := CoreLParams) tc op fv vt bv e τ he)) :=
  Lambda.denote_ite (bvarVal := bv) hc ht he h

/-- The innermost bound variable. -/
theorem denote_bvar_zero {τ : LMonoTy} {τs : List LMonoTy} {bv : BVarVal tc vt τs}
    {x : TyDenote tc vt τ} (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (τ :: τs) (.bvar m 0) τ) :
    LExpr.denote (T := CoreLParams) tc op fv vt (.cons x bv) (.bvar m 0) τ h = x := by
  rw [Lambda.denote_bvar]
  rfl

/-- A bound variable of an enclosing binder. -/
theorem denote_bvar_succ {τ τ' : LMonoTy} {τs : List LMonoTy} {bv : BVarVal tc vt τs}
    {x : TyDenote tc vt τ'} {i : Nat}
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (τ' :: τs) (.bvar m (i + 1)) τ)
    (h' : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) τs (.bvar m i) τ) :
    LExpr.denote (T := CoreLParams) tc op fv vt (.cons x bv) (.bvar m (i + 1)) τ h
      = LExpr.denote (T := CoreLParams) tc op fv vt bv (.bvar m i) τ h' := by
  rw [Lambda.denote_bvar, Lambda.denote_bvar]
  rfl

/-- A universal quantifier over a type other than `int`. -/
theorem denote_forall_sort {name : String} {tr body : Expression.Expr} {qty : LMonoTy}
    (_hq : qty ≠ tInt) (hb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (qty :: Δ) body tBool)
    (h : LExpr.HasTypeA Δ (.quant m .all name (some qty) tr body) tBool) :
    (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv (.quant m .all name (some qty) tr body) tBool h) = true)
      = ∀ v : TyDenote tc vt qty,
          toBool (LExpr.denote (T := CoreLParams) tc op fv vt (.cons v bv) body tBool hb) = true :=
  propext (denote_forall_iff fv vt bv hb h)

/-- An existential quantifier over a type other than `int`. -/
theorem denote_exists_sort {name : String} {tr body : Expression.Expr} {qty : LMonoTy}
    (_hq : qty ≠ tInt) (hb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (qty :: Δ) body tBool)
    (h : LExpr.HasTypeA Δ (.quant m .exist name (some qty) tr body) tBool) :
    (toBool (LExpr.denote (T := CoreLParams) tc op fv vt bv (.quant m .exist name (some qty) tr body) tBool h) = true)
      = ∃ v : TyDenote tc vt qty,
          toBool (LExpr.denote (T := CoreLParams) tc op fv vt (.cons v bv) body tBool hb) = true :=
  propext (denote_exists_iff fv vt bv hb h)

/-! ### A quantifier as a Boolean

A quantifier that is an operand, of `<==>`, of a connective under one, or of a function, stands
for a `Bool`. It is read as `propB P`, with `P` the Lean quantifier, and the connectives around it
are read into `P`. The name is for the time of the reading: under `decide P`, `simp` asks for an
instance of the proposition it rewrites to. What is left of it is `decide P` again. -/

open Classical in
/-- Whether a proposition holds. -/
@[expose] noncomputable def propB (p : Prop) : Bool := decide p

theorem propB_eq_true (p : Prop) : (propB p = true) = p := by simp [propB]

theorem propB_eq_false (p : Prop) : (propB p = false) = ¬ p := by simp [propB]

theorem eq_propB (b : Bool) (p : Prop) : (b = propB p) = (b = true ↔ p) := by
  rw [Bool.eq_iff_iff, propB_eq_true]

theorem propB_eq (p : Prop) (b : Bool) : (propB p = b) = (p ↔ b = true) := by
  rw [Bool.eq_iff_iff, propB_eq_true]

theorem propB_and (p : Prop) (b : Bool) : (propB p && b) = propB (p ∧ b = true) := by
  rw [Bool.eq_iff_iff]; simp [propB]

theorem and_propB (b : Bool) (p : Prop) : (b && propB p) = propB (b = true ∧ p) := by
  rw [Bool.eq_iff_iff]; simp [propB]

theorem propB_or (p : Prop) (b : Bool) : (propB p || b) = propB (p ∨ b = true) := by
  rw [Bool.eq_iff_iff]; simp [propB]

theorem or_propB (b : Bool) (p : Prop) : (b || propB p) = propB (b = true ∨ p) := by
  rw [Bool.eq_iff_iff]; simp [propB]

theorem not_propB (p : Prop) : (!propB p) = propB (¬ p) := by
  rw [Bool.eq_iff_iff]; simp [propB]

theorem propB_beq (p : Prop) (b : Bool) : (propB p == b) = propB (p ↔ b = true) := by
  rw [Bool.eq_iff_iff, propB_eq_true, beq_iff_eq, propB_eq]

theorem beq_propB (b : Bool) (p : Prop) : (b == propB p) = propB (b = true ↔ p) := by
  rw [Bool.eq_iff_iff, propB_eq_true, beq_iff_eq, eq_propB]

theorem denote_forall_int_propB {name : String} {tr body : Expression.Expr}
    (hb : LExpr.HasTypeA (T := CoreLParams) (tInt :: Δ) body tBool)
    (h : LExpr.HasTypeA Δ (.quant m .all name (some tInt) tr body) tBool) :
    toBool (LExpr.denote tc op fv vt bv (.quant m .all name (some tInt) tr body) tBool h)
      = propB (∀ v : Int, toBool (LExpr.denote tc op fv vt (.cons (ofInt v) bv) body tBool hb) = true) := by
  rw [eq_propB, denote_forall_int hb h]

theorem denote_exists_int_propB {name : String} {tr body : Expression.Expr}
    (hb : LExpr.HasTypeA (T := CoreLParams) (tInt :: Δ) body tBool)
    (h : LExpr.HasTypeA Δ (.quant m .exist name (some tInt) tr body) tBool) :
    toBool (LExpr.denote tc op fv vt bv (.quant m .exist name (some tInt) tr body) tBool h)
      = propB (∃ v : Int, toBool (LExpr.denote tc op fv vt (.cons (ofInt v) bv) body tBool hb) = true) := by
  rw [eq_propB, denote_exists_int hb h]

theorem denote_forall_sort_propB {name : String} {tr body : Expression.Expr} {qty : LMonoTy}
    (hq : qty ≠ tInt) (hb : LExpr.HasTypeA (T := CoreLParams) (qty :: Δ) body tBool)
    (h : LExpr.HasTypeA Δ (.quant m .all name (some qty) tr body) tBool) :
    toBool (LExpr.denote tc op fv vt bv (.quant m .all name (some qty) tr body) tBool h)
      = propB (∀ v : TyDenote tc vt qty,
          toBool (LExpr.denote tc op fv vt (.cons v bv) body tBool hb) = true) := by
  rw [eq_propB, denote_forall_sort hq hb h]

theorem denote_exists_sort_propB {name : String} {tr body : Expression.Expr} {qty : LMonoTy}
    (hq : qty ≠ tInt) (hb : LExpr.HasTypeA (T := CoreLParams) (qty :: Δ) body tBool)
    (h : LExpr.HasTypeA Δ (.quant m .exist name (some qty) tr body) tBool) :
    toBool (LExpr.denote tc op fv vt bv (.quant m .exist name (some qty) tr body) tBool h)
      = propB (∃ v : TyDenote tc vt qty,
          toBool (LExpr.denote tc op fv vt (.cons v bv) body tBool hb) = true) := by
  rw [eq_propB, denote_exists_sort hq hb h]

/-! ### A function applied to its argument -/

/-- `(fun x => body)(e)`: the body, read with the variable bound to the value of the argument. -/
theorem denote_beta {name : String} {a c : LMonoTy} {body e : Expression.Expr}
    (he : LExpr.HasTypeA Δ e a) (hb : LExpr.HasTypeA (T := CoreLParams) (a :: Δ) body c)
    (h : LExpr.HasTypeA Δ (.app m (.abs m' name (some a) body) e) c) :
    LExpr.denote tc op fv vt bv (.app m (.abs m' name (some a) body) e) c h
      = LExpr.denote tc op fv vt (.cons (LExpr.denote tc op fv vt bv e a he) bv) body c hb := by
  have habs : LExpr.HasTypeA Δ (.abs m' name (some a) body) (.arrow a c) := .abs hb
  rw [Lambda.denote_app bv habs he h, Lambda.denote_abs bv hb habs]

end Opaque

/-! ## From evaluation to denotation

`Lambda.LExpr.denoteEval` first asks that the store bind every free variable to a value of the
model, annotates each occurrence with the sort of that value, and type checks. `BoundIn` is the
first condition together with the fact that the annotation changes nothing, one variable
occurrence at a time, so that it is proved by walking the condition. -/

/-- Every free variable of `e` is bound in `σ` to a value of the model `tc` whose sort is the
annotation the variable carries. A structure, so that a rule for one node never applies to
another by unfolding. -/
structure BoundIn (σ : CoreStore) (tc : TyConstrInterp) (e : Expression.Expr) : Prop where
  bound : ∀ x ty, (x, ty) ∈ e.freeVars → ∃ v, σ x = some v ∧ v.tc = tc ∧ ty = some v.sort.toMonoTy

namespace BoundIn

variable {σ : CoreStore} {tc : TyConstrInterp} {m : ExpressionMetadata}

theorem const {c : LConst} : BoundIn σ tc (.const m c) :=
  ⟨fun x ty hx => by simp at hx⟩

theorem op {o : CoreIdent} {ty : Option LMonoTy} : BoundIn σ tc (.op m o ty) :=
  ⟨fun x ty' hx => by simp at hx⟩

theorem bvar {i : Nat} : BoundIn σ tc (.bvar m i) :=
  ⟨fun x ty hx => by simp at hx⟩

theorem fvar {x : CoreIdent} {ty : Option LMonoTy} {v : Expression.Val} (hx : σ x = some v)
    (htc : v.tc = tc) (hty : ty = some v.sort.toMonoTy) : BoundIn σ tc (.read m x ty) := by
  refine ⟨fun y ty' hy => ?_⟩
  simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hy
  obtain ⟨rfl, rfl⟩ := hy
  exact ⟨v, hx, htc, hty⟩

/-- An integer variable bound to an integer of the factory. -/
theorem var_int {F : Expression.Factory} {x : CoreIdent} {a : Int}
    (hx : σ x = some (Eval.intVal F a)) :
    BoundIn σ F.model.tcInterp (.read m x (some tInt)) :=
  fvar hx rfl rfl

/-- A Boolean variable bound to a Boolean of the factory. -/
theorem var_bool {F : Expression.Factory} {x : CoreIdent} {p : Bool}
    (hx : σ x = some (Eval.boolVal F p)) :
    BoundIn σ F.model.tcInterp (.read m x (some tBool)) :=
  fvar hx rfl rfl

/-- A variable bound to a value of its type in the model of the factory. -/
theorem var_sort {F : Expression.Factory} {x : CoreIdent} {T : LMonoTy}
    {a : TyDenote F.model.tcInterp F.tyVarVal T} (hx : σ x = some (Eval.sortVal F T a))
    (hT : (T.substTyVars F.tyVarVal).toMonoTy = T) :
    BoundIn σ F.model.tcInterp (.read m x (some T)) :=
  fvar hx rfl (by rw [hT])

theorem app {f a : Expression.Expr} (hf : BoundIn σ tc f) (ha : BoundIn σ tc a) :
    BoundIn σ tc (.app m f a) := by
  refine ⟨fun x ty hx => ?_⟩
  simp only [LExpr.freeVars, List.mem_append] at hx
  exact hx.elim (hf.bound x ty) (ha.bound x ty)

theorem eq {a b : Expression.Expr} (ha : BoundIn σ tc a) (hb : BoundIn σ tc b) :
    BoundIn σ tc (.eq m a b) := by
  refine ⟨fun x ty hx => ?_⟩
  simp only [LExpr.freeVars, List.mem_append] at hx
  exact hx.elim (ha.bound x ty) (hb.bound x ty)

theorem ite {c t e : Expression.Expr} (hc : BoundIn σ tc c) (ht : BoundIn σ tc t)
    (he : BoundIn σ tc e) : BoundIn σ tc (.ite m c t e) := by
  refine ⟨fun x ty hx => ?_⟩
  simp only [LExpr.freeVars, List.mem_append] at hx
  exact hx.elim (fun h => h.elim (hc.bound x ty) (ht.bound x ty)) (he.bound x ty)

theorem abs {name : String} {ty : Option LMonoTy} {e : Expression.Expr} (he : BoundIn σ tc e) :
    BoundIn σ tc (.abs m name ty e) := by
  refine ⟨fun x ty' hx => ?_⟩
  simp only [LExpr.freeVars] at hx
  exact he.bound x ty' hx

theorem quant {k : QuantifierKind} {name : String} {ty : Option LMonoTy}
    {tr e : Expression.Expr} (htr : BoundIn σ tc tr) (he : BoundIn σ tc e) :
    BoundIn σ tc (.quant m k name ty tr e) := by
  refine ⟨fun x ty' hx => ?_⟩
  simp only [LExpr.freeVars, List.mem_append] at hx
  exact hx.elim (htr.bound x ty') (he.bound x ty')

end BoundIn

/-- **From evaluation to denotation.** A condition whose free variables the store binds, at
their annotations, evaluates to the Boolean it denotes. -/
theorem evalBool_eq_denote {F : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    {b : Bool} (hb : BoundIn σ F.model.tcInterp e) (hty : LExpr.HasTypeA [] e tBool) :
    (LExpr.denoteEval F σ e = some (Eval.boolVal F b)) =
      (toBool (letI := F.model.allInhabited
        LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
          F.tyVarVal .nil e tBool hty) = b) := by
  have hd : ValStore.Defines σ F.model.tcInterp e := by
    intro x hx
    rw [getVars_eq_freeVars_idents] at hx
    obtain ⟨⟨x', ty⟩, hmem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, htc, -⟩ := hb.bound x' ty hmem
    exact ⟨v, hv, htc⟩
  have hann : LExpr.annotateFvars (ValStore.ann (T := CoreLParams) σ) e = e :=
    LExpr.annotateFvars_eq_self e (fun x ty hx => by
      obtain ⟨v, hv, -, hty⟩ := hb.bound x ty hx
      exact ⟨_, hty, by simp [ValStore.ann, hv]⟩)
  apply propext
  rw [LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)]
  have key : ∀ (e' : Expression.Expr) (he : e' = e) (h : LExpr.HasTypeA [] e' .bool),
      (letI := F.model.allInhabited
       LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
         F.tyVarVal .nil e' .bool h) =
      (letI := F.model.allInhabited
       LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
         F.tyVarVal .nil e .bool hty) := by
    intro e' he h; subst he; rfl
  constructor
  · rintro ⟨-, h, hv⟩
    rw [key _ hann h] at hv
    exact hv
  · intro hv
    have hty' : LExpr.HasTypeA [] (LExpr.annotateFvars (ValStore.ann (T := CoreLParams) σ) e) .bool := by
      rw [hann]; exact hty
    exact ⟨hd, hty', by rw [key _ hann hty']; exact hv⟩

/-- `evalBool_eq_denote` for a condition that holds, as the rules state it. -/
theorem eval_tt_eq_denote {F : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    (hb : BoundIn σ F.model.tcInterp e) (hty : LExpr.HasTypeA [] e tBool) :
    (Core.Expression.eval F σ e = some (Imperative.HasBool.ttVal F)) =
      (toBool (letI := F.model.allInhabited
        LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
          F.tyVarVal .nil e tBool hty) = true) :=
  evalBool_eq_denote hb hty

/-- `evalBool_eq_denote` for a condition that fails: the guard of an `else` branch or of a
loop's exit. -/
theorem eval_ff_eq_denote {F : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    (hb : BoundIn σ F.model.tcInterp e) (hty : LExpr.HasTypeA [] e tBool) :
    (Core.Expression.eval F σ e = some (Imperative.HasBool.ffVal F)) =
      (toBool (letI := F.model.allInhabited
        LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
          F.tyVarVal .nil e tBool hty) = false) :=
  evalBool_eq_denote hb hty

/-- **From evaluation to denotation, at any type.** An expression whose free variables the
store binds, at their annotations, evaluates to the value it denotes. -/
theorem eval_eq_denote {F : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    {T : LMonoTy} {v : Expression.Val} (hb : BoundIn σ F.model.tcInterp e)
    (hty : LExpr.HasTypeA [] e T) (hg : T.IsGround) :
    (Core.Expression.eval F σ e = some v) =
      (v = Eval.sortVal F T (letI := F.model.allInhabited
        LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
          F.tyVarVal .nil e T hty)) := by
  have hd : ValStore.Defines σ F.model.tcInterp e := by
    intro x hx
    rw [getVars_eq_freeVars_idents] at hx
    obtain ⟨⟨x', ty⟩, hmem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, hw, htc, -⟩ := hb.bound x' ty hmem
    exact ⟨w, hw, htc⟩
  have hann : LExpr.annotateFvars (ValStore.ann (T := CoreLParams) σ) e = e :=
    LExpr.annotateFvars_eq_self e (fun x ty hx => by
      obtain ⟨w, hw, -, hty⟩ := hb.bound x ty hx
      exact ⟨_, hty, by simp [ValStore.ann, hw]⟩)
  have key : ∀ (e' : Expression.Expr) (he : e' = e) (h : LExpr.HasTypeA [] e' T),
      (letI := F.model.allInhabited
       LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
         F.tyVarVal .nil e' T h) =
      (letI := F.model.allInhabited
       LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
         F.tyVarVal .nil e T hty) := by
    intro e' he h; subst he; rfl
  have hty' : LExpr.HasTypeA [] (LExpr.annotateFvars (ValStore.ann (T := CoreLParams) σ) e) T := by
    rw [hann]; exact hty
  have hev : Core.Expression.eval F σ e = some (Eval.sortVal F T (letI := F.model.allInhabited
      LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
        F.tyVarVal .nil e T hty)) := by
    show LExpr.denoteEval F σ e = _
    rw [LExpr.denoteEval_of_hasTypeA (T := CoreLParams) hd hty' hg]
    rw [LExpr.denoteEvalResult_core (T := CoreLParams), key _ hann hty']
  rw [hev]
  exact propext ⟨fun h => (Option.some.inj h).symm, fun h => by rw [h]⟩

/-- `eval_eq_denote` at `int`: the value is an integer of the factory. -/
theorem eval_eq_denote_int {F : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    {v : Expression.Val} (hb : BoundIn σ F.model.tcInterp e) (hty : LExpr.HasTypeA [] e tInt) :
    (Core.Expression.eval F σ e = some v) =
      (v = Eval.intVal F (toInt (letI := F.model.allInhabited
        LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
          F.tyVarVal .nil e tInt hty))) :=
  eval_eq_denote hb hty rfl

/-- `eval_eq_denote` at `bool`: the value is a Boolean of the factory. -/
theorem eval_eq_denote_bool {F : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    {v : Expression.Val} (hb : BoundIn σ F.model.tcInterp e) (hty : LExpr.HasTypeA [] e tBool) :
    (Core.Expression.eval F σ e = some v) =
      (v = Eval.boolVal F (toBool (letI := F.model.allInhabited
        LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp (ValStore.fvarVal (T := CoreLParams) F.model.tcInterp σ)
          F.tyVarVal .nil e tBool hty))) :=
  eval_eq_denote hb hty rfl

/-! ## A declared function is its body -/

/-- A valuation of the free variables for the body of a function, whose free variables are its
parameters: every other variable is read as a default value. -/
@[expose] noncomputable def closedVal (F : Expression.Factory) :
    FreeVarVal CoreLParams F.model.tcInterp :=
  fun _ s => @default _ (@SortDenote.instInhabited F.model.tcInterp F.model.allInhabited s)

section Functions

variable {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal}
variable {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} {m : ExpressionMetadata}

/-- A parameter in the valuation of a function body: the first one. -/
theorem denote_param_self {x : CoreIdent} {T : LMonoTy} {rest : List (CoreIdent × LSort)}
    {v : TyDenote tc vt T} {vs : HList (SortDenote tc) (rest.map Prod.snd)}
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.read m x (some T)) T) :
    LExpr.denote (T := CoreLParams) tc op (IdentInterp.withArgs fv ((x, T.substTyVars vt) :: rest) (.cons v vs)) vt bv
      (.read m x (some T)) T h = v := by
  rw [Lambda.denote_fvar]
  exact IdentInterp.withArgs_cons_self fv x _ rest v vs

/-- A parameter in the valuation of a function body: one after the first. -/
theorem denote_param_next {x y : CoreIdent} {T : LMonoTy} {s : LSort}
    {rest : List (CoreIdent × LSort)} {v : SortDenote tc s}
    {vs : HList (SortDenote tc) (rest.map Prod.snd)} (hne : x ≠ y)
    (h : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) Δ (.read m x (some T)) T) :
    LExpr.denote (T := CoreLParams) tc op (IdentInterp.withArgs fv ((y, s) :: rest) (.cons v vs)) vt bv
        (.read m x (some T)) T h
      = LExpr.denote (T := CoreLParams) tc op (IdentInterp.withArgs fv rest vs) vt bv (.read m x (some T)) T h := by
  rw [Lambda.denote_fvar, Lambda.denote_fvar]
  exact IdentInterp.withArgs_cons_of_ne fv _ rest v vs hne

end Functions

/-- A declared constant is its body, in every model of a factory that resolves its name to it. -/
theorem op_eq_body0 {F : Expression.Factory} {name : String} {c : LMonoTy}
    {fn : LFunc CoreLParams} {body : Expression.Expr}
    (hlookup : F.factory[name]? = some fn)
    (hname : fn.name = ⟨name, ()⟩) (hin : fn.inputs = []) (hout : fn.output = c)
    (hbody : fn.body = some body) (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) [] body c)
    (fv : FreeVarVal CoreLParams F.model.tcInterp) :
    F.model.opInterp name (c.substTyVars F.tyVarVal)
      = LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp
          (IdentInterp.withArgs fv [] .nil) F.tyVarVal .nil body c hty := by
  have h := HoareLift.opInterp_of_body F.model hlookup hbody
  rcases fn with ⟨⟨fname, _, _, _, inputs, output, fbody, _, _, _, _, _⟩, _⟩
  dsimp only at hname hin hout
  subst hname hin hout
  exact h F.tyVarVal fv hty .nil

/-- A declared function of one parameter is its body. -/
theorem op_eq_body1 {F : Expression.Factory} {name : String} {x : CoreIdent} {a c : LMonoTy}
    {fn : LFunc CoreLParams} {body : Expression.Expr}
    (hlookup : F.factory[name]? = some fn)
    (hname : fn.name = ⟨name, ()⟩) (hin : fn.inputs = [(x, a)]) (hout : fn.output = c)
    (hbody : fn.body = some body) (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) [] body c)
    (fv : FreeVarVal CoreLParams F.model.tcInterp)
    (v : TyDenote F.model.tcInterp F.tyVarVal a) :
    (F.model.opInterp name ((tArrow a c).substTyVars F.tyVarVal)
        : TyDenote F.model.tcInterp F.tyVarVal a → TyDenote F.model.tcInterp F.tyVarVal c) v
      = LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp
          (IdentInterp.withArgs fv [(x, a.substTyVars F.tyVarVal)] (.cons v .nil))
          F.tyVarVal .nil body c hty := by
  have h := HoareLift.opInterp_of_body F.model hlookup hbody
  rcases fn with ⟨⟨fname, _, _, _, inputs, output, fbody, _, _, _, _, _⟩, _⟩
  dsimp only at hname hin hout
  subst hname hin hout
  exact h F.tyVarVal fv hty (.cons v .nil)

/-- A declared function of two parameters is its body. -/
theorem op_eq_body2 {F : Expression.Factory} {name : String} {x y : CoreIdent} {a b c : LMonoTy}
    {fn : LFunc CoreLParams} {body : Expression.Expr}
    (hlookup : F.factory[name]? = some fn)
    (hname : fn.name = ⟨name, ()⟩) (hin : fn.inputs = [(x, a), (y, b)]) (hout : fn.output = c)
    (hbody : fn.body = some body) (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) [] body c)
    (fv : FreeVarVal CoreLParams F.model.tcInterp)
    (v : TyDenote F.model.tcInterp F.tyVarVal a) (w : TyDenote F.model.tcInterp F.tyVarVal b) :
    (F.model.opInterp name ((tArrow a (tArrow b c)).substTyVars F.tyVarVal)
        : TyDenote F.model.tcInterp F.tyVarVal a → TyDenote F.model.tcInterp F.tyVarVal b →
          TyDenote F.model.tcInterp F.tyVarVal c) v w
      = LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp
          (IdentInterp.withArgs fv [(x, a.substTyVars F.tyVarVal), (y, b.substTyVars F.tyVarVal)]
            (.cons v (.cons w .nil)))
          F.tyVarVal .nil body c hty := by
  have h := HoareLift.opInterp_of_body F.model hlookup hbody
  rcases fn with ⟨⟨fname, _, _, _, inputs, output, fbody, _, _, _, _, _⟩, _⟩
  dsimp only at hname hin hout
  subst hname hin hout
  exact h F.tyVarVal fv hty (.cons v (.cons w .nil))

/-! ### At `bool` and at `int`

The same equations in the form the reading lemmas rewrite: a Boolean function holds exactly when
its body does, and an integer function has the integer value of its body. -/

section Typed

variable {F : Expression.Factory} {name : String} {x y : CoreIdent} {a b : LMonoTy}
variable {fn : LFunc CoreLParams} {body : Expression.Expr}

theorem op_iff_body0 (hlookup : F.factory[name]? = some fn)
    (hname : fn.name = ⟨name, ()⟩) (hin : fn.inputs = []) (hout : fn.output = tBool)
    (hbody : fn.body = some body) (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) [] body tBool)
    (fv : FreeVarVal CoreLParams F.model.tcInterp) :
    toBool (F.model.opInterp name ((tBool).substTyVars F.tyVarVal)) = true
      ↔ toBool (LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp
          (IdentInterp.withArgs fv [] .nil) F.tyVarVal .nil body tBool hty) = true :=
  iff_of_eq (congrArg (fun r => toBool r = true) (op_eq_body0 hlookup hname hin hout hbody hty fv))

theorem op_iff_body1 (hlookup : F.factory[name]? = some fn)
    (hname : fn.name = ⟨name, ()⟩) (hin : fn.inputs = [(x, a)]) (hout : fn.output = tBool)
    (hbody : fn.body = some body) (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) [] body tBool)
    (fv : FreeVarVal CoreLParams F.model.tcInterp)
    (v : TyDenote F.model.tcInterp F.tyVarVal a) :
    toBool ((F.model.opInterp name ((tArrow a tBool).substTyVars F.tyVarVal)
        : TyDenote F.model.tcInterp F.tyVarVal a → TyDenote F.model.tcInterp F.tyVarVal tBool) v)
        = true
      ↔ toBool (LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp
          (IdentInterp.withArgs fv [(x, a.substTyVars F.tyVarVal)] (.cons v .nil))
          F.tyVarVal .nil body tBool hty) = true :=
  iff_of_eq (congrArg (fun r => toBool r = true)
    (op_eq_body1 hlookup hname hin hout hbody hty fv v))

theorem op_iff_body2 (hlookup : F.factory[name]? = some fn)
    (hname : fn.name = ⟨name, ()⟩) (hin : fn.inputs = [(x, a), (y, b)]) (hout : fn.output = tBool)
    (hbody : fn.body = some body) (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) [] body tBool)
    (fv : FreeVarVal CoreLParams F.model.tcInterp)
    (v : TyDenote F.model.tcInterp F.tyVarVal a) (w : TyDenote F.model.tcInterp F.tyVarVal b) :
    toBool ((F.model.opInterp name ((tArrow a (tArrow b tBool)).substTyVars F.tyVarVal)
        : TyDenote F.model.tcInterp F.tyVarVal a → TyDenote F.model.tcInterp F.tyVarVal b →
          TyDenote F.model.tcInterp F.tyVarVal tBool) v w) = true
      ↔ toBool (LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp
          (IdentInterp.withArgs fv [(x, a.substTyVars F.tyVarVal), (y, b.substTyVars F.tyVarVal)]
            (.cons v (.cons w .nil)))
          F.tyVarVal .nil body tBool hty) = true :=
  iff_of_eq (congrArg (fun r => toBool r = true)
    (op_eq_body2 hlookup hname hin hout hbody hty fv v w))

theorem op_int_body0 (hlookup : F.factory[name]? = some fn)
    (hname : fn.name = ⟨name, ()⟩) (hin : fn.inputs = []) (hout : fn.output = tInt)
    (hbody : fn.body = some body) (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) [] body tInt)
    (fv : FreeVarVal CoreLParams F.model.tcInterp) :
    toInt (F.model.opInterp name ((tInt).substTyVars F.tyVarVal))
      = toInt (LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp
          (IdentInterp.withArgs fv [] .nil) F.tyVarVal .nil body tInt hty) :=
  congrArg toInt (op_eq_body0 hlookup hname hin hout hbody hty fv)

theorem op_int_body1 (hlookup : F.factory[name]? = some fn)
    (hname : fn.name = ⟨name, ()⟩) (hin : fn.inputs = [(x, a)]) (hout : fn.output = tInt)
    (hbody : fn.body = some body) (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) [] body tInt)
    (fv : FreeVarVal CoreLParams F.model.tcInterp)
    (v : TyDenote F.model.tcInterp F.tyVarVal a) :
    toInt ((F.model.opInterp name ((tArrow a tInt).substTyVars F.tyVarVal)
        : TyDenote F.model.tcInterp F.tyVarVal a → TyDenote F.model.tcInterp F.tyVarVal tInt) v)
      = toInt (LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp
          (IdentInterp.withArgs fv [(x, a.substTyVars F.tyVarVal)] (.cons v .nil))
          F.tyVarVal .nil body tInt hty) :=
  congrArg toInt (op_eq_body1 hlookup hname hin hout hbody hty fv v)

theorem op_int_body2 (hlookup : F.factory[name]? = some fn)
    (hname : fn.name = ⟨name, ()⟩) (hin : fn.inputs = [(x, a), (y, b)]) (hout : fn.output = tInt)
    (hbody : fn.body = some body) (hty : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) [] body tInt)
    (fv : FreeVarVal CoreLParams F.model.tcInterp)
    (v : TyDenote F.model.tcInterp F.tyVarVal a) (w : TyDenote F.model.tcInterp F.tyVarVal b) :
    toInt ((F.model.opInterp name ((tArrow a (tArrow b tInt)).substTyVars F.tyVarVal)
        : TyDenote F.model.tcInterp F.tyVarVal a → TyDenote F.model.tcInterp F.tyVarVal b →
          TyDenote F.model.tcInterp F.tyVarVal tInt) v w)
      = toInt (LExpr.denote (T := CoreLParams) F.model.tcInterp F.model.opInterp
          (IdentInterp.withArgs fv [(x, a.substTyVars F.tyVarVal), (y, b.substTyVars F.tyVarVal)]
            (.cons v (.cons w .nil)))
          F.tyVarVal .nil body tInt hty) :=
  congrArg toInt (op_eq_body2 hlookup hname hin hout hbody hty fv v w)

end Typed

/-! ## Sequences -/

/-- The length of a sequence is not negative, in the model of a runtime factory over
`Core.Factory`. -/
theorem seqLength_nonneg {F : Expression.Factory} (hfac : Eval.OverCore F.factory) {A : LMonoTy}
    (s : TyDenote F.model.tcInterp F.tyVarVal (.tcons "Sequence" [A])) :
    0 ≤ toInt ((F.model.opInterp "Sequence.length"
        ((tArrow (.tcons "Sequence" [A]) tInt).substTyVars F.tyVarVal)
        : TyDenote F.model.tcInterp F.tyVarVal (.tcons "Sequence" [A]) →
          TyDenote F.model.tcInterp F.tyVarVal tInt) s) :=
  Core.seqLength_nonneg F.model (hfac _ _ Core.coreFactory_seqLength)
    (hfac _ _ Core.coreFactory_intGe) (A.substTyVars F.tyVarVal) s

end Strata.Hoare.Denote

end -- public section
