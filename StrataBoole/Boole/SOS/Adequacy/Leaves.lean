/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Adequacy.Correspondence
public import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
import Strata.DL.Util.SmtStrProps
import all StrataBoole.Boole.Expressions
import all StrataBoole.Boole.State
import all StrataBoole.Boole.SOS.Language
import all StrataBoole.Boole.SOS.Adequacy.Correspondence

/-! # Expression agreement at the leaves

`ExpressionAgreement` for the expressions without a subexpression: a literal and a variable.
Each proof has the same three steps, which the other cases can follow:

1. say what the Boole evaluator gives (`evalExpr_literal`, `evalExpr_variable`);
2. say what Core's evaluator gives, by the lemmas of
   `Strata.Languages.Core.FactoryOpsEvalProps` (`Core.eval_intConst`, `Core.eval_fvar`);
3. relate the two values by `ValuesRelated`, which is injective (`toCoreValue_inj`).

The Core expression is the one `toCoreExpr` gives, with any metadata and any type annotation,
so the lemmas apply to the checked program as they are. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open Strata.Boole.AST

variable {context : ExecutionContext} {runtime : CoreRuntime} {state : State}
  {store : Core.CoreStore}

/-! ## What the Boole evaluator gives

The evaluator checks the value of each node against the node's type annotation
(`Expression.annotated`). Core's evaluator makes no such check, so the two agree only where the
annotation fits. -/

/-- The annotation of a node, if it has one, is the sort `sort`. -/
def AnnotationFits (type? : Option TypeExpr) (sort : ValueType) : Prop :=
  ∀ type, type? = some type → interpretType type = some sort

theorem annotated_ok_iff {type? : Option TypeExpr} {eval : Semantics.Expression} {value : Value} :
    Expression.annotated type? eval state = .ok value ↔
      eval state = .ok value ∧ AnnotationFits type? value.sort := by
  cases type? with
  | none => simp [Expression.annotated, AnnotationFits]
  | some type =>
    simp only [Expression.annotated, AnnotationFits, Option.some.injEq, forall_eq']
    cases heval : eval state with
    | error e => simp [bind, Except.bind]
    | ok v =>
      cases hsort : interpretType type with
      | none => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | some sort =>
        by_cases h : v.sort = sort
        · simp only [bind, Except.bind, h, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
            Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨rfl, h.symm⟩
          · exact fun h' => h'.1
        · simp only [bind, Except.bind, h, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
            reduceCtorEq, Except.ok.injEq, Option.some.injEq, false_iff, not_and]
          rintro rfl h'
          exact h h'.symm

theorem evalExpr_literal {lit : Literal} {info : ExprInfo} {value : Value} :
    EvalExpr state (.literal lit info) value context.functions ↔
      value = lit.toValue ∧ AnnotationFits info.type? value.sort := by
  simp only [EvalExpr, expressionMeaningWith, expressionMeaningIn, List.isEmpty_nil, ↓reduceIte,
    annotated_ok_iff, Expression.constant, Except.ok.injEq, Expr.type?, Expr.info]
  exact and_congr_left fun _ => eq_comm

theorem evalExpr_variable {ref : Variable} {info : ExprInfo} {value : Value} :
    EvalExpr state (.variable ref info) value context.functions ↔
      state.lookup ref = some value ∧ AnnotationFits info.type? value.sort := by
  simp only [EvalExpr, expressionMeaningWith, expressionMeaningIn, List.isEmpty_nil, ↓reduceIte,
    annotated_ok_iff, Expression.read, Expr.type?, Expr.info]
  cases state.lookup ref <;> simp

/-! ## Values -/

/-- A Core value that stands for a Boole value is a value of the runtime's model. -/
theorem toCoreValue_tc {value : Value} {coreValue : Lambda.SemValue}
    (h : toCoreValue runtime value = some coreValue) :
    coreValue.tc = runtime.model.tcInterp := by
  obtain ⟨sort, data⟩ := value
  cases sort <;> simp only [toCoreValue, Option.some.injEq, reduceCtorEq] at h
  all_goals first
    | (subst h; rfl)
    | (cases hs : SmtStr.ofString? data <;> rw [hs] at h
       · change none = some _ at h
         cases h
       · change some _ = some _ at h
         cases h
         rfl)

/-- The Boole value an integer of Core stands for. -/
theorem toCoreValue_eq_ofInt {value : Value} {n : Int}
    (h : toCoreValue runtime value = some (.ofInt runtime.model.tcInterp n)) :
    value = .int n := by
  obtain ⟨sort, data⟩ := value
  cases sort <;> simp only [toCoreValue, Option.some.injEq, reduceCtorEq] at h
  all_goals first
    | (cases h; rfl)
    | exact absurd (congrArg Lambda.SemValue.sort h) (by simp [Lambda.SemValue.ofInt,
        Lambda.SemValue.ofBool, Lambda.SemValue.ofBitVec])
    | (cases hs : SmtStr.ofString? data <;> rw [hs] at h
       · change none = some _ at h
         cases h
       · change some _ = some _ at h
         exact absurd (congrArg Lambda.SemValue.sort (Option.some.inj h))
           (by simp [Lambda.SemValue.ofInt]))

theorem toCoreValue_eq_ofBool {value : Value} {b : Bool}
    (h : toCoreValue runtime value = some (.ofBool runtime.model.tcInterp b)) :
    value = .bool b := by
  obtain ⟨sort, data⟩ := value
  cases sort <;> simp only [toCoreValue, Option.some.injEq, reduceCtorEq] at h
  all_goals first
    | (cases h; rfl)
    | exact absurd (congrArg Lambda.SemValue.sort h) (by simp [Lambda.SemValue.ofInt,
        Lambda.SemValue.ofBool, Lambda.SemValue.ofBitVec])
    | (cases hs : SmtStr.ofString? data <;> rw [hs] at h
       · change none = some _ at h
         cases h
       · change some _ = some _ at h
         exact absurd (congrArg Lambda.SemValue.sort (Option.some.inj h))
           (by simp [Lambda.SemValue.ofBool]))

/-! ## Agreement -/

/-- An integer literal, against the constant `toCoreExpr` gives for it. -/
theorem ExpressionAgreement.intLiteral {n : Int} {info : ExprInfo}
    {m : Core.ExpressionMetadata} (fits : AnnotationFits info.type? .int) :
    ExpressionAgreement context runtime state (.literal (.int n) info) store (.intConst m n) := by
  intro value
  rw [evalExpr_literal]
  constructor
  · rintro ⟨rfl, -⟩
    exact ⟨_, rfl, Core.eval_intConst runtime store n⟩
  · rintro ⟨coreValue, related, eval⟩
    rw [Core.eval_intConst] at eval
    cases eval
    obtain rfl := toCoreValue_eq_ofInt related
    exact ⟨rfl, fits⟩

/-- A Boolean literal. -/
theorem ExpressionAgreement.boolLiteral {b : Bool} {info : ExprInfo}
    {m : Core.ExpressionMetadata} (fits : AnnotationFits info.type? .bool) :
    ExpressionAgreement context runtime state (.literal (.bool b) info) store (.boolConst m b) := by
  intro value
  rw [evalExpr_literal]
  constructor
  · rintro ⟨rfl, -⟩
    exact ⟨_, rfl, Core.eval_boolConst runtime store b⟩
  · rintro ⟨coreValue, related, eval⟩
    rw [Core.eval_boolConst] at eval
    cases eval
    obtain rfl := toCoreValue_eq_ofBool related
    exact ⟨rfl, fits⟩

/-- The name of the slot a variable reads. -/
def slotName : Variable → String
  | .global name | .local name => name

/-- A slot a variable reads is one of the state's slots. -/
theorem mem_of_lookup {ref : Variable} {value : Value} (h : state.lookup ref = some value) :
    (slotName ref, value) ∈ state.locals ++ state.globals := by
  have mem : ∀ {slots : Semantics.Store} {name : String},
      slots.lookup name = some value → (name, value) ∈ slots := by
    intro slots name h
    obtain ⟨⟨key, stored⟩, hmem, hv⟩ := List.exists_of_findSome?_eq_some h
    by_cases hk : key == name
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hv
      rw [← hv, ← beq_iff_eq.mp hk]
      exact hmem
    · simp [hk] at hv
  cases ref with
  | global name => exact List.mem_append_right _ (mem h)
  | «local» name => exact List.mem_append_left _ (mem h)

/-- A variable that holds an integer, against the free variable of its name. The stores are
related, so Core's slot holds the same integer. The hypothesis `defined` is needed: Core's store
may have slots that the Boole state lacks. -/
theorem ExpressionAgreement.intVariable {ref : Variable} {info : ExprInfo} {n : Int}
    {m : Core.ExpressionMetadata} {ty : Option Lambda.LMonoTy}
    (related : StoresRelated runtime state store)
    (defined : state.lookup ref = some (.int n))
    (fits : AnnotationFits info.type? .int) :
    ExpressionAgreement context runtime state (.variable ref info) store
      (.fvar m ⟨slotName ref, ()⟩ ty) := by
  obtain ⟨coreStored, relStored, slot⟩ := related.1 _ _ (mem_of_lookup defined)
  obtain rfl : Lambda.SemValue.ofInt runtime.model.tcInterp n = coreStored :=
    Option.some.inj relStored
  have eval := Core.eval_fvar_int runtime (m := m) (ty := ty) slot
  intro value
  rw [evalExpr_variable, defined]
  constructor
  · rintro ⟨h, -⟩
    obtain rfl := Option.some.inj h
    exact ⟨_, rfl, eval⟩
  · rintro ⟨coreValue, relValue, evalValue⟩
    obtain rfl := Option.some.inj (eval.symm.trans evalValue)
    obtain rfl := toCoreValue_eq_ofInt relValue
    exact ⟨rfl, fits⟩

end Strata.Boole.SOS
