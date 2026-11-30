/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.IntEvalProps
public import Strata.Languages.Core.ProgramProps
public import Strata.DL.Lambda.DatatypeFactoryWFProps
public import StrataBoole.HoareLogic.HoareLift
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.LExprDenoteEval
import all Strata.DL.Lambda.LExprWF

/-! # Evaluating Core expressions over a store of values

Statements evaluate their expressions with `Core.Expression.eval`, which is denotational
(`Lambda.LExpr.denoteEval`): an expression evaluates to what it denotes in the model the runtime
factory carries. A verification condition therefore reads `eval ρ.factory ρ.store e = some v`
for the guard or right-hand side `e`, with the store known slot by slot:
`ρ.store x = some (intVal ρ.factory a)`. The lemmas here compute such evaluations: a variable
yields its stored value, a literal its value, and a built-in operator on sub-expressions that
evaluate to integers or Booleans yields the integer or Boolean of the Lean operation.

Each operator lemma is Strata's `Core.eval_app2_op`, or its unary counterpart `eval_app1_op`
here, at the operator's interpretation in the model, which is the Lean operation whenever the
runtime factory is over `Core.Factory` (`OverCore`, `*_opInterp_of_lookup`). The lemmas are stated for any
source location on every node and with the types spelled as the lowering writes them
(`tcons "int" []`), so that `simp` matches a reflected program without unfolding anything.

Division and remainder are interpreted only at a non-zero divisor, which is the guard of their
factory entries. -/

public section

namespace Strata.Hoare.Eval

open _root_.Core _root_.Lambda

local notation "tInt" => LMonoTy.tcons "int" []
local notation "tBool" => LMonoTy.tcons "bool" []
local notation "tArrow" a:max b:max => LMonoTy.tcons "arrow" [a, b]

/-! ## Values -/

/-- The integer `a` as a value of the runtime factory `f`. -/
abbrev intVal (f : Expression.Factory) (a : Int) : Expression.Val :=
  SemValue.ofInt f.model.tcInterp a

/-- The Boolean `p` as a value of the runtime factory `f`. -/
abbrev boolVal (f : Expression.Factory) (p : Bool) : Expression.Val :=
  SemValue.ofBool f.model.tcInterp p

/-- A value of the type `T` in the model of the runtime factory `f`, as a value of `f`: the
form a variable of a type other than `int` and `bool` holds. -/
abbrev sortVal (f : Expression.Factory) (T : LMonoTy)
    (a : TyDenote f.model.tcInterp f.tyVarVal T) : Expression.Val :=
  ⟨f.model.tcInterp, T.substTyVars f.tyVarVal, a⟩

/-- A value of the factory `f` whose sort is that of the type `T` is a value of `T` in the
model of `f`. -/
theorem value_sort {f : Expression.Factory} {v : Expression.Val} {T : LMonoTy}
    (hv : v.tc = f.model.tcInterp) (hs : v.sort.toMonoTy = T) :
    ∃ a : TyDenote f.model.tcInterp f.tyVarVal T, v = sortVal f T a := by
  obtain ⟨tc, s, val⟩ := v
  obtain rfl : tc = f.model.tcInterp := hv
  obtain rfl : s.toMonoTy = T := hs
  have hsort : s.toMonoTy.substTyVars f.tyVarVal = s := LSort.toMonoTy_substTyVars _ s
  unfold sortVal TyDenote
  generalize s.toMonoTy.substTyVars f.tyVarVal = s' at hsort ⊢
  subst hsort
  exact ⟨val, rfl⟩

/-- A value whose sort is `bool` is a Boolean. -/
theorem exists_ofBool {v : SemValue} (hs : v.sort.toMonoTy = tBool) :
    ∃ p, v = SemValue.ofBool v.tc p := by
  obtain ⟨tc, s, val⟩ := v
  obtain rfl : s = .bool := LSort.toMonoTy_injective (t := .bool) hs
  exact ⟨val, rfl⟩

/-- A value of the factory `f` whose sort is `int` is an integer of `f`. -/
theorem value_int {f : Expression.Factory} {v : Expression.Val}
    (hv : v.tc = f.model.tcInterp) (hs : v.sort.toMonoTy = tInt) : ∃ a : Int, v = intVal f a := by
  obtain ⟨a, ha⟩ := SemValue.exists_ofInt hs
  exact ⟨a, by rw [ha, hv]⟩

/-- A value of the factory `f` whose sort is `bool` is a Boolean of `f`. -/
theorem value_bool {f : Expression.Factory} {v : Expression.Val}
    (hv : v.tc = f.model.tcInterp) (hs : v.sort.toMonoTy = tBool) :
    ∃ p : Bool, v = boolVal f p := by
  obtain ⟨p, hp⟩ := exists_ofBool hs
  exact ⟨p, by rw [hp, hv]⟩

section
variable {f : Expression.Factory} {σ : CoreStore} {m m' m'' : ExpressionMetadata}
  {x y : Expression.Expr}

/-- `Expression.eval` is denotational evaluation. The lemmas below are stated on the latter,
which is what `Expression.eval` reduces to. -/
theorem eval_def (e : Expression.Expr) :
    Core.Expression.eval f σ e = LExpr.denoteEval f σ e := rfl

/-! ## Leaves -/

theorem eval_var_int {ty : Option LMonoTy} {v : CoreIdent} {a : Int}
    (hx : σ v = some (intVal f a)) : LExpr.denoteEval f σ (.fvar m v ty) = some (intVal f a) :=
  Core.eval_fvar_int f hx

theorem eval_var_bool {ty : Option LMonoTy} {v : CoreIdent} {p : Bool}
    (hx : σ v = some (boolVal f p)) : LExpr.denoteEval f σ (.fvar m v ty) = some (boolVal f p) :=
  Core.eval_fvar f hx rfl

theorem eval_lit_int (a : Int) :
    LExpr.denoteEval f σ (.const m (.intConst a)) = some (intVal f a) :=
  Core.eval_intConst f σ a

theorem eval_lit_bool (p : Bool) :
    LExpr.denoteEval f σ (.const m (.boolConst p)) = some (boolVal f p) :=
  Core.eval_boolConst f σ p

end

/-! ## The built-in functions Strata has no lemma for -/

/-- A function of `Core.WFFactoryArray` is what `Core.Factory` resolves its name to. -/
theorem coreFactory_of_mem {wf : Lambda.WFLFunc CoreLParams}
    (hmem : wf.func ∈ Core.WFFactoryArray.map (·.func)) :
    (Core.Factory)[wf.func.name.name]? = some wf.func := by
  have hCore : Core.Factory = Lambda.Factory.ofArray (Core.WFFactoryArray.map (·.func)) := rfl
  rw [hCore]
  exact Lambda.Factory.get?_ofArray_of_mem hmem Core.WFFactoryArray_func_name_nodup

/-- Membership of a built-in function in `Core.WFFactoryArray`, by walking the array. -/
syntax "wf_factory_mem" : tactic
macro_rules
  | `(tactic| wf_factory_mem) => `(tactic| (
      refine Array.mem_map.mpr ⟨_, ?_, rfl⟩
      rw [Array.mem_def]
      unfold Core.WFFactoryArray
      simp only [Array.toList_appendList]
      repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

theorem coreFactory_intDiv :
    (Core.Factory)["Int.Div"]? = some (Lambda.intDivFunc (T := CoreLParams)).func :=
  coreFactory_of_mem (wf := Lambda.intDivFunc (T := CoreLParams)) (by wf_factory_mem)

theorem coreFactory_intMod :
    (Core.Factory)["Int.Mod"]? = some (Lambda.intModFunc (T := CoreLParams)).func :=
  coreFactory_of_mem (wf := Lambda.intModFunc (T := CoreLParams)) (by wf_factory_mem)

theorem coreFactory_intNeg :
    (Core.Factory)["Int.Neg"]? = some (Lambda.intNegFunc (T := CoreLParams)).func :=
  coreFactory_of_mem (wf := Lambda.intNegFunc (T := CoreLParams)) (by wf_factory_mem)

theorem coreFactory_boolImplies :
    (Core.Factory)["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func :=
  coreFactory_of_mem (wf := Lambda.boolImpliesFunc (T := CoreLParams)) (by wf_factory_mem)

theorem coreFactory_boolEquiv :
    (Core.Factory)["Bool.Equiv"]? = some (Lambda.boolEquivFunc (T := CoreLParams)).func :=
  coreFactory_of_mem (wf := Lambda.boolEquivFunc (T := CoreLParams)) (by wf_factory_mem)

/-! ### Their interpretation in every consistent model

A function's concrete evaluation on literals is its interpretation in every model consistent
with the factory (`Core.opInterp_of_concreteEval`). -/

/-- `Int.Div` is integer division at a non-zero divisor. -/
theorem intDiv_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Int.Div"]? = some (Lambda.intDivFunc (T := CoreLParams)).func)
    (a b : Int) (hb : b ≠ 0) :
    (model.opInterp "Int.Div" (Lambda.LSort.mkArrow .int [.int, .int]) a b : Int) = a / b := by
  have heval : (Lambda.intDivFunc (T := CoreLParams)).func.concreteEval.bind
      (fun ce => ce Core.coreLoc
        (some ((Lambda.intDivFunc (T := CoreLParams)).func.instTy Lambda.Subst.empty))
        [.intConst Core.coreLoc a, .intConst Core.coreLoc b]) =
      some (.intConst Core.coreLoc (a / b)) := by
    simp [Lambda.intDivFunc, Lambda.binaryOp, Lambda.LambdaLeanType.cevalTy,
      Lambda.LambdaLeanType.mkConst, Lambda.LExpr.denoteInt, Lambda.LExpr.intConst, hb]
  exact (Core.opInterp_of_concreteEval model hlookup rfl heval (fun _ => .int) (fun _ s =>
      @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s))
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)).symm

/-- `Int.Mod` is the integer remainder at a non-zero divisor. -/
theorem intMod_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Int.Mod"]? = some (Lambda.intModFunc (T := CoreLParams)).func)
    (a b : Int) (hb : b ≠ 0) :
    (model.opInterp "Int.Mod" (Lambda.LSort.mkArrow .int [.int, .int]) a b : Int) = a % b := by
  have heval : (Lambda.intModFunc (T := CoreLParams)).func.concreteEval.bind
      (fun ce => ce Core.coreLoc
        (some ((Lambda.intModFunc (T := CoreLParams)).func.instTy Lambda.Subst.empty))
        [.intConst Core.coreLoc a, .intConst Core.coreLoc b]) =
      some (.intConst Core.coreLoc (a % b)) := by
    simp [Lambda.intModFunc, Lambda.binaryOp, Lambda.LambdaLeanType.cevalTy,
      Lambda.LambdaLeanType.mkConst, Lambda.LExpr.denoteInt, Lambda.LExpr.intConst, hb]
  exact (Core.opInterp_of_concreteEval model hlookup rfl heval (fun _ => .int) (fun _ s =>
      @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s))
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)).symm

/-- `Int.Neg` is integer negation. -/
theorem intNeg_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Int.Neg"]? = some (Lambda.intNegFunc (T := CoreLParams)).func)
    (a : Int) :
    (model.opInterp "Int.Neg" (Lambda.LSort.mkArrow .int [.int]) a : Int) = -a := by
  have heval : (Lambda.intNegFunc (T := CoreLParams)).func.concreteEval.bind
      (fun ce => ce Core.coreLoc
        (some ((Lambda.intNegFunc (T := CoreLParams)).func.instTy Lambda.Subst.empty))
        [.intConst Core.coreLoc a]) =
      some (.intConst Core.coreLoc (-a)) := by
    rfl
  exact (Core.opInterp_of_concreteEval model hlookup rfl heval (fun _ => .int) (fun _ s =>
      @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s))
    (.cons (.const rfl) .nil) (.const rfl)).symm

/-- `Bool.Implies` is implication. -/
theorem boolImplies_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func)
    (p q : Bool) :
    (model.opInterp "Bool.Implies" (Lambda.LSort.mkArrow .bool [.bool, .bool]) p q : Bool)
      = (!p || q) := by
  have heval : (Lambda.boolImpliesFunc (T := CoreLParams)).func.concreteEval.bind
      (fun ce => ce Core.coreLoc
        (some ((Lambda.boolImpliesFunc (T := CoreLParams)).func.instTy Lambda.Subst.empty))
        [.boolConst Core.coreLoc p, .boolConst Core.coreLoc q]) =
      some (.boolConst Core.coreLoc (!p || q)) := by
    cases p <;> rfl
  exact (Core.opInterp_of_concreteEval model hlookup rfl heval (fun _ => .int) (fun _ s =>
      @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s))
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)).symm

/-- `Bool.Equiv` is equality of Booleans. -/
theorem boolEquiv_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Bool.Equiv"]? = some (Lambda.boolEquivFunc (T := CoreLParams)).func)
    (p q : Bool) :
    (model.opInterp "Bool.Equiv" (Lambda.LSort.mkArrow .bool [.bool, .bool]) p q : Bool)
      = (p == q) := by
  have heval : (Lambda.boolEquivFunc (T := CoreLParams)).func.concreteEval.bind
      (fun ce => ce Core.coreLoc
        (some ((Lambda.boolEquivFunc (T := CoreLParams)).func.instTy Lambda.Subst.empty))
        [.boolConst Core.coreLoc p, .boolConst Core.coreLoc q]) =
      some (.boolConst Core.coreLoc (p == q)) := by
    rfl
  exact (Core.opInterp_of_concreteEval model hlookup rfl heval (fun _ => .int) (fun _ s =>
      @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s))
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)).symm

/-! ## Factories over `Core.Factory`

The factory visible at a procedure is `Core.Factory` extended with the functions and datatypes
declared before it. Declarations are added only under names not yet taken, so the built-in names
resolve as in `Core.Factory`, which is all the operator lemmas need. -/

/-- The factory resolves every name `Core.Factory` knows to the same function. -/
@[expose] def OverCore (factory : Lambda.Factory CoreLParams) : Prop :=
  ∀ (x : String) (fn : Lambda.LFunc CoreLParams),
    Core.Factory[x]? = some fn → factory[x]? = some fn

theorem OverCore.core : OverCore Core.Factory := fun _ _ h => h

theorem OverCore.of_eq {factory factory' : Lambda.Factory CoreLParams}
    (h : factory = factory') (h' : OverCore factory') : OverCore factory := h ▸ h'

/-- The factory visible at a procedure is over `Core.Factory`. -/
theorem OverCore.factoryBeforeProcedure (p : Core.Program) (procName : String) :
    OverCore (p.factoryBeforeProcedure procName) :=
  fun _ _ h => p.factoryBeforeProcedure_getElem?_of_core procName h

/-! ## Looking a declared function up

A factory finds a name through a hash map, which the kernel cannot run. The lemmas here resolve
the name of a declared function in the factory visible at a procedure from two facts the kernel
can check: the name is not among the names of the built-in functions, and the declarations before
the procedure give the name to that function (`lookupDecls`, a walk of the declarations). A datatype declaration adds generated functions; their names are
`MutualDatatype.generatedFuncNames`, so the walk does not run the generator. -/

/-- The functions a declaration adds to a runtime factory, read off the declaration. -/
@[expose] def declFuncs : Core.Decl → List (LFunc CoreLParams)
  | .func f _ => [f.toLFunc]
  | .recFuncBlock fs _ => fs.map (·.toLFunc)
  | _ => []

/-- The names of the functions a datatype declaration generates. -/
@[expose] def declGenerated : Core.Decl → List String
  | .type (.data block) _ => Lambda.MutualDatatype.generatedFuncNames block
  | _ => []

/-- The function a list of declarations gives the name `n`: the first one declared under it.
`none` from a datatype on that generates a function of that name. -/
@[expose] def lookupDecls (n : String) : List Core.Decl → Option (LFunc CoreLParams)
  | [] => none
  | d :: ds =>
    if n ∈ declGenerated d then none
    else ((declFuncs d).find? (fun f => f.name.name == n)).or (lookupDecls n ds)

/-- A declaration that generates no function named `n` resolves `n` as the factory did, or else
to the first function of that name it declares. -/
theorem addToRuntimeFactory_getElem? (d : Core.Decl) (F : Lambda.Factory CoreLParams) {n : String}
    (hn : n ∉ declGenerated d) :
    (d.addToRuntimeFactory F)[n]? =
      (F[n]?).or ((declFuncs d).find? (fun f => f.name.name == n)) := by
  cases d with
  | type t md =>
    cases t with
    | data block =>
      simp only [Core.Decl.addToRuntimeFactory]
      split
      · rename_i fs hgen
        simp only [Lambda.Factory.append, ← Array.foldl_toList]
        rw [Lambda.Factory.getElem?_foldl_pushIfNew]
        have hnames := Lambda.genBlockFactory_names hgen
        have hnone : fs.toArray.toList.find? (fun f => f.name.name == n) = none := by
          rw [List.find?_eq_none]
          intro f hf hfn
          apply hn
          simp only [declGenerated]
          rw [← hnames]
          exact List.mem_map.mpr ⟨f, hf, by simpa using hfn⟩
        simp [hnone, declFuncs]
      · simp [declFuncs]
    | _ => simp [Core.Decl.addToRuntimeFactory, Core.Decl.addFunctionsToFactory, declFuncs]
  | func f md =>
    simp only [Core.Decl.addToRuntimeFactory, Core.Decl.addFunctionsToFactory, declFuncs]
    exact Lambda.Factory.getElem?_foldl_pushIfNew [f.toLFunc] F n
  | recFuncBlock fs md =>
    simp only [Core.Decl.addToRuntimeFactory, Core.Decl.addFunctionsToFactory, declFuncs]
    rw [← List.foldl_map]
    exact Lambda.Factory.getElem?_foldl_pushIfNew _ F n
  | _ => simp [Core.Decl.addToRuntimeFactory, Core.Decl.addFunctionsToFactory, declFuncs]

/-- Declarations keep the function a factory finds under a name. -/
theorem foldl_addToRuntimeFactory_getElem?_of_some (ds : List Core.Decl)
    {F : Lambda.Factory CoreLParams} {n : String} {fn : LFunc CoreLParams} (h : F[n]? = some fn) :
    (ds.foldl Core.Decl.addToRuntimeFactory F)[n]? = some fn := by
  induction ds generalizing F with
  | nil => exact h
  | cons d ds ih => exact ih (Core.Decl.addToRuntimeFactory_getElem?_of_some d h)

/-- A name the factory does not resolve is resolved by the declarations as `lookupDecls` says. -/
theorem foldl_addToRuntimeFactory_getElem?_of_lookupDecls (ds : List Core.Decl)
    {F : Lambda.Factory CoreLParams} {n : String} {fn : LFunc CoreLParams}
    (hF : F[n]? = none) (h : lookupDecls n ds = some fn) :
    (ds.foldl Core.Decl.addToRuntimeFactory F)[n]? = some fn := by
  induction ds generalizing F with
  | nil => simp [lookupDecls] at h
  | cons d ds ih =>
    simp only [lookupDecls] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hn
      have hA := addToRuntimeFactory_getElem? d F hn
      rw [hF, Option.none_or] at hA
      rw [List.foldl_cons]
      cases hfind : (declFuncs d).find? (fun f => f.name.name == n) with
      | none =>
        rw [hfind] at hA h
        rw [Option.none_or] at h
        exact ih hA h
      | some g =>
        rw [hfind] at hA h
        rw [Option.some_or] at h
        obtain rfl := Option.some.inj h
        exact foldl_addToRuntimeFactory_getElem?_of_some ds hA

/-- **A declared function, found without running a hash map.** A name that is not a built-in
resolves, in the factory visible to a procedure, to the first function declared under it. -/
theorem factoryBeforeProcedure_getElem?_of_lookupDecls (p : Core.Program) (procName : String)
    {n : String} {fn : LFunc CoreLParams} (hcore : Core.Factory[n]? = none)
    (h : lookupDecls n (p.declsBeforeProcedure procName) = some fn) :
    (p.factoryBeforeProcedure procName)[n]? = some fn :=
  foldl_addToRuntimeFactory_getElem?_of_lookupDecls _ hcore h

/-- A name that is not the name of a built-in function is not resolved by `Core.Factory`. The
names of the built-in functions are a hypothesis, so that they are computed once. -/
theorem coreFactory_getElem?_of_not_mem {names : List String}
    (hnames : (Core.WFFactoryArray.map (·.func)).toList.map (·.name.name) = names)
    {n : String} (hn : n ∉ names) : Core.Factory[n]? = none := by
  have hcore : Core.Factory = Lambda.Factory.ofArray (Core.WFFactoryArray.map (·.func)) := rfl
  rw [hcore, Lambda.Factory.getElem?_ofArray, List.find?_eq_none]
  intro f hf hfn
  apply hn
  rw [← hnames]
  exact List.mem_map.mpr ⟨f, hf, by simpa using hfn⟩

/-! ## Operators -/

/-- **Unary operator evaluation**, after `Core.eval_app2_op`. An operator annotated `a → c`, at
ground types, applied to an argument with value `va` evaluates to `w` when the model interprets
the operator at `va` as `w`. -/
theorem eval_app1_op {f : Expression.Factory} (name : String) {m m' : ExpressionMetadata}
    {a c : LMonoTy} (ha : a.IsGround) (hc : c.IsGround)
    {σ : CoreStore} {x : Expression.Expr}
    {va : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal)}
    {w : SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal)}
    (hx : LExpr.denoteEval f σ x = some ⟨f.model.tcInterp, a.substTyVars f.tyVarVal, va⟩)
    (hop : (f.model.opInterp name ((LMonoTy.arrow a c).substTyVars f.tyVarVal)
      : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal)) va = w) :
    LExpr.denoteEval f σ (.app m (.op m' ⟨name, ()⟩ (some (LMonoTy.arrow a c))) x) =
      some ⟨f.model.tcInterp, c.substTyVars f.tyVarVal, w⟩ := by
  letI := f.model.allInhabited
  obtain ⟨hdx, τx, hτx, hgx, hvx⟩ :=
    (LExpr.denoteEval_eq_some_iff (T := CoreLParams)).mp hx
  obtain rfl : τx = a := hgx.eq_of_substTyVars_eq ha (congrArg SemValue.sort hvx).symm
  have hax : LExpr.denote f.model.tcInterp f.model.opInterp
      (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ) f.tyVarVal .nil
      (LExpr.annotateFvars (ValStore.ann σ) x) τx hτx = va := by
    unfold LExpr.denoteEvalResult at hvx
    exact (eq_of_heq (SemValue.mk.inj hvx).2.2).symm
  have hop' : LExpr.HasTypeA [] (LExpr.op m' ⟨name, ()⟩ (some (LMonoTy.arrow τx c)) :
      Expression.Expr) (.arrow τx c) := .op
  have h' : LExpr.HasTypeA [] (LExpr.app m (.op m' ⟨name, ()⟩ (some (LMonoTy.arrow τx c)))
      (LExpr.annotateFvars (ValStore.ann σ) x)) c := .app hop' hτx
  have hd : ValStore.Defines σ f.model.tcInterp
      (LExpr.app m (.op m' ⟨name, ()⟩ (some (LMonoTy.arrow τx c))) x) := by
    intro z hz
    simp only [getVars_eq_freeVars_idents, LExpr.freeVars, List.nil_append] at hz
    exact hdx z (by rwa [getVars_eq_freeVars_idents])
  rw [← hop, LExpr.denoteEval_of_hasTypeA (T := CoreLParams) hd h' hc]
  unfold LExpr.denoteEvalResult
  congr 2
  show LExpr.denote f.model.tcInterp f.model.opInterp
    (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ) f.tyVarVal .nil _ c h' = _
  rw [denote_app .nil hop' hτx h', denote_op, hax]

section
variable {f : Expression.Factory} {σ : CoreStore} {m m' m'' : ExpressionMetadata}
  {x y : Expression.Expr}

/-! ### Integer arithmetic -/

theorem eval_add {a b : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Int.Add", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) x) y) =
      some (intVal f (a + b)) :=
  Core.eval_app2_op "Int.Add" (c := .int) rfl rfl rfl hx hy
    (Core.intAdd_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intAdd) a b)

theorem eval_sub {a b : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Int.Sub", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) x) y) =
      some (intVal f (a - b)) :=
  Core.eval_app2_op "Int.Sub" (c := .int) rfl rfl rfl hx hy
    (Core.intSub_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intSub) a b)

theorem eval_mul {a b : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Int.Mul", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) x) y) =
      some (intVal f (a * b)) :=
  Core.eval_app2_op "Int.Mul" (c := .int) rfl rfl rfl hx hy
    (Core.intMul_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intMul) a b)

theorem eval_div {a b : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) (hb : b ≠ 0) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Int.Div", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) x) y) =
      some (intVal f (a / b)) :=
  Core.eval_app2_op "Int.Div" (c := .int) rfl rfl rfl hx hy
    (intDiv_opInterp_of_lookup f.model (hfac _ _ coreFactory_intDiv) a b hb)

theorem eval_mod {a b : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) (hb : b ≠ 0) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Int.Mod", ()⟩ (some (tArrow tInt (tArrow tInt tInt)))) x) y) =
      some (intVal f (a % b)) :=
  Core.eval_app2_op "Int.Mod" (c := .int) rfl rfl rfl hx hy
    (intMod_opInterp_of_lookup f.model (hfac _ _ coreFactory_intMod) a b hb)

theorem eval_neg {a : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a)) :
    LExpr.denoteEval f σ (.app m (.op m' ⟨"Int.Neg", ()⟩ (some (tArrow tInt tInt))) x) =
      some (intVal f (-a)) :=
  eval_app1_op "Int.Neg" (a := .int) (c := .int) rfl rfl hx
    (intNeg_opInterp_of_lookup f.model (hfac _ _ coreFactory_intNeg) a)

/-! ### Integer comparisons -/

theorem eval_lt {a b : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Int.Lt", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) x) y) =
      some (boolVal f (decide (a < b))) :=
  Core.eval_app2_op "Int.Lt" (c := .bool) rfl rfl rfl hx hy
    (Core.intLt_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intLt) a b)

theorem eval_le {a b : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Int.Le", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) x) y) =
      some (boolVal f (decide (a ≤ b))) :=
  Core.eval_app2_op "Int.Le" (c := .bool) rfl rfl rfl hx hy
    (Core.intLe_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intLe) a b)

theorem eval_gt {a b : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Int.Gt", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) x) y) =
      some (boolVal f (decide (a > b))) :=
  Core.eval_app2_op "Int.Gt" (c := .bool) rfl rfl rfl hx hy
    (Core.intGt_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intGt) a b)

theorem eval_ge {a b : Int} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Int.Ge", ()⟩ (some (tArrow tInt (tArrow tInt tBool)))) x) y) =
      some (boolVal f (decide (a ≥ b))) :=
  Core.eval_app2_op "Int.Ge" (c := .bool) rfl rfl rfl hx hy
    (Core.intGe_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_intGe) a b)

/-! ### Boolean connectives -/

theorem eval_and {p q : Bool} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (boolVal f p))
    (hy : LExpr.denoteEval f σ y = some (boolVal f q)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Bool.And", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) x) y) =
      some (boolVal f (p && q)) :=
  Core.eval_app2_op "Bool.And" (c := .bool) rfl rfl rfl hx hy
    (Core.boolAnd_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_boolAnd) p q)

theorem eval_or {p q : Bool} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (boolVal f p))
    (hy : LExpr.denoteEval f σ y = some (boolVal f q)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Bool.Or", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) x) y) =
      some (boolVal f (p || q)) :=
  Core.eval_app2_op "Bool.Or" (c := .bool) rfl rfl rfl hx hy
    (Core.boolOr_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_boolOr) p q)

theorem eval_implies {p q : Bool} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (boolVal f p))
    (hy : LExpr.denoteEval f σ y = some (boolVal f q)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Bool.Implies", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) x)
        y) =
      some (boolVal f (!p || q)) :=
  Core.eval_app2_op "Bool.Implies" (c := .bool) rfl rfl rfl hx hy
    (boolImplies_opInterp_of_lookup f.model (hfac _ _ coreFactory_boolImplies) p q)

theorem eval_equiv {p q : Bool} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (boolVal f p))
    (hy : LExpr.denoteEval f σ y = some (boolVal f q)) :
    LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' ⟨"Bool.Equiv", ()⟩ (some (tArrow tBool (tArrow tBool tBool)))) x)
        y) =
      some (boolVal f (p == q)) :=
  Core.eval_app2_op "Bool.Equiv" (c := .bool) rfl rfl rfl hx hy
    (boolEquiv_opInterp_of_lookup f.model (hfac _ _ coreFactory_boolEquiv) p q)

theorem eval_not {p : Bool} (hfac : OverCore f.factory)
    (hx : LExpr.denoteEval f σ x = some (boolVal f p)) :
    LExpr.denoteEval f σ (.app m (.op m' ⟨"Bool.Not", ()⟩ (some (tArrow tBool tBool))) x) =
      some (boolVal f (!p)) :=
  eval_app1_op "Bool.Not" (a := .bool) (c := .bool) rfl rfl hx
    (Core.boolNot_opInterp_of_lookup f.model (hfac _ _ Core.coreFactory_boolNot) p)

/-! ### Equality and conditionals -/

theorem eval_eq_int {a b : Int}
    (hx : LExpr.denoteEval f σ x = some (intVal f a))
    (hy : LExpr.denoteEval f σ y = some (intVal f b)) :
    LExpr.denoteEval f σ (.eq m x y) = some (boolVal f (decide (a = b))) :=
  HoareLift.eval_eq_ints f hx hy

theorem eval_eq_bool {p q : Bool}
    (hx : LExpr.denoteEval f σ x = some (boolVal f p))
    (hy : LExpr.denoteEval f σ y = some (boolVal f q)) :
    LExpr.denoteEval f σ (.eq m x y) = some (boolVal f (decide (p = q))) := by
  by_cases hpq : p = q
  · subst hpq
    simpa using Core.eval_eq_true f hx hy
  · simpa [hpq] using
      Core.eval_eq_false f hx hy rfl (fun h => hpq (SemValue.ofBool_injective h))

/-- A conditional with integer branches, folded into one integer so that the condition's
normalization never reaches the value level. -/
theorem eval_ite_int {c t e : Expression.Expr} {p : Bool} {a b : Int}
    (hc : LExpr.denoteEval f σ c = some (boolVal f p))
    (ht : LExpr.denoteEval f σ t = some (intVal f a))
    (he : LExpr.denoteEval f σ e = some (intVal f b)) :
    LExpr.denoteEval f σ (.ite m c t e) = some (intVal f (cond p a b)) := by
  have h := Core.eval_ite (m := m) f hc ht he rfl
  cases p <;> exact h

theorem eval_ite_bool {c t e : Expression.Expr} {p q r : Bool}
    (hc : LExpr.denoteEval f σ c = some (boolVal f p))
    (ht : LExpr.denoteEval f σ t = some (boolVal f q))
    (he : LExpr.denoteEval f σ e = some (boolVal f r)) :
    LExpr.denoteEval f σ (.ite m c t e) = some (boolVal f (cond p q r)) := by
  have h := Core.eval_ite (m := m) f hc ht he rfl
  cases p <;> exact h

/-! ## Reading a result -/

/-- An evaluated Boolean is `true`: the comparison the rules state for a guard that holds. -/
theorem boolVal_eq_tt {p : Bool} : (boolVal f p = Imperative.HasBool.ttVal f) = (p = true) :=
  propext ⟨fun h => SemValue.ofBool_injective h, fun h => h ▸ rfl⟩

/-- An evaluated Boolean is `false`. -/
theorem boolVal_eq_ff {p : Bool} : (boolVal f p = Imperative.HasBool.ffVal f) = (p = false) :=
  propext ⟨fun h => SemValue.ofBool_injective h, fun h => h ▸ rfl⟩

theorem intVal_inj {a b : Int} : (intVal f a = intVal f b) = (a = b) :=
  propext ⟨fun h => SemValue.ofInt_injective h, fun h => h ▸ rfl⟩

theorem boolVal_inj {p q : Bool} : (boolVal f p = boolVal f q) = (p = q) :=
  propext ⟨fun h => SemValue.ofBool_injective h, fun h => h ▸ rfl⟩

end

/-! ## Boolean normal forms

`&&`, `||` and `!` of decided propositions are the decision of the connective, so that a guard or
a clause built from them is read as one proposition. -/

theorem and_decide_eq {p q : Prop} [Decidable p] [Decidable q] :
    (decide p && decide q) = decide (p ∧ q) := (Bool.decide_and p q).symm

theorem or_decide_eq {p q : Prop} [Decidable p] [Decidable q] :
    (decide p || decide q) = decide (p ∨ q) := (Bool.decide_or p q).symm

theorem not_decide_eq {p : Prop} [Decidable p] : (!decide p) = decide (¬ p) := decide_not.symm

/-- `==>` lifts to an implication, not to the disjunction its encoding is. -/
theorem not_or_eq_imp (p q : Prop) : (¬ p ∨ q) = (p → q) :=
  propext ⟨fun h hp => h.elim (fun hn => absurd hp hn) id,
    fun h => (Classical.em p).elim (fun hp => .inr (h hp)) .inl⟩

/-- `not_or_eq_imp` for a premise that is a Boolean variable. -/
theorem eq_false_or_eq_imp (b : Bool) (q : Prop) : (b = false ∨ q) = (b = true → q) := by
  cases b <;> simp

/-! ## Store updates and projections -/

/-- A slot a block's exit did not drop reads as before the exit. -/
theorem dropVars_of_not_mem {D : List Expression.Ident} {σ : CoreStore} {x : Expression.Ident}
    (h : x ∉ D) : Imperative.dropVars D σ x = σ x := by
  simp [Imperative.dropVars, h]

theorem UpdateState.at_self {σ σ' : CoreStore} {x : Expression.Ident} {v : Expression.Val}
    (h : Imperative.UpdateState Expression σ x v σ') : σ' x = some v := by
  cases h with | update _ hnew _ => exact hnew

theorem UpdateState.at_other {σ σ' : CoreStore} {x y : Expression.Ident} {v : Expression.Val}
    (h : Imperative.UpdateState Expression σ x v σ') (hne : x ≠ y) : σ' y = σ y := by
  cases h with | update _ _ hrest => exact hrest y hne

/-- A slot the update did not touch, read through to its binding before the update. Unlike
`at_other`, the right-hand side is the binding itself, so `simp` does not take the lemma for
a permutation and can rewrite with it whenever the binding is known. -/
theorem UpdateState.at_other_val {σ σ' : CoreStore} {x y : Expression.Ident}
    {v w : Expression.Val}
    (h : Imperative.UpdateState Expression σ x v σ') (hne : x ≠ y) (hy : σ y = some w) :
    σ' y = some w := by
  rw [UpdateState.at_other h hne, hy]

theorem InitState.at_self {σ σ' : CoreStore} {x : Expression.Ident} {v : Expression.Val}
    (h : Imperative.InitState Expression σ x v σ') : σ' x = some v := by
  cases h with | init _ hnew _ => exact hnew

theorem InitState.at_other {σ σ' : CoreStore} {x y : Expression.Ident} {v : Expression.Val}
    (h : Imperative.InitState Expression σ x v σ') (hne : x ≠ y) : σ' y = σ y := by
  cases h with | init _ _ hrest => exact hrest y hne

theorem InitState.at_other_val {σ σ' : CoreStore} {x y : Expression.Ident}
    {v w : Expression.Val}
    (h : Imperative.InitState Expression σ x v σ') (hne : x ≠ y) (hy : σ y = some w) :
    σ' y = some w := by
  rw [InitState.at_other h hne, hy]

end Strata.Hoare.Eval

end -- public section
