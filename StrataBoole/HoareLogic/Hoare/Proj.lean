/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Logic.HoareTemplate
import all Strata.DL.Imperative.Logic.HoareTemplate

/-! # Block rules with the projection in the postcondition

`Imperative.Logic.Hoare.block` and `ite` ask for `PostWF`: the postcondition must be stable
under dropping the names the body declares from the store, since leaving the block drops them.
For a postcondition a verification-condition generator synthesizes, that stability is a real
proof obligation about an arbitrary predicate.

The rules here ask for nothing. The body's postcondition is stated at the projected
environment, `Post { ρ with store := dropVars (Block.definedVars ss true) ρ.store }`, which is
exactly the environment that leaves the block, so no stability is needed. `PostWF` is traded for
a store transformer inside the verification conditions, which a lifting reads through as it
reads through an update. The proofs are those of `block` and `ite` with the stability step
removed. -/

public section

namespace Strata.Hoare.Proj

open Imperative Imperative.Logic Strata.Logic.Hoare Imperative.Logic.Hoare

variable {P : Imperative.PureExpr}
variable {conditionInterp : Imperative.ConditionInterp P}
variable [HasFvar P] [HasFvars P] [HasBool P] [HasBoolOps P]
    [HasSubstFvar P] [HasInt P] [HasIntOps P]
variable {CmdT : Type}
variable (evalCmd : EvalCmdParamE P CmdT (Event P))
variable (initEnvWF : InitEnvWFParams P → Stmt P CmdT → Env P → Prop)
variable (blockInitEnvWF : InitEnvWFParams P → List (Stmt P CmdT) → Env P → Prop)
variable (bparams : InitEnvWFParams P)
variable [HasIdent P] [DecidableEq P.Ident] [HasVarsImp P CmdT]

/-- `Post` at the environment that leaves a block whose body declared the names `D`. -/
abbrev projected (D : List P.Ident) (Post : Env P → Prop) : Env P → Prop :=
  fun ρ => Post { ρ with store := dropVars D ρ.store }

/-- `block` with the projection in the body's postcondition instead of `PostWF`. -/
theorem block_proj (params : InitEnvWFParams P)
    {ss : List (Stmt P CmdT)} {l : String} {md : MetaData P}
    {Pre Post : Env P → Prop}
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : Trace P} {y : P.Ident},
      evalCmd f σ c σ' emitted → σ y = none →
      y ∉ HasVarsImp.definedVars (P := P) c true → σ' y = none)
    (hbodyWF : ∀ ρ, initEnvWF params (.block l ss md) ρ → blockInitEnvWF bparams ss ρ)
    (hbodyDefs : ∀ ρ, initEnvWF params (.block l ss md) ρ →
      ∀ x ∈ Block.definedVars (P := P) (C := CmdT) ss true, ρ.store x = none)
    (h : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams Pre ss
      (projected (Block.definedVars (P := P) (C := CmdT) ss true) Post)) :
    TripleWith (EventLang.imperativeE P CmdT evalCmd initEnvWF) conditionInterp params
      Pre (.block l ss md) Post := by
  intro ρ₀ hpre hinit
  obtain ⟨hvalid, hruns⟩ := h ρ₀ hpre (hbodyWF ρ₀ hinit)
  refine ⟨fun cfg trace hrun => ?_, fun ρ' trace hrun hf => ?_⟩
  · obtain ⟨inner', h'⟩ := stmt_block_prefixE (EvalCmd := evalCmd) hrun
    exact hvalid inner' trace h'
  obtain ⟨ρ_inner, hrun_inner, heq⟩ := stmt_block_reaches_doneE hrun
  have hproj : projectStore ρ₀.store ρ_inner.store
      = dropVars (Block.definedVars (P := P) (C := CmdT) ss true) ρ_inner.store :=
    projectStore_eq_dropVarsE h_cmd (hbodyDefs ρ₀ hinit) hrun_inner
  subst heq
  have hrec : ({ ρ_inner with store := projectStore ρ₀.store ρ_inner.store } : Env P)
      = { ρ_inner with
            store := dropVars (Block.definedVars (P := P) (C := CmdT) ss true) ρ_inner.store } := by
    rw [hproj]
  rw [hrec]
  exact hruns ρ_inner trace hrun_inner hf

/-- The taken branch of an `ite` ran inside its block to a terminal or exiting configuration:
the postcondition holds at the environment that leaves the block. -/
theorem branch_projE
    {ρ₀ ρ' : Env P} {Post : Env P → Prop}
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : Trace P} {y : P.Ident},
      evalCmd f σ c σ' emitted → σ y = none →
      y ∉ HasVarsImp.definedVars (P := P) c true → σ' y = none)
    (bss : List (Stmt P CmdT)) (Pre' : Env P → Prop) (tr : Trace P)
    (hpre' : Pre' ρ₀) (hbwf : blockInitEnvWF bparams bss ρ₀)
    (hbdefs : ∀ x ∈ Block.definedVars (P := P) (C := CmdT) bss true, ρ₀.store x = none)
    (hb : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams Pre' bss
      (projected (Block.definedVars (P := P) (C := CmdT) bss true) Post))
    (hdone_b : StepStmtStarE P evalCmd
          (.block .none ρ₀.store (.stmts bss ρ₀)) tr (.terminal ρ') ∨
       ∃ lbl, StepStmtStarE P evalCmd
          (.block .none ρ₀.store (.stmts bss ρ₀)) tr (.exiting lbl ρ'))
    (hf : Trace.Reachable P conditionInterp tr) : Post ρ' := by
  obtain ⟨ρ_inner, hrun_inner, heq⟩ := block_reaches_doneE hdone_b
  have hpost := (hb ρ₀ hpre' hbwf).2 ρ_inner tr hrun_inner hf
  have hproj : projectStore ρ₀.store ρ_inner.store
      = dropVars (Block.definedVars (P := P) (C := CmdT) bss true) ρ_inner.store :=
    projectStore_eq_dropVarsE h_cmd hbdefs hrun_inner
  subst heq
  have hrec : ({ ρ_inner with store := projectStore ρ₀.store ρ_inner.store } : Env P)
      = { ρ_inner with
            store := dropVars (Block.definedVars (P := P) (C := CmdT) bss true) ρ_inner.store } := by
    rw [hproj]
  rw [hrec]
  exact hpost

/-- `ite` with the projection in each branch's postcondition instead of `PostWF`. -/
theorem ite_proj (params : InitEnvWFParams P)
    {cond : P.Expr} {tss ess : List (Stmt P CmdT)} {md : MetaData P}
    {Pre Post : Env P → Prop}
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : Trace P} {y : P.Ident},
      evalCmd f σ c σ' emitted → σ y = none →
      y ∉ HasVarsImp.definedVars (P := P) c true → σ' y = none)
    (hthenWF : ∀ ρ, initEnvWF params (.ite (.det cond) tss ess md) ρ →
      blockInitEnvWF bparams tss ρ)
    (helseWF : ∀ ρ, initEnvWF params (.ite (.det cond) tss ess md) ρ →
      blockInitEnvWF bparams ess ρ)
    (hthenDefs : ∀ ρ, initEnvWF params (.ite (.det cond) tss ess md) ρ →
      ∀ x ∈ Block.definedVars (P := P) (C := CmdT) tss true, ρ.store x = none)
    (helseDefs : ∀ ρ, initEnvWF params (.ite (.det cond) tss ess md) ρ →
      ∀ x ∈ Block.definedVars (P := P) (C := CmdT) ess true, ρ.store x = none)
    (ht : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams
      (fun ρ => Pre ρ ∧ P.eval ρ.factory ρ.store cond = some (HasBool.ttVal ρ.factory)) tss
      (projected (Block.definedVars (P := P) (C := CmdT) tss true) Post))
    (he : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams
      (fun ρ => Pre ρ ∧ P.eval ρ.factory ρ.store cond = some (HasBool.ffVal ρ.factory)) ess
      (projected (Block.definedVars (P := P) (C := CmdT) ess true) Post)) :
    TripleWith (EventLang.imperativeE P CmdT evalCmd initEnvWF) conditionInterp params
      Pre (.ite (.det cond) tss ess md) Post := by
  intro ρ₀ hpre hinit
  refine ⟨fun cfg trace hrun => ?_, fun ρ' trace hrun hf => ?_⟩
  · cases hrun with
    | refl => exact True.intro
    | step _ _ _ rest _ hstep hrest =>
      cases hstep with
      | step_ite_true hc =>
        obtain ⟨inner', h'⟩ := block_run_inner_prefixE hrest
        simpa using (ht ρ₀ ⟨hpre, hc⟩ (hthenWF ρ₀ hinit)).1 inner' rest h'
      | step_ite_false hc =>
        obtain ⟨inner', h'⟩ := block_run_inner_prefixE hrest
        simpa using (he ρ₀ ⟨hpre, hc⟩ (helseWF ρ₀ hinit)).1 inner' rest h'
  rcases hrun with hterm | ⟨lbl, hexit⟩
  · cases hterm with
    | step _ _ _ _ _ hstep hrest =>
      cases hstep with
      | step_ite_true hc =>
        exact branch_projE evalCmd blockInitEnvWF bparams h_cmd tss _ _ ⟨hpre, hc⟩
          (hthenWF ρ₀ hinit) (hthenDefs ρ₀ hinit) ht (.inl (by simpa using hrest))
          (by simpa using hf)
      | step_ite_false hc =>
        exact branch_projE evalCmd blockInitEnvWF bparams h_cmd ess _ _ ⟨hpre, hc⟩
          (helseWF ρ₀ hinit) (helseDefs ρ₀ hinit) he (.inl (by simpa using hrest))
          (by simpa using hf)
  · cases hexit with
    | step _ _ _ _ _ hstep hrest =>
      cases hstep with
      | step_ite_true hc =>
        exact branch_projE evalCmd blockInitEnvWF bparams h_cmd tss _ _ ⟨hpre, hc⟩
          (hthenWF ρ₀ hinit) (hthenDefs ρ₀ hinit) ht (.inr ⟨lbl, by simpa using hrest⟩)
          (by simpa using hf)
      | step_ite_false hc =>
        exact branch_projE evalCmd blockInitEnvWF bparams h_cmd ess _ _ ⟨hpre, hc⟩
          (helseWF ρ₀ hinit) (helseDefs ρ₀ hinit) he (.inr ⟨lbl, by simpa using hrest⟩)
          (by simpa using hf)

/-! ## Nondeterministic branches and loops

`if (*)` takes either branch and `while (*)` runs any number of iterations; neither has a guard
to learn from. The rules are `ite_proj` and `Imperative.Logic.Hoare.while_rule` with the guard
hypotheses removed, following the nondeterministic steps of the semantics. -/

theorem ite_nondet_proj (params : InitEnvWFParams P)
    {tss ess : List (Stmt P CmdT)} {md : MetaData P}
    {Pre Post : Env P → Prop}
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : Trace P} {y : P.Ident},
      evalCmd f σ c σ' emitted → σ y = none →
      y ∉ HasVarsImp.definedVars (P := P) c true → σ' y = none)
    (hthenWF : ∀ ρ, initEnvWF params (.ite .nondet tss ess md) ρ →
      blockInitEnvWF bparams tss ρ)
    (helseWF : ∀ ρ, initEnvWF params (.ite .nondet tss ess md) ρ →
      blockInitEnvWF bparams ess ρ)
    (hthenDefs : ∀ ρ, initEnvWF params (.ite .nondet tss ess md) ρ →
      ∀ x ∈ Block.definedVars (P := P) (C := CmdT) tss true, ρ.store x = none)
    (helseDefs : ∀ ρ, initEnvWF params (.ite .nondet tss ess md) ρ →
      ∀ x ∈ Block.definedVars (P := P) (C := CmdT) ess true, ρ.store x = none)
    (ht : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams Pre tss
      (projected (Block.definedVars (P := P) (C := CmdT) tss true) Post))
    (he : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams Pre ess
      (projected (Block.definedVars (P := P) (C := CmdT) ess true) Post)) :
    TripleWith (EventLang.imperativeE P CmdT evalCmd initEnvWF) conditionInterp params
      Pre (.ite .nondet tss ess md) Post := by
  intro ρ₀ hpre hinit
  refine ⟨fun cfg trace hrun => ?_, fun ρ' trace hrun hf => ?_⟩
  · cases hrun with
    | refl => exact True.intro
    | step _ _ _ rest _ hstep hrest =>
      cases hstep with
      | step_ite_nondet_true =>
        obtain ⟨inner', h'⟩ := block_run_inner_prefixE hrest
        simpa using (ht ρ₀ hpre (hthenWF ρ₀ hinit)).1 inner' rest h'
      | step_ite_nondet_false =>
        obtain ⟨inner', h'⟩ := block_run_inner_prefixE hrest
        simpa using (he ρ₀ hpre (helseWF ρ₀ hinit)).1 inner' rest h'
  rcases hrun with hterm | ⟨lbl, hexit⟩
  · cases hterm with
    | step _ _ _ _ _ hstep hrest =>
      cases hstep with
      | step_ite_nondet_true =>
        exact branch_projE evalCmd blockInitEnvWF bparams h_cmd tss _ _ hpre
          (hthenWF ρ₀ hinit) (hthenDefs ρ₀ hinit) ht (.inl (by simpa using hrest))
          (by simpa using hf)
      | step_ite_nondet_false =>
        exact branch_projE evalCmd blockInitEnvWF bparams h_cmd ess _ _ hpre
          (helseWF ρ₀ hinit) (helseDefs ρ₀ hinit) he (.inl (by simpa using hrest))
          (by simpa using hf)
  · cases hexit with
    | step _ _ _ _ _ hstep hrest =>
      cases hstep with
      | step_ite_nondet_true =>
        exact branch_projE evalCmd blockInitEnvWF bparams h_cmd tss _ _ hpre
          (hthenWF ρ₀ hinit) (hthenDefs ρ₀ hinit) ht (.inr ⟨lbl, by simpa using hrest⟩)
          (by simpa using hf)
      | step_ite_nondet_false =>
        exact branch_projE evalCmd blockInitEnvWF bparams h_cmd ess _ _ hpre
          (helseWF ρ₀ hinit) (helseDefs ρ₀ hinit) he (.inr ⟨lbl, by simpa using hrest⟩)
          (by simpa using hf)

/-- Helper for `while_nondet`: an iteration that terminates along a reachable trace, from an
entry satisfying the invariant that the loop's gate admits, ends at such an entry. -/
theorem while_nondet_iterE
    {measure : Option P.Expr} {inv : List (String × P.Expr)}
    {body : List (Stmt P CmdT)} {md : MetaData P}
    {Inv : Env P → Prop} (params : InitEnvWFParams P)
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : Trace P} {y : P.Ident},
      evalCmd f σ c σ' emitted → σ y = none →
      y ∉ HasVarsImp.definedVars (P := P) c true → σ' y = none)
    (hbodyDefs : ∀ ρ, initEnvWF params (.loop .nondet measure inv body md) ρ →
      ∀ x ∈ Block.definedVars (P := P) (C := CmdT) body true, ρ.store x = none)
    (hloopBodyWF : ∀ ρ, initEnvWF params (.loop .nondet measure inv body md) ρ →
      blockInitEnvWF bparams body ρ)
    (hloopWF : ∀ ρ ρ_inner tr, initEnvWF params (.loop .nondet measure inv body md) ρ →
      StepStmtStarE P evalCmd (.stmts body ρ) tr (.terminal ρ_inner) →
      initEnvWF params (.loop .nondet measure inv body md)
        { ρ_inner with store := projectStore ρ.store ρ_inner.store })
    (hbody : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams Inv body Inv)
    (hcov : Block.exitsCoveredByBlocks (P := P) (CmdT := CmdT) [] body)
    (hInv_proj : PostWF body Inv)
    {ρ ρ₁ : Env P} {tr : Trace P} (hInv : Inv ρ)
    (hwf : initEnvWF params (.loop .nondet measure inv body md) ρ)
    (hrun : StepStmtStarE P evalCmd (.block .none ρ.store (.stmts body ρ)) tr (.terminal ρ₁))
    (hreach : Trace.Reachable P conditionInterp tr) :
    Inv ρ₁ ∧ initEnvWF params (.loop .nondet measure inv body md) ρ₁ := by
  obtain ⟨ρ_inner, hdisj, hρ₁⟩ := block_reaches_doneE (.inl hrun)
  have hbrun : StepStmtStarE P evalCmd (.stmts body ρ) tr (.terminal ρ_inner) := by
    rcases hdisj with hterm | ⟨lbl, hexit⟩
    · exact hterm
    · exact absurd hexit (stmts_exitsCoveredByBlocks_noEscapeE evalCmd body hcov ρ lbl ρ_inner)
  have hproj : projectStore ρ.store ρ_inner.store
      = dropVars (Block.definedVars (P := P) (C := CmdT) body true) ρ_inner.store :=
    projectStore_eq_dropVarsE h_cmd (hbodyDefs ρ hwf) (.inl hbrun)
  refine ⟨?_, ?_⟩
  · rw [hρ₁, hproj]
    exact hInv_proj ρ_inner ((hbody ρ hInv (hloopBodyWF ρ hwf)).2 ρ_inner tr
      (.inl hbrun) hreach)
  · rw [hρ₁]
    exact hloopWF ρ ρ_inner tr hwf hbrun

/-- Helper for `while_nondet`: the invariant survives arbitrarily many iterations of a run that
finishes. By strong induction on the length of the derivation. -/
theorem while_nondet_genE
    {measure : Option P.Expr} {inv : List (String × P.Expr)}
    {body : List (Stmt P CmdT)} {md : MetaData P}
    {Inv : Env P → Prop} (params : InitEnvWFParams P)
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : Trace P} {y : P.Ident},
      evalCmd f σ c σ' emitted → σ y = none →
      y ∉ HasVarsImp.definedVars (P := P) c true → σ' y = none)
    (hbodyDefs : ∀ ρ, initEnvWF params (.loop .nondet measure inv body md) ρ →
      ∀ x ∈ Block.definedVars (P := P) (C := CmdT) body true, ρ.store x = none)
    (hloopBodyWF : ∀ ρ, initEnvWF params (.loop .nondet measure inv body md) ρ →
      blockInitEnvWF bparams body ρ)
    (hloopWF : ∀ ρ ρ_inner tr, initEnvWF params (.loop .nondet measure inv body md) ρ →
      StepStmtStarE P evalCmd (.stmts body ρ) tr (.terminal ρ_inner) →
      initEnvWF params (.loop .nondet measure inv body md)
        { ρ_inner with store := projectStore ρ.store ρ_inner.store })
    (hbody : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams Inv body Inv)
    (hcov : Block.exitsCoveredByBlocks (P := P) (CmdT := CmdT) [] body)
    (hInv_proj : PostWF body Inv)
    (ρ₀ ρ' : Env P) (trace : Trace P) (n : Nat)
    (hInv : Inv ρ₀)
    (hwf : initEnvWF params (.loop .nondet measure inv body md) ρ₀)
    (hrunT : ReflTransTraceT (StepStmtE P evalCmd)
      (.stmt (.loop .nondet measure inv body md) ρ₀) trace (.terminal ρ'))
    (hlen : hrunT.len ≤ n) :
    Trace.Reachable P conditionInterp trace → Inv ρ' := by
  induction n generalizing ρ₀ ρ' trace with
  | zero =>
    match hrunT, hlen with
    | .step _ _ _ _ _ _ _, hlen => simp only [ReflTransTraceT.len] at hlen; omega
  | succ n ih =>
    match hrunT, hlen with
    | .step _ _ _ restTr _ .step_loop_nondet_exit hrest, hlen =>
      obtain ⟨hc, _⟩ := Imperative.stepStmtStarE_from_terminal (reflTransTraceT_to_prop hrest)
      injection hc with hρ
      subst hρ
      exact fun _ => hInv
    | .step _ _ _ restTr _ .step_loop_nondet_enter hrest, hlen =>
      simp only [List.nil_append]
      obtain ⟨ρ_mid, tr₁, tr₂, htr, h_block_term, h_loop_rest, hlen_seq⟩ :=
        seqT_reaches_terminalE hrest
      obtain ⟨ρ_x, tr_l, tr_nil, htr2, h_loop_head, h_nil, hlen_cons⟩ :=
        stmtsT_cons_terminalE h_loop_rest
      obtain ⟨htail_nil, htail_cfg⟩ := stmts_nil_runE evalCmd
        (reflTransTraceT_to_prop h_nil)
      subst htail_nil
      have hρx : ρ_x = ρ' := by
        rcases htail_cfg with hcfg | hcfg
        · exact absurd hcfg (by simp)
        · injection hcfg with hρ; exact hρ.symm
      subst ρ_x
      simp only [List.append_nil] at htr2
      rw [htr2] at htr
      rw [htr]
      intro hfull
      obtain ⟨hInv_mid, hwf_mid⟩ := while_nondet_iterE evalCmd initEnvWF blockInitEnvWF bparams
        params h_cmd hbodyDefs hloopBodyWF hloopWF hbody hcov hInv_proj hInv hwf
        (reflTransTraceT_to_prop h_block_term) (Trace.Reachable.left_of_append conditionInterp hfull)
      exact ih ρ_mid ρ' tr_l hInv_mid hwf_mid h_loop_head
        (by simp only [ReflTransTraceT.len] at hlen; omega)
        (Trace.Reachable.right_of_append conditionInterp hfull)

/-- Helper for `while_nondet`: every finite execution of the loop from an entry satisfying the
invariant that the loop's gate admits has valid assertions. By strong induction on the length
of the derivation. -/
theorem while_nondet_prefixE
    {measure : Option P.Expr} {inv : List (String × P.Expr)}
    {body : List (Stmt P CmdT)} {md : MetaData P}
    {Inv : Env P → Prop} (params : InitEnvWFParams P)
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : Trace P} {y : P.Ident},
      evalCmd f σ c σ' emitted → σ y = none →
      y ∉ HasVarsImp.definedVars (P := P) c true → σ' y = none)
    (hbodyDefs : ∀ ρ, initEnvWF params (.loop .nondet measure inv body md) ρ →
      ∀ x ∈ Block.definedVars (P := P) (C := CmdT) body true, ρ.store x = none)
    (hloopBodyWF : ∀ ρ, initEnvWF params (.loop .nondet measure inv body md) ρ →
      blockInitEnvWF bparams body ρ)
    (hloopWF : ∀ ρ ρ_inner tr, initEnvWF params (.loop .nondet measure inv body md) ρ →
      StepStmtStarE P evalCmd (.stmts body ρ) tr (.terminal ρ_inner) →
      initEnvWF params (.loop .nondet measure inv body md)
        { ρ_inner with store := projectStore ρ.store ρ_inner.store })
    (hbody : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams Inv body Inv)
    (hcov : Block.exitsCoveredByBlocks (P := P) (CmdT := CmdT) [] body)
    (hInv_proj : PostWF body Inv) (n : Nat) :
    ∀ (ρ₀ : Env P) (cfg : Config P CmdT) (trace : Trace P)
      (hrunT : ReflTransTraceT (StepStmtE P evalCmd)
        (.stmt (.loop .nondet measure inv body md) ρ₀) trace cfg),
      hrunT.len ≤ n → Inv ρ₀ → initEnvWF params (.loop .nondet measure inv body md) ρ₀ →
      Trace.AssertionsValid P conditionInterp trace := by
  induction n with
  | zero =>
    intro ρ₀ cfg trace hrunT hlen _ _
    match hrunT, hlen with
    | .refl _, _ => exact True.intro
    | .step _ _ _ _ _ _ _, hlen => simp only [ReflTransTraceT.len] at hlen; omega
  | succ n ih =>
    intro ρ₀ cfg trace hrunT hlen hInv hwf
    match hrunT, hlen with
    | .refl _, _ => exact True.intro
    | .step _ _ _ restTr _ .step_loop_nondet_exit hrest, _ =>
      obtain ⟨_, hnil⟩ := Imperative.stepStmtStarE_from_terminal (reflTransTraceT_to_prop hrest)
      subst hnil
      exact True.intro
    | .step _ _ _ restTr _ .step_loop_nondet_enter hrest, hlen =>
      simp only [List.nil_append]
      simp only [ReflTransTraceT.len] at hlen
      have hblock : ∀ tr c, StepStmtStarE P evalCmd
          (.block .none ρ₀.store (.stmts body ρ₀)) tr c →
          Trace.AssertionsValid P conditionInterp tr := by
        intro tr c h
        obtain ⟨inner', h'⟩ := block_run_inner_prefixE h
        exact (hbody ρ₀ hInv (hloopBodyWF ρ₀ hwf)).1 inner' tr h'
      rcases seqT_run_decomposeE hrest with
        ⟨_, _, h1, _⟩ | ⟨ρ₁, tr₁, tr₂, rfl, h1, h2, hlen2⟩ | ⟨_, _, _, h1, _⟩
      · exact hblock _ _ (reflTransTraceT_to_prop h1)
      · refine Trace.AssertionsValid.append_of_reachable_left conditionInterp
          (hblock _ _ (reflTransTraceT_to_prop h1)) fun hreach => ?_
        obtain ⟨hInv₁, hwf₁⟩ := while_nondet_iterE evalCmd initEnvWF blockInitEnvWF bparams
          params h_cmd hbodyDefs hloopBodyWF hloopWF hbody hcov hInv_proj hInv hwf
          (reflTransTraceT_to_prop h1) hreach
        match h2, hlen2 with
        | .refl _, _ => exact True.intro
        | .step _ _ _ _ _ .step_stmts_cons hrest2, hlen2 =>
          simp only [List.nil_append]
          simp only [ReflTransTraceT.len] at hlen2
          rcases seqT_run_decomposeE hrest2 with
            ⟨_, _, h1', hl'⟩ | ⟨ρ₂, tr₂₁, tr₂₂, rfl, h1', h2', hl'⟩ | ⟨_, _, _, h1', hl'⟩
          · exact ih ρ₁ _ _ h1' (by omega) hInv₁ hwf₁
          · obtain ⟨rfl, _⟩ := stmts_nil_runE evalCmd (reflTransTraceT_to_prop h2')
            simpa using ih ρ₁ _ _ h1' (by omega) hInv₁ hwf₁
          · exact ih ρ₁ _ _ h1' (by omega) hInv₁ hwf₁
      · exact hblock _ _ (reflTransTraceT_to_prop h1)

/-- `while (*)`: an invariant the body re-establishes holds when the loop finishes, after any
number of iterations, with nothing learned from a guard. -/
theorem while_nondet (params : InitEnvWFParams P)
    {measure : Option P.Expr} {inv : List (String × P.Expr)}
    {body : List (Stmt P CmdT)} {md : MetaData P} {Inv : Env P → Prop}
    (h_cmd : ∀ {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdT} {emitted : Trace P} {y : P.Ident},
      evalCmd f σ c σ' emitted → σ y = none →
      y ∉ HasVarsImp.definedVars (P := P) c true → σ' y = none)
    (hbodyDefs : ∀ ρ, initEnvWF params (.loop .nondet measure inv body md) ρ →
      ∀ x ∈ Block.definedVars (P := P) (C := CmdT) body true, ρ.store x = none)
    (hloopBodyWF : ∀ ρ, initEnvWF params (.loop .nondet measure inv body md) ρ →
      blockInitEnvWF bparams body ρ)
    (hloopWF : ∀ ρ ρ_inner tr, initEnvWF params (.loop .nondet measure inv body md) ρ →
      StepStmtStarE P evalCmd (.stmts body ρ) tr (.terminal ρ_inner) →
      initEnvWF params (.loop .nondet measure inv body md)
        { ρ_inner with store := projectStore ρ.store ρ_inner.store })
    (hbody : TripleWith (EventLang.imperativeBlockE P CmdT evalCmd blockInitEnvWF)
      conditionInterp bparams Inv body Inv)
    (hcov : Block.exitsCoveredByBlocks (P := P) (CmdT := CmdT) [] body)
    (hInv_proj : PostWF body Inv) :
    TripleWith (EventLang.imperativeE P CmdT evalCmd initEnvWF) conditionInterp params
      Inv (.loop .nondet measure inv body md) Inv := by
  intro ρ₀ hInv hinit
  refine ⟨fun cfg trace hrun => ?_, fun ρ' trace hrun hreach => ?_⟩
  · exact while_nondet_prefixE evalCmd initEnvWF blockInitEnvWF bparams params
      h_cmd hbodyDefs hloopBodyWF hloopWF hbody hcov hInv_proj _ ρ₀ cfg trace
      (reflTransTrace_to_T hrun) (Nat.le_refl _) hInv hinit
  rcases hrun with hterm | ⟨lbl, hexit⟩
  · exact while_nondet_genE evalCmd initEnvWF blockInitEnvWF bparams params
      h_cmd hbodyDefs hloopBodyWF hloopWF hbody hcov hInv_proj
      ρ₀ ρ' trace _ hInv hinit (reflTransTrace_to_T hterm) (Nat.le_refl _) hreach
  · exact absurd hexit (exitsCoveredByBlocks_noEscapeE evalCmd
      (.loop .nondet measure inv body md) hcov ρ₀ lbl ρ')

end Strata.Hoare.Proj

end -- public section
