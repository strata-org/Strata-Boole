/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataBoole.MetaVerifier
import StrataBoole.HoareLogic.Pipeline
import Smt

/-! # Conditions that are read whatever they contain

A hypothesis the lifting leaves in the model keeps the whole goal there, and `smt` then reads
none of it. The programs below have the three shapes that did this: a remainder or a division
whose divisor is not known to be non-zero, a function applied to its argument, and a quantifier
that stands for a Boolean. -/

namespace Strata.BooleTest.TotalLift

def divisorPgm : StrataDDM.Program :=
#strata
program Boole;

type Poly;
function p () : int;
function quot (x : int, n : int) : int { x div n }
function box (x : int) : Poly;

axiom [p_pos]: p() > 1;

procedure Reduce (a : int, q : Poly) returns (r : int)
spec {
  requires [given]: a mod p() == 1;
  requires [boxed]: box(a div p()) == q;
  ensures [res]: r == a mod p();
  ensures [small]: a mod p() < p();
  ensures [same]: box(a div p()) == q;
}
{
  r := 1;
};

procedure Unknown (a : int, b : int) returns (r : int)
spec {
  ensures [res]: r == a mod b;
  ensures [whole]: b > 0 ==> b * (a div b) + r == a;
  ensures [body]: quot(a, b) == a div b;
}
{
  var t : bool;
  t := quot(a, b) == a div b;
  assert [assigned]: t;
  r := a mod b;
};
#end

boole_reflect divisorPgm

/--
trace: case res
Poly : Type
inst : Nonempty Poly
p : Int
Int.Mod : Int → Int → Int
box : Int → Poly
Int.Div quot : Int → Int → Int
a : Int
q : Poly
hgiven : (if p = 0 then Int.Mod a 0 else a % p) = 1
hboxed : box (if p = 0 then Int.Div a 0 else a / p) = q
p_pos : p > 1
quot_def : ∀ (x n : Int), quot x n = if n = 0 then Int.Div x 0 else x / n
⊢ 1 = if p = 0 then Int.Mod a 0 else a % p

case small
Poly : Type
inst : Nonempty Poly
p : Int
Int.Mod : Int → Int → Int
box : Int → Poly
Int.Div quot : Int → Int → Int
a : Int
q : Poly
hgiven : (if p = 0 then Int.Mod a 0 else a % p) = 1
hboxed : box (if p = 0 then Int.Div a 0 else a / p) = q
p_pos : p > 1
quot_def : ∀ (x n : Int), quot x n = if n = 0 then Int.Div x 0 else x / n
⊢ (if p = 0 then Int.Mod a 0 else a % p) < p
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
theorem reduce_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple divisorPgm_ast params "Reduce" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals smt [*]

/--
trace: case assigned
p : Int
quot Int.Div : Int → Int → Int
a b : Int
p_pos : p > 1
quot_def : ∀ (x n : Int), quot x n = if n = 0 then Int.Div x 0 else x / n
t : Bool
⊢ quot a b = if b = 0 then Int.Div a 0 else a / b

case whole
p : Int
quot Int.Div Int.Mod : Int → Int → Int
a b : Int
p_pos : p > 1
quot_def : ∀ (x n : Int), quot x n = if n = 0 then Int.Div x 0 else x / n
t : Bool
⊢ b > 0 → (b * (a / b) + if b = 0 then Int.Mod a 0 else a % b) = a

case body
p : Int
quot Int.Div : Int → Int → Int
a b : Int
p_pos : p > 1
quot_def : ∀ (x n : Int), quot x n = if n = 0 then Int.Div x 0 else x / n
t : Bool
⊢ quot a b = if b = 0 then Int.Div a 0 else a / b
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
theorem unknown_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple divisorPgm_ast params "Unknown" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals grind [Int.mul_ediv_add_emod]

def appliedPgm : StrataDDM.Program :=
#strata
program Boole;

type Poly;
function shr (x : int, s : int) : int;
function pow2 (n : int) : int;
function unbox (x : Poly) : int;

axiom [shr_is_div]: forall x : int :: forall s : int :: { shr(x, s) }
  (fun d : int => (fun d1 : int => (fun d2 : int => d <= d1 && d1 < d2)(128))(s))(0) ==>
    shr(x, s) == x div pow2(s);

procedure Shift (x : int, y : Poly) returns (r : int)
spec {
  requires [two]: pow2(1) == 2;
  requires [val]: (fun z : Poly => unbox(z) == x)(y);
  ensures [half]: r == x div 2;
  ensures [read]: unbox(y) == x;
}
{
  r := shr(x, 1);
};
#end

boole_reflect appliedPgm

/--
trace: case half
Poly : Type
inst : Nonempty Poly
pow2 : Int → Int
unbox : Poly → Int
shr Int.Div : Int → Int → Int
x : Int
y : Poly
htwo : pow2 1 = 2
hval : unbox y = x
shr_is_div : ∀ (v v_1 : Int), 0 ≤ v_1 ∧ v_1 < 128 → shr v v_1 = if pow2 v_1 = 0 then Int.Div v 0 else v / pow2 v_1
⊢ shr x 1 = x / 2
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
theorem shift_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple appliedPgm_ast params "Shift" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals grind

def quantPgm : StrataDDM.Program :=
#strata
program Boole;

type Poly;
type Ty;
function has_type (t : Ty, x : Poly) : bool;
function boxed (t : Ty, s : Sequence Poly) : Poly;
function seq_ty (t : Ty) : Ty;
function len (t : Ty) : int;

axiom [seq_case]: forall t : Ty :: forall s : Sequence Poly :: { has_type(seq_ty(t), boxed(t, s)) }
  has_type(seq_ty(t), boxed(t, s)) <==>
    (0 <= len(t) ==> Sequence.length(s) == len(t)) &&
    (forall i : int :: { Sequence.select!(s, i) }
      0 <= i && i < Sequence.length(s) ==> has_type(t, Sequence.select!(s, i)));

procedure Elem (t : Ty, s : Sequence Poly, b : bool) returns (r : bool)
spec {
  requires [typed]: has_type(seq_ty(t), boxed(t, s));
  requires [nonempty]: 0 < Sequence.length(s);
  requires [flag]: b == (exists x : Poly :: has_type(t, x));
  ensures [elem]: has_type(t, Sequence.select!(s, 0));
  ensures [found]: r;
}
{
  r := b;
};
#end

boole_reflect quantPgm

/--
trace: case elem
Ty Sequence_Poly Poly : Type
inst✝¹ : Nonempty Ty
inst✝ : Nonempty Sequence_Poly
inst : Nonempty Poly
has_type : Ty → Poly → Bool
seq_ty : Ty → Ty
boxed : Ty → Sequence_Poly → Poly
Sequence.length : Sequence_Poly → Int
len : Ty → Int
Sequence.select! : Sequence_Poly → Int → Poly
t : Ty
s : Sequence_Poly
b : Bool
htyped : has_type (seq_ty t) (boxed t s) = true
hnonempty : 0 < Sequence.length s
hflag : b = true ↔ ∃ v, has_type t v = true
seq_case :
  ∀ (v : Ty) (v_1 : Sequence_Poly),
    has_type (seq_ty v) (boxed v v_1) = true ↔
      (0 ≤ len v → Sequence.length v_1 = len v) ∧
        ∀ (v_2 : Int), 0 ≤ v_2 ∧ v_2 < Sequence.length v_1 → has_type v (Sequence.select! v_1 v_2) = true
s_length : 0 ≤ Sequence.length s
⊢ has_type t (Sequence.select! s 0) = true

case found
Ty Sequence_Poly Poly : Type
inst✝¹ : Nonempty Ty
inst✝ : Nonempty Sequence_Poly
inst : Nonempty Poly
has_type : Ty → Poly → Bool
seq_ty : Ty → Ty
boxed : Ty → Sequence_Poly → Poly
Sequence.length : Sequence_Poly → Int
len : Ty → Int
Sequence.select! : Sequence_Poly → Int → Poly
t : Ty
s : Sequence_Poly
b : Bool
htyped : has_type (seq_ty t) (boxed t s) = true
hnonempty : 0 < Sequence.length s
hflag : b = true ↔ ∃ v, has_type t v = true
seq_case :
  ∀ (v : Ty) (v_1 : Sequence_Poly),
    has_type (seq_ty v) (boxed v v_1) = true ↔
      (0 ≤ len v → Sequence.length v_1 = len v) ∧
        ∀ (v_2 : Int), 0 ≤ v_2 ∧ v_2 < Sequence.length v_1 → has_type v (Sequence.select! v_1 v_2) = true
s_length : 0 ≤ Sequence.length s
⊢ b = true
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
theorem elem_contract (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple quantPgm_ast params "Elem" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals smt [*]

/-- info: 'Strata.BooleTest.TotalLift.reduce_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reduce_contract
/-- info: 'Strata.BooleTest.TotalLift.unknown_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unknown_contract
/-- info: 'Strata.BooleTest.TotalLift.shift_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shift_contract
/-- info: 'Strata.BooleTest.TotalLift.elem_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elem_contract


/-! ## A quantified guard that does not hold

In the `else` branch the guard is false, and it is read as the negation of the quantified
formula. -/

def falseGuardPgm : StrataDDM.Program :=
#strata
program Boole;

procedure Below (n : int) returns (r : int)
spec {
  ensures [res]: r == 2 || (exists i : int :: i < n);
}
{
  if (forall i : int :: i >= n) { r := 2; } else { r := 3; }
};
#end

boole_reflect falseGuardPgm

/--
trace: case else.res
n : Int
hguard : ¬∀ (v : Int), v ≥ n
⊢ 3 = 2 ∨ ∃ v, v < n
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Procedure.contractTriple falseGuardPgm_ast params "Below" := by
  hoare_contract
  all_goals hoare_vcs
  all_goals hoare_lift
  trace_state
  all_goals smt [*]

end Strata.BooleTest.TotalLift
