/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

open Strata

/-
Near-upstream anchors:
- Source: dalek-lite `curve25519-dalek/src/specs/field_specs.rs`
  `FieldElement51` is a 5-limb 255-bit field element:
    pub struct FieldElement51 { pub(crate) limbs: [u64; 5] }
  Every dalek spec function accesses struct fields directly:
    pub open spec fn u64_5_bounded(limbs: [u64; 5], bit_limit: u64) -> bool {
        forall|i: int| 0 <= i < 5 ==> limbs[i] < (1u64 << bit_limit)
    }
    pub open spec fn spec_add_fe51_limbs(a: &FieldElement51, b: &FieldElement51)
        -> FieldElement51 {
        FieldElement51 { limbs: [a.limbs[0] + b.limbs[0], ..., a.limbs[4] + b.limbs[4]] }
    }
  `edwards_specs.rs` uses `.X`, `.Y`, `.Z`, `.T` fields on `EdwardsPoint`.
- Struct declarations, named/positional literals, typed selectors, and field
  updates are covered by `struct_declaration.lean`.
- Remaining gap: fixed-size `[T; N]` fields, Array literal syntax `[x, y, z, ...]` (#15)
  and Rust-style `.field` syntax.
-/

private def structFieldAccessSeed : StrataDDM.Program :=
#strata
program Boole;

type Array := Map int int;
struct FieldElement51 {limbs: Array};

function fe_bounded(fe: FieldElement51, bit_limit: int) : bool;
axiom (∀ fe: FieldElement51, bit_limit: int .
   fe_bounded(fe, bit_limit) <==> (∀ i : int . 0 <= i && i < 5
    ==> fe->limbs:Array[i] < bit_limit));

procedure fe_add_seed(a: FieldElement51, b: FieldElement51) returns (r: FieldElement51)
spec {
  requires fe_bounded(a, 2251799813685248);  // 2^51
  requires fe_bounded(b, 2251799813685248);
  ensures [bounded]: fe_bounded(r, 4503599627370496);  // 2^52
}
{
  var arr : Array;
  arr := arr[0 := a->limbs:Array[0] + b->limbs:Array[0]];
  arr := arr[1 := a->limbs:Array[1] + b->limbs:Array[1]];
  arr := arr[2 := a->limbs:Array[2] + b->limbs:Array[2]];
  arr := arr[3 := a->limbs:Array[3] + b->limbs:Array[3]];
  arr := arr[4 := a->limbs:Array[4] + b->limbs:Array[4]];

  r := new FieldElement51{limbs := arr};
};
#end

/--info:
Obligation: bounded
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" structFieldAccessSeed (options := .quiet)
