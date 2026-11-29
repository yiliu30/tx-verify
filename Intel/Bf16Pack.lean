-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Bf16Dpas
public meta import Std.Tactic.BVDecide.Reflect

@[expose] public section

/-!
# Packed BF16 register halves

A 32-bit DPAS source register holds two BF16 values. `Intel.Bf16Decode` and
`Intel.Bf16Dpas` model the values; this module adds the bit-level packing:
`bf16Lo` and `bf16Hi` extract the two halves, `bf16Pair` packs them, and the
round-trip theorems show the two views are inverse. `tlaSlabBf16Packed` is the
slab read directly from packed 32-bit words, and agrees definitionally with
the value-level BF16 slab on the extracted halves.
-/

namespace IntelGpu

/-- The low BF16 half of a packed 32-bit register. -/
def bf16Lo (w : Word) : Bf16 := (w &&& 0xFFFF).truncate 16

/-- The high BF16 half of a packed 32-bit register. -/
def bf16Hi (w : Word) : Bf16 := ((w >>> 16) &&& 0xFFFF).truncate 16


/-! ## Kernel-checked packed-half roundtrips -/

theorem zeroExtend_truncate16 (x : Word) (h : x.toNat < 2 ^ 16) :
    (x.truncate 16).zeroExtend 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt h]

theorem word_ext_halves (x y : Word) (h0 : x &&& 0xFFFF = y &&& 0xFFFF)
    (h1 : x >>> 16 = y >>> 16) : x = y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  by_cases h : i < 16
  · have hx := congrArg (fun w => w.getLsbD i) h0
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, mask16_getLsbD i,
        show decide (i < 16) = true by simp [h]] at hx
    simpa using hx
  · have hx := congrArg (fun w => w.getLsbD (i - 16)) h1
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
        show 16 + (i - 16) = i by omega] at hx
    exact hx

theorem pair_pack_eq (w : Word) :
    (w &&& 0xFFFF) ||| (((w >>> 16) &&& 0xFFFF) <<< 16) = w := by
  refine word_ext_halves _ w ?_ ?_
  · rw [and_or_shift_land16]
  · rw [or_shift_ushr16, and_mask16_of_lt _ (by
      rw [BitVec.toNat_ushiftRight]
      have h16 : (2 : Nat) ^ 16 = 65536 := by decide
      rw [Nat.shiftRight_eq_div_pow]
      omega)]

theorem bf16Lo_pair (lo hi : Bf16) : bf16Lo (bf16Pair lo hi) = lo := by
  unfold bf16Lo
  rw [bf16Pair_low]
  exact truncate_zeroExtend lo

theorem bf16Hi_pair (lo hi : Bf16) : bf16Hi (bf16Pair lo hi) = hi := by
  unfold bf16Hi
  rw [bf16Pair_high]
  exact truncate_zeroExtend hi

theorem bf16Pair_lo_hi (w : Word) : bf16Pair (bf16Lo w) (bf16Hi w) = w := by
  unfold bf16Pair bf16Lo bf16Hi
  rw [show ((w &&& 0xFFFF).truncate 16).zeroExtend 32 = w &&& 0xFFFF from
        zeroExtend_truncate16 _ (by
          rw [BitVec.toNat_and]
          have h255 : BitVec.toNat (65535 : Word) = 65535 := by decide
          rw [h255]
          have h2 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
          rw [h2, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)),
      show (((w >>> 16) &&& 0xFFFF).truncate 16).zeroExtend 32 = (w >>> 16) &&& 0xFFFF from
        zeroExtend_truncate16 _ (by
          rw [BitVec.toNat_and]
          have h255 : BitVec.toNat (65535 : Word) = 65535 := by decide
          rw [h255]
          have h2 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
          rw [h2, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide))]
  exact pair_pack_eq w

/-- A DPAS slab read directly from packed 32-bit source words. -/
def tlaSlabBf16Packed (A B : Nat → Nat → Word) (C : Nat → Nat → Word)
    (m n : Nat) : Word :=
  C m n + dpasSlab 16 (fun m k => bf16Word (bf16Lo (A m k)))
    (fun k n => bf16Word (bf16Lo (B k n))) m n

theorem tlaSlabBf16Packed_eq (A B : Nat → Nat → Word) (C : Nat → Nat → Word)
    (m n : Nat) :
    tlaSlabBf16Packed A B C m n =
      C m n + dpasSlab 16 (fun m k => bf16Word (bf16Lo (A m k)))
        (fun k n => bf16Word (bf16Lo (B k n))) m n := rfl

/-- Sixteen `1.0 * 1.0` products from packed `(1.0, 1.0)` registers. -/
theorem tlaSlabBf16Packed_ones :
    tlaSlabBf16Packed (fun _ _ => 0x3F803F80) (fun _ _ => 0x3F803F80)
      (fun _ _ => 0) 0 0 = 262144 := by
  decide

end IntelGpu
