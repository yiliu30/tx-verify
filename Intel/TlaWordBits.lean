-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Asm

@[expose] public section

/-!
# Kernel-checked 16-bit half-word algebra

The word moves of the P repack place a 16-bit value in the low or high half
of a dword. This module proves the mask/shift identities those moves need
without `bv_decide`, so the word-move lemmas carry no native-certificate
axioms:

* `ushr16_land`, `and16_ushr16`: a value shifted right by 16 fits in the low
  half, and a masked value shifted right by 16 is zero;
* `shift16_and16`: a masked value shifted left by 16 has no low-half bits;
* `or_shift_ushr16`: a low half OR'd with a high half, shifted right by 16,
  is the high half;
* `and_or_shift_land16`: the same word, masked to the low half, is the low
  half.

The mask is also provided in the three numeral forms Lean produces
(`0xFFFF`, `(65535 : Nat) : Word`, `BitVec.ofNat 32 65535`), because those
appear syntactically distinct even though they are equal.
-/

namespace IntelGpu

theorem mask16_ofNat : (0xFFFF : Word) = BitVec.allOnes 32 >>> 16 := by decide
theorem mask16_natCast : ((65535 : Nat) : Word) = BitVec.allOnes 32 >>> 16 := by decide
theorem mask16_ofNatLit : (BitVec.ofNat 32 65535) = BitVec.allOnes 32 >>> 16 := by decide

/-- Bit `j` of the 16-bit mask. -/
theorem mask16_getLsbD (j : Nat) : (0xFFFF : Word).getLsbD j = decide (j < 16) := by
  change (BitVec.ofNat 32 65535).getLsbD j = decide (j < 16)
  rw [BitVec.getLsbD_ofNat]
  have h16 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h16, Nat.testBit_two_pow_sub_one]
  by_cases h : j < 16
  · have h32 : decide (j < 32) = true := by simp; omega
    simp [h32, h]
  · by_cases h32 : j < 32
    · have h32' : decide (j < 32) = true := by simp [h32]
      simp [h32', h]
    · have h32' : decide (j < 32) = false := by simp; omega
      simp [h32', h]

theorem and16_ushr16 (x : Word) : (x &&& 0xFFFF) >>> 16 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_and]
  have hM : (0xFFFF : Word).toNat = 65535 := by decide
  change (x.toNat &&& (0xFFFF : Word).toNat) >>> 16 = (0#32 : Word).toNat
  rw [hM]
  change (x.toNat &&& 65535) >>> 16 = 0
  have h16 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h16, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))

theorem shift16_and16 (x : Word) : ((x &&& 0xFFFF) <<< 16) &&& 0xFFFF = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_and]
  have hM : (0xFFFF : Word).toNat = 65535 := by decide
  change ((x.toNat &&& (0xFFFF : Word).toNat) <<< 16 % 2 ^ 32) &&& (0xFFFF : Word).toNat
    = (0#32 : Word).toNat
  rw [hM]
  change ((x.toNat &&& 65535) <<< 16 % 2 ^ 32) &&& 65535 = 0
  have h16 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h16, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  omega

theorem shift16_and16_ones (x : Word) :
    ((x &&& (BitVec.allOnes 32 >>> 16)) <<< 16) &&& (BitVec.allOnes 32 >>> 16) = 0#32 := by
  simp only [← mask16_ofNat, ← mask16_natCast]
  exact shift16_and16 x

theorem or_shift_ushr16_ones (x y : Word) :
    ((x &&& (BitVec.allOnes 32 >>> 16)) |||
        ((y &&& (BitVec.allOnes 32 >>> 16)) <<< 16)) >>> 16
      = y &&& (BitVec.allOnes 32 >>> 16) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_ushiftRight,
      BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_shiftLeft,
      Nat.add_sub_cancel_left 16 i,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes,
      ← BitVec.getLsbD_eq_getElem hi,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  by_cases hi16 : i < 16
  · have h1 : decide (16 + i < 32) = true := by simp; omega
    have h2 : decide (32 + i < 32) = false := by simp
    have h3 : decide (16 + i < 16) = false := by simp
    have h5 : 16 + (16 + i) = 32 + i := by omega
    rw [h5]
    simp only [h1, h2, h3, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false, Bool.true_or, Bool.false_or]
  · have h1 : decide (16 + i < 32) = false := by
      have h : ¬(16 + i < 32) := by omega
      simp [h]
    have h2 : decide (32 + i < 32) = false := by simp
    have h5 : 16 + (16 + i) = 32 + i := by omega
    rw [h5]
    simp only [h1, h2, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false, Bool.true_or, Bool.false_or]

theorem or_shift_ushr16 (x y : Word) :
    ((x &&& 0xFFFF) ||| ((y &&& 0xFFFF) <<< 16)) >>> 16 = y &&& 0xFFFF := by
  simp only [mask16_ofNat, mask16_natCast]
  exact or_shift_ushr16_ones x y

theorem and_or_shift_land16 (a b : Word) :
    (a &&& 0xFFFF ||| (b &&& 0xFFFF) <<< 16) &&& 0xFFFF = a &&& 0xFFFF := by
  simp only [mask16_ofNat, mask16_natCast]
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_self,
    shift16_and16_ones, BitVec.or_zero]

theorem ushr16_land (x : Word) : x >>> 16 &&& 0xFFFF = x >>> 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have hM : (0xFFFF : Word).toNat = 65535 := by decide
  change (x.toNat >>> 16) &&& (0xFFFF : Word).toNat = x.toNat >>> 16
  rw [hM]
  change (x.toNat >>> 16) &&& 65535 = x.toNat >>> 16
  have h16 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h16, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : x.toNat >>> 16 < 2 ^ 16 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hx : x.toNat < 2 ^ 32 := x.isLt
    omega
  exact Nat.mod_eq_of_lt hlt

end IntelGpu
