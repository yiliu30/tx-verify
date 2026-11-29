-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaBf16HalfUp
public meta import Std.Tactic.BVDecide.Reflect

@[expose] public section

/-!
# Half-ulp bound for the P rounding

The P conversion adds `0x8000` to the FP32 word and keeps the high 16 bits.
On the 24-bit significand (`2^23 + mantissa`) this is a round-to-multiple of
`2^16`; the result stays within half an ulp (`0x8000`) of the input:

* `halfUpRoundBits_upper`: `r <= m + 0x8000`,
* `halfUpRoundBits_lower`: `m <= r + 0x8000`,
* `halfUpRoundBits_low_zero`: `r` has zero low 16 bits.

This is the exact-integer core of the float-valued half-ulp bound; the
exponent scaling and the carry to the next binade are separate.
-/

namespace IntelGpu

/-- The rounded 24-bit significand, in a 25-bit accumulator. -/
def halfUpRoundBits (m : BitVec 24) : BitVec 25 :=
  (((m.zeroExtend 25) + 0x8000) >>> 16) <<< 16

theorem halfUpRoundBits_toNat' (m : BitVec 24) :
    (halfUpRoundBits m).toNat =
      ((m.zeroExtend 25).toNat + 32768) / 2 ^ 16 * 2 ^ 16 := by
  unfold halfUpRoundBits
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add]
  have h25 : BitVec.toNat (0x8000 : BitVec 25) = 32768 := by decide
  rw [h25, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hm : (m.zeroExtend 25).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := m.isLt; omega)]
    exact m.isLt
  have hlt : (m.zeroExtend 25).toNat + 32768 < 2 ^ 25 := by
    have h24 : (2 : Nat) ^ 24 = 16777216 := by decide
    have h25' : (2 : Nat) ^ 25 = 33554432 := by decide
    omega
  rw [Nat.mod_eq_of_lt hlt]
  have hmul : ((m.zeroExtend 25).toNat + 32768) / 2 ^ 16 * 2 ^ 16 < 2 ^ 25 := by
    have := Nat.div_mul_le_self ((m.zeroExtend 25).toNat + 32768) (2 ^ 16)
    omega
  exact Nat.mod_eq_of_lt hmul

/-- Rounding down to the `2^16` grid never exceeds the shifted value. -/
theorem halfUpRoundBits_upper (m : BitVec 24) :
    halfUpRoundBits m ≤ m.zeroExtend 25 + 0x8000 := by
  rw [BitVec.le_def]
  rw [halfUpRoundBits_toNat', BitVec.toNat_add]
  have h25 : BitVec.toNat (0x8000 : BitVec 25) = 32768 := by decide
  rw [h25]
  have hm : (m.zeroExtend 25).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := m.isLt; omega)]
    exact m.isLt
  have hlt : (m.zeroExtend 25).toNat + 32768 < 2 ^ 25 := by
    have h24 : (2 : Nat) ^ 24 = 16777216 := by decide
    have h25' : (2 : Nat) ^ 25 = 33554432 := by decide
    omega
  rw [Nat.mod_eq_of_lt hlt]
  have := Nat.div_mul_le_self ((m.zeroExtend 25).toNat + 32768) (2 ^ 16)
  omega

/-- The rounded value is within half a grid step below the input. -/
theorem halfUpRoundBits_lower (m : BitVec 24) :
    m.zeroExtend 25 ≤ halfUpRoundBits m + 0x8000 := by
  rw [BitVec.le_def]
  rw [BitVec.toNat_add]
  have h25 : BitVec.toNat (0x8000 : BitVec 25) = 32768 := by decide
  rw [h25, halfUpRoundBits_toNat']
  have hm : (m.zeroExtend 25).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := m.isLt; omega)]
    exact m.isLt
  have hA : (m.zeroExtend 25).toNat + 32768 < 2 ^ 25 := by
    have h24 : (2 : Nat) ^ 24 = 16777216 := by decide
    have h25' : (2 : Nat) ^ 25 = 33554432 := by decide
    omega
  have hk : ((m.zeroExtend 25).toNat + 32768) / 2 ^ 16 * 2 ^ 16 + 32768 < 2 ^ 25 := by
    have := Nat.div_mul_le_self ((m.zeroExtend 25).toNat + 32768) (2 ^ 16)
    have h25' : (2 : Nat) ^ 25 = 33554432 := by decide
    omega
  rw [Nat.mod_eq_of_lt hk]
  have := Nat.div_add_mod ((m.zeroExtend 25).toNat + 32768) (2 ^ 16)
  have h16 : (2 : Nat) ^ 16 = 65536 := by decide
  omega

/-- The rounded value has zero low 16 bits. -/
theorem halfUpRoundBits_low_zero (m : BitVec 24) :
    halfUpRoundBits m &&& 0xFFFF = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, halfUpRoundBits_toNat']
  have h255 : BitVec.toNat (0xFFFF : BitVec 25) = 65535 := by decide
  rw [h255]
  have h16 : (2 : Nat) ^ 16 = 65536 := by decide
  have h2 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h2, Nat.and_two_pow_sub_one_eq_mod]
  have h0 : BitVec.toNat (0 : BitVec 25) = 0 := by decide
  rw [h0]
  omega

end IntelGpu
