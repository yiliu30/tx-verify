-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32MulRound

@[expose] public section

/-!
# FP32 normal encoding

The normal-value encoder packs sign, exponent and fraction by addition of
disjoint fields. The `toNat` formula and the fraction roundtrip are the
first half of the decode/encode inverse needed for the multiply result.
-/

namespace IntelGpu

/-- Pack a normal FP32 value (sign, biased exponent, fraction). -/
def encodeF32Normal (sign : Bool) (e f : Nat) : Word :=
  (if sign then 0x80000000 else 0) + BitVec.ofNat 32 e * 0x800000 +
    BitVec.ofNat 32 f

theorem encodeF32Normal_toNat (sign : Bool) (e f : Nat)
    (he : e ≤ 255) (hf : f < 2 ^ 23) :
    (encodeF32Normal sign e f).toNat =
      (if sign then 1 else 0) * 2 ^ 31 + e * 2 ^ 23 + f := by
  unfold encodeF32Normal
  have h800000 : BitVec.toNat (0x800000 : Word) = 2 ^ 23 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul]
  simp only [BitVec.toNat_ofNat, h800000]
  by_cases h : sign
  · simp [h]
    omega
  · simp [h]
    omega

theorem f32Frac_encodeF32Normal (sign : Bool) (e f : Nat)
    (he : e ≤ 255) (hf : f < 2 ^ 23) :
    f32Frac (encodeF32Normal sign e f) = f := by
  unfold f32Frac
  rw [word_mant_toNat, encodeF32Normal_toNat sign e f he hf]
  have hf8 : f < 8388608 := by
    have hpow : (2 ^ 23 : Nat) = 8388608 := by decide
    omega
  by_cases h : sign
  · rw [if_pos h]
    rw [show (1 * 2 ^ 31 + e * 2 ^ 23 + f) = (2 ^ 8 + e) * 2 ^ 23 + f by omega]
    rw [show (2 ^ 23 : Nat) = 8388608 by decide]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hf8]
  · rw [if_neg h]
    rw [show (0 * 2 ^ 31 + e * 2 ^ 23 + f) = e * 2 ^ 23 + f by omega]
    rw [show (2 ^ 23 : Nat) = 8388608 by decide]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hf8]

end IntelGpu
