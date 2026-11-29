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

theorem f32Sign_encodeF32Normal (sign : Bool) (e f : Nat)
    (he : e ≤ 255) (hf : f < 2 ^ 23) :
    f32Sign (encodeF32Normal sign e f) = sign := by
  unfold f32Sign
  have hbound : e * 2 ^ 23 + f < 2 ^ 31 := by
    have hle : e * 2 ^ 23 ≤ 255 * 2 ^ 23 := Nat.mul_le_mul_right _ he
    have h255 : 255 * 2 ^ 23 = 2 ^ 31 - 2 ^ 23 := by decide
    omega
  have hval : ((encodeF32Normal sign e f >>> 31) &&& 1) =
      (if sign then 1#32 else 0#32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
      encodeF32Normal_toNat sign e f he hf, Nat.shiftRight_eq_div_pow]
    have hone : BitVec.toNat (1 : Word) = 1 := by decide
    rw [hone]
    by_cases h : sign
    · simp [h]
      have hdiv : (1 * 2 ^ 31 + e * 2 ^ 23 + f) / 2 ^ 31 = 1 := by
        rw [show (1 * 2 ^ 31 + e * 2 ^ 23 + f) =
          ((e * 2 ^ 23 + f) + 1 * 2 ^ 31) by omega]
        rw [Nat.add_mul_div_right (e * 2 ^ 23 + f) 1 (by decide : 0 < 2 ^ 31)]
        rw [Nat.div_eq_of_lt hbound, Nat.zero_add]
      rw [hdiv]
    · simp [h]
      have hb : e * 8388608 + f < 2147483648 := by
        omega
      rw [Nat.div_eq_of_lt hb]
  rw [hval]
  by_cases h : sign <;> simp [h]

theorem f32Exp_encodeF32Normal (sign : Bool) (e f : Nat)
    (he : e ≤ 255) (hf : f < 2 ^ 23) :
    f32Exp (encodeF32Normal sign e f) = e := by
  unfold f32Exp
  rw [word_exp_toNat, encodeF32Normal_toNat sign e f he hf]
  have hdiv1 : ((2 ^ 8 + e) * 2 ^ 23 + f) / 2 ^ 23 = 2 ^ 8 + e := by
    rw [Nat.add_comm ((2 ^ 8 + e) * 2 ^ 23) f]
    rw [Nat.add_mul_div_right f (2 ^ 8 + e) (by decide : 0 < 2 ^ 23)]
    rw [Nat.div_eq_of_lt hf, Nat.zero_add]
  have hmod : (2 ^ 8 + e) % 256 = e := by
    have hpow : (2 ^ 8 : Nat) = 256 := by decide
    rw [show (2 ^ 8 + e) = e + 1 * 256 by omega]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  by_cases h : sign
  · rw [if_pos h]
    rw [show (1 * 2 ^ 31 + e * 2 ^ 23 + f) = ((2 ^ 8 + e) * 2 ^ 23 + f) by omega]
    rw [hdiv1, hmod]
  · rw [if_neg h]
    rw [show (0 * 2 ^ 31 + e * 2 ^ 23 + f) = (e * 2 ^ 23 + f) by omega]
    rw [show (e * 2 ^ 23 + f) = ((0 + e) * 2 ^ 23 + f) by omega]
    rw [show ((0 + e) * 2 ^ 23 + f) / 2 ^ 23 % 256 = e from by
      rw [Nat.add_comm ((0 + e) * 2 ^ 23) f]
      rw [Nat.add_mul_div_right f (0 + e) (by decide : 0 < 2 ^ 23)]
      rw [Nat.div_eq_of_lt hf, Nat.zero_add]
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]]

end IntelGpu

