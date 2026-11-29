-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32Decode

@[expose] public section

/-!
# FP32 multiply significand

Second step of the FP32 ALU plan: the exact product of two normal
significands and the normalization shift. The 24-bit significands multiply
to a 46-48 bit integer; shifting by 23 or 24 brings it to `[2^23, 2^25)`,
ready for round-to-nearest-even.
-/

namespace IntelGpu

/-- The 24-bit significand (implicit leading one plus fraction). -/
def f32Sig (x : Word) : Nat := 2 ^ 23 + f32Frac x

theorem f32Sig_bounds (x : Word) :
    2 ^ 23 ≤ f32Sig x ∧ f32Sig x < 2 ^ 24 := by
  constructor
  · unfold f32Sig
    omega
  · unfold f32Sig
    have h := f32Frac_lt x
    omega

/-- The exact product significand. -/
def fpMulSig (a b : Word) : Nat := f32Sig a * f32Sig b

theorem fpMulSig_bounds (a b : Word) :
    2 ^ 46 ≤ fpMulSig a b ∧ fpMulSig a b < 2 ^ 48 := by
  obtain ⟨ha1, ha2⟩ := f32Sig_bounds a
  obtain ⟨hb1, hb2⟩ := f32Sig_bounds b
  constructor
  · unfold fpMulSig
    have h := Nat.mul_le_mul ha1 hb1
    rw [show 2 ^ 23 * 2 ^ 23 = 2 ^ 46 by decide] at h
    exact h
  · unfold fpMulSig
    have h1 := Nat.mul_lt_mul_of_pos_right ha2 (by omega : 0 < f32Sig b)
    have h2 := Nat.mul_lt_mul_of_pos_left hb2 (by omega : 0 < 2 ^ 24)
    have h := Nat.lt_trans h1 h2
    rw [show 2 ^ 24 * 2 ^ 24 = 2 ^ 48 by decide] at h
    exact h

/-- The normalization shift: 23 for a 47-bit product, 24 for 48 bits. -/
def fpMulShift (p : Nat) : Nat := if p < 2 ^ 47 then 23 else 24

theorem fpMulShift_bounds (p : Nat) (h1 : 2 ^ 46 ≤ p) (h2 : p < 2 ^ 48) :
    2 ^ 23 ≤ p >>> fpMulShift p ∧ p >>> fpMulShift p < 2 ^ 25 := by
  unfold fpMulShift
  by_cases h : p < 2 ^ 47
  · simp [h, Nat.shiftRight_eq_div_pow]
    constructor
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 23)]
      rw [show 2 ^ 23 * 2 ^ 23 = 2 ^ 46 by decide]
      exact h1
    · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 23)]
      exact Nat.lt_of_lt_of_le h (by decide : 2 ^ 47 ≤ 2 ^ 25 * 2 ^ 23)
  · simp [h, Nat.shiftRight_eq_div_pow]
    constructor
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 24)]
      rw [show 2 ^ 24 * 2 ^ 23 = 2 ^ 47 by decide]
      exact Nat.le_of_not_lt h
    · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 24)]
      exact Nat.lt_of_lt_of_le h2 (by decide : 2 ^ 48 ≤ 2 ^ 25 * 2 ^ 24)

end IntelGpu
