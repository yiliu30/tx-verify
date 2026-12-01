-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalMixedValue

@[expose] public section

/-!
# The subnormal-times-subnormal product

Two subnormal operands: the exact product is `fa * fb * 2^-298`, which is
`(2 * fa * fb) / 2^150` on the `2^-149` grid. The rounding keeps the
fraction times `2^150` within `2^149` of `2 * fa * fb`, and the encoded
word is within `2^-150` of the exact product value.
-/

namespace IntelGpu

/-- The rounded sub-subnormal product fraction. -/
def f32SubMulSubFrac (a b : Word) : Nat :=
  roundShiftEven (2 * f32Frac a * f32Frac b) 150

/-- The encoded sub-subnormal product word. -/
def f32SubMulSubWord (s : Bool) (a b : Word) : Word :=
  encodeF32Normal s 0 (f32SubMulSubFrac a b)

/-- The encoded word carries the fraction over `2^149`. -/
theorem f32SubValue_f32SubMulSubWord (a b : Word) (s : Bool)
    (hf : f32SubMulSubFrac a b < 2 ^ 23) :
    f32SubValue (f32SubMulSubWord s a b) =
      (f32SubMulSubFrac a b : Rat) / (2 : Rat) ^ 149 :=
  f32SubValue_encode s (f32SubMulSubFrac a b) hf

/-- The scaled sub-subnormal fraction is within half a grid unit. -/
theorem f32SubMulSubFrac_scaled_half (a b : Word) :
    f32SubMulSubFrac a b * 2 ^ 150 ≤ 2 * f32Frac a * f32Frac b + 2 ^ 149 ∧
      2 * f32Frac a * f32Frac b ≤ f32SubMulSubFrac a b * 2 ^ 150 + 2 ^ 149 := by
  have h := roundShiftEven_half (2 * f32Frac a * f32Frac b) 150 (by decide)
  exact h

/-- The subnormal value scaled by `2^299` is the fraction over `2^150`. -/
theorem f32SubValue_mul_two_pow_299 (x : Word) :
    f32SubValue x * (2 : Rat) ^ 299 = ((f32Frac x * 2 ^ 150 : Nat) : Rat) := by
  unfold f32SubValue
  rw [Rat.div_def, Rat.mul_assoc]
  rw [← Rat.zpow_natCast (2 : Rat) 149, ← Rat.zpow_neg,
    ← Rat.zpow_natCast (2 : Rat) 299]
  rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have h : (-(↑(149 : Nat) : Int)) + (↑(299 : Nat) : Int) = (↑(150 : Nat) : Int) :=
    by decide
  rw [h]
  rw [Rat.zpow_natCast, Rat.natCast_mul, Rat.natCast_pow, ← rat_two_eq_natCast]



theorem rat_two_pow_299_split :
    (2 : Rat) ^ 299 = (2 : Rat) ^ 149 * (2 : Rat) ^ 150 := by
  have hN : (2 : Nat) ^ 299 = 2 ^ 149 * 2 ^ 150 := by
    rw [show (299 : Nat) = 149 + 150 by omega, Nat.pow_add]
  calc
    (2 : Rat) ^ 299 = ((2 ^ 299 : Nat) : Rat) := (Rat.natCast_pow 2 299).symm
    _ = ((2 ^ 149 * 2 ^ 150 : Nat) : Rat) := by rw [hN]
    _ = (2 : Rat) ^ 149 * (2 : Rat) ^ 150 := by
      rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow,
        ← rat_two_eq_natCast]

theorem rat_inv149_sq_split :
    ((2 : Rat) ^ 149)⁻¹ * ((2 : Rat) ^ 149)⁻¹ *
      ((2 : Rat) ^ 149 * (2 : Rat) ^ 150) = 2 := by
  rw [rat_mul_mul_swap ((2 : Rat) ^ 149)⁻¹ ((2 : Rat) ^ 149)⁻¹
    ((2 : Rat) ^ 149) ((2 : Rat) ^ 150)]
  rw [Rat.inv_mul_cancel _ (by
    simp only [Rat.natCast_eq_zero_iff, ne_eq]
    decide : ((2 : Rat) ^ 149) ≠ 0)]
  rw [Rat.one_mul]
  have h : ((2 : Rat) ^ 149)⁻¹ * (2 : Rat) ^ 150 =
      (1 : Rat) / (2 : Rat) ^ 149 * 2 ^ 150 := by
    rw [Rat.div_def, Rat.one_mul]
  rw [h]
  show ((1 : Nat) : Rat) / (2 : Rat) ^ 149 * (2 : Rat) ^ 150 = 2
  rw [rat_div_149_mul_150 1]
  show ((1 : Nat) : Rat) * 2 = 2
  rw [show ((1 : Nat) : Rat) = 1 from by decide]
  rw [Rat.one_mul]

theorem f32SubValue_mul_f32SubValue_mul_two_pow_299 (a b : Word) :
    (f32SubValue a * f32SubValue b) * (2 : Rat) ^ 299 =
      ((2 * f32Frac a * f32Frac b : Nat) : Rat) := by
  unfold f32SubValue
  rw [Rat.div_def, Rat.div_def]
  rw [rat_mul_mul_swap (f32Frac a : Rat) ((2 : Rat) ^ 149)⁻¹
    (f32Frac b : Rat) ((2 : Rat) ^ 149)⁻¹]
  rw [Rat.mul_assoc ((f32Frac a : Rat) * (f32Frac b : Rat))
    (((2 : Rat) ^ 149)⁻¹ * ((2 : Rat) ^ 149)⁻¹) ((2 : Rat) ^ 299)]
  rw [rat_two_pow_299_split, rat_inv149_sq_split]
  rw [show ((2 * f32Frac a * f32Frac b : Nat) : Rat) =
      (f32Frac a : Rat) * (f32Frac b : Rat) * 2 from by
    rw [Nat.mul_assoc, Rat.natCast_mul, Rat.natCast_mul, ← rat_two_eq_natCast]
    exact Rat.mul_comm (2 : Rat) ((f32Frac a : Rat) * (f32Frac b : Rat))]

theorem rat_two_pow_149_div_299 :
    ((2 ^ 149 : Nat) : Rat) / (2 : Rat) ^ 299 = (2 : Rat) ^ (-150 : Int) := by
  rw [Rat.div_def]
  rw [Rat.natCast_pow, ← rat_two_eq_natCast]
  rw [show ((2 : Rat) ^ 299)⁻¹ = (2 : Rat) ^ (-(299 : Int)) from
    (Rat.zpow_neg (2 : Rat) (299 : Int)).symm]
  rw [← Rat.zpow_natCast (2 : Rat) 149]
  rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have h : (↑(149 : Nat) : Int) + (-299) = -150 := by decide
  rw [h]


theorem rat_frac_div149_mul_299 (f : Nat) :
    (f : Rat) / (2 : Rat) ^ 149 * (2 : Rat) ^ 299 =
      ((f * 2 ^ 150 : Nat) : Rat) := by
  rw [Rat.div_def, Rat.mul_assoc]
  rw [← Rat.zpow_natCast (2 : Rat) 149, ← Rat.zpow_neg,
    ← Rat.zpow_natCast (2 : Rat) 299]
  rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have h : (-(↑(149 : Nat) : Int)) + (↑(299 : Nat) : Int) =
      (↑(150 : Nat) : Int) := by decide
  rw [h]
  rw [Rat.zpow_natCast, Rat.natCast_mul, Rat.natCast_pow, ← rat_two_eq_natCast]

theorem f32SubMulSubWord_scaled (a b : Word) (s : Bool)
    (hf : f32SubMulSubFrac a b < 2 ^ 23) :
    f32SubValue (f32SubMulSubWord s a b) * (2 : Rat) ^ 299 =
      ((f32SubMulSubFrac a b * 2 ^ 150 : Nat) : Rat) := by
  rw [f32SubValue_f32SubMulSubWord a b s hf]
  exact rat_frac_div149_mul_299 (f32SubMulSubFrac a b)

theorem f32SubMulSubWord_inv (a b : Word) (s : Bool)
    (hf : f32SubMulSubFrac a b < 2 ^ 23) :
    ((f32SubMulSubFrac a b * 2 ^ 150 : Nat) : Rat) * ((2 : Rat) ^ 299)⁻¹ =
      f32SubValue (f32SubMulSubWord s a b) := by
  rw [← f32SubMulSubWord_scaled a b s hf, Rat.mul_assoc,
    Rat.mul_inv_cancel ((2 : Rat) ^ 299)
      (Rat.ne_of_gt (Rat.pow_pos (by decide))), Rat.mul_one]

theorem f32SubValue_mul_f32SubValue_inv (a b : Word) :
    ((2 * f32Frac a * f32Frac b : Nat) : Rat) * ((2 : Rat) ^ 299)⁻¹ =
      f32SubValue a * f32SubValue b := by
  rw [← f32SubValue_mul_f32SubValue_mul_two_pow_299 a b, Rat.mul_assoc,
    Rat.mul_inv_cancel ((2 : Rat) ^ 299)
      (Rat.ne_of_gt (Rat.pow_pos (by decide))), Rat.mul_one]

/-- The encoded sub-subnormal product is within half a subnormal ulp of
the exact product value. -/
theorem f32SubValue_f32SubMulSubWord_halfUlp (a b : Word) (s : Bool)
    (hf : f32SubMulSubFrac a b < 2 ^ 23) :
    f32SubValue (f32SubMulSubWord s a b) - f32SubValue a * f32SubValue b ≤
        (2 : Rat) ^ (-150 : Int) ∧
      f32SubValue a * f32SubValue b - f32SubValue (f32SubMulSubWord s a b) ≤
        (2 : Rat) ^ (-150 : Int) := by
  have hDpos : (0 : Rat) < (2 : Rat) ^ 299 := Rat.pow_pos (by decide)
  have hDinv_nonneg : (0 : Rat) ≤ ((2 : Rat) ^ 299)⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr hDpos)
  have hint := f32SubMulSubFrac_scaled_half a b
  constructor
  · have hle1 : ((f32SubMulSubFrac a b * 2 ^ 150 : Nat) : Rat) ≤
        ((2 * f32Frac a * f32Frac b : Nat) : Rat) + ((2 ^ 149 : Nat) : Rat) := by
      have h := Rat.natCast_le_natCast.mpr hint.1
      rwa [Rat.natCast_add] at h
    have h1' : f32SubValue (f32SubMulSubWord s a b) ≤
        f32SubValue a * f32SubValue b +
          ((2 ^ 149 : Nat) : Rat) / (2 : Rat) ^ 299 := by
      calc
        f32SubValue (f32SubMulSubWord s a b) =
            ((f32SubMulSubFrac a b * 2 ^ 150 : Nat) : Rat) *
              ((2 : Rat) ^ 299)⁻¹ :=
          (f32SubMulSubWord_inv a b s hf).symm
        _ ≤ (((2 * f32Frac a * f32Frac b : Nat) : Rat) +
            ((2 ^ 149 : Nat) : Rat)) * ((2 : Rat) ^ 299)⁻¹ :=
          Rat.mul_le_mul_of_nonneg_right hle1 hDinv_nonneg
        _ = f32SubValue a * f32SubValue b +
            ((2 ^ 149 : Nat) : Rat) / (2 : Rat) ^ 299 := by
          rw [Rat.add_mul, f32SubValue_mul_f32SubValue_inv]
          rfl
    rw [rat_two_pow_149_div_299] at h1'
    rw [Rat.add_comm] at h1'
    exact Rat.le_add_iff_sub_le.mp h1'
  · have hle2 : ((2 * f32Frac a * f32Frac b : Nat) : Rat) ≤
        ((f32SubMulSubFrac a b * 2 ^ 150 : Nat) : Rat) + ((2 ^ 149 : Nat) : Rat) := by
      have h := Rat.natCast_le_natCast.mpr hint.2
      rwa [Rat.natCast_add] at h
    have h2' : f32SubValue a * f32SubValue b ≤
        f32SubValue (f32SubMulSubWord s a b) +
          ((2 ^ 149 : Nat) : Rat) / (2 : Rat) ^ 299 := by
      calc
        f32SubValue a * f32SubValue b =
            ((2 * f32Frac a * f32Frac b : Nat) : Rat) *
              ((2 : Rat) ^ 299)⁻¹ :=
          (f32SubValue_mul_f32SubValue_inv a b).symm
        _ ≤ (((f32SubMulSubFrac a b * 2 ^ 150 : Nat) : Rat) +
            ((2 ^ 149 : Nat) : Rat)) * ((2 : Rat) ^ 299)⁻¹ :=
          Rat.mul_le_mul_of_nonneg_right hle2 hDinv_nonneg
        _ = f32SubValue (f32SubMulSubWord s a b) +
            ((2 ^ 149 : Nat) : Rat) / (2 : Rat) ^ 299 := by
          rw [Rat.add_mul, f32SubMulSubWord_inv a b s hf]
          rfl
    rw [rat_two_pow_149_div_299] at h2'
    rw [Rat.add_comm] at h2'
    exact Rat.le_add_iff_sub_le.mp h2'

end IntelGpu
