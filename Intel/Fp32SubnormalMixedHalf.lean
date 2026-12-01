-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalMixedValue

@[expose] public section

/-!
# The mixed product half-ulp value bound

The stage-494 grid bound divided back into values with the stage-495
identities: the encoded mixed product is within half a subnormal ulp
(`2^-150`) of the exact subnormal-times-normal product value.
-/

namespace IntelGpu

theorem rat_two_pow_150_div_300 :
    ((2 ^ 150 : Nat) : Rat) / (2 : Rat) ^ 300 = (2 : Rat) ^ (-150 : Int) := by
  rw [Rat.div_def]
  rw [Rat.natCast_pow, ← rat_two_eq_natCast]
  rw [show ((2 : Rat) ^ 300)⁻¹ = (2 : Rat) ^ (-(300 : Int)) from
    (Rat.zpow_neg (2 : Rat) (300 : Int)).symm]
  rw [← Rat.zpow_natCast (2 : Rat) 150]
  rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  congr 1

theorem mixed_scaled_double (a b : Word) (hb : f32Exp b ≤ 149) :
    f32SubMulMixedFrac a b * 2 ^ 151 ≤
        f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 + 2 ^ 150 ∧
      f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 ≤
        f32SubMulMixedFrac a b * 2 ^ 151 + 2 ^ 150 := by
  have h := f32SubMulMixedFrac_scaled_half a b hb
  have h150 : (2 : Nat) ^ 150 = 2 ^ 149 * 2 := Nat.pow_succ (2 : Nat) 149
  have h151 : (2 : Nat) ^ 151 = 2 ^ 150 * 2 := Nat.pow_succ (2 : Nat) 150
  constructor
  · calc
      f32SubMulMixedFrac a b * 2 ^ 151
          = f32SubMulMixedFrac a b * (2 ^ 150 * 2) := by rw [h151]
      _ = (f32SubMulMixedFrac a b * 2 ^ 150) * 2 := by rw [Nat.mul_assoc]
      _ = 2 * (f32SubMulMixedFrac a b * 2 ^ 150) := by rw [Nat.mul_comm]
      _ ≤ 2 * (f32Frac a * f32Sig b * 2 ^ f32Exp b + 2 ^ 149) :=
        Nat.mul_le_mul_left 2 h.1
      _ = 2 * (f32Frac a * f32Sig b * 2 ^ f32Exp b) + 2 * 2 ^ 149 :=
        Nat.mul_add 2 _ _
      _ = f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 + 2 ^ 150 := by
        rw [Nat.mul_comm 2 (f32Frac a * f32Sig b * 2 ^ f32Exp b)]
  · calc
      f32Frac a * f32Sig b * 2 ^ f32Exp b * 2
          = 2 * (f32Frac a * f32Sig b * 2 ^ f32Exp b) := by rw [Nat.mul_comm]
      _ = 2 * (f32Frac a * f32Sig b * 2 ^ f32Exp b) + 0 := by rw [Nat.add_zero]
      _ ≤ 2 * (f32SubMulMixedFrac a b * 2 ^ 150 + 2 ^ 149) + 0 := by
        have hm := Nat.mul_le_mul_left 2 h.2
        exact Nat.add_le_add_right hm 0
      _ = 2 * (f32SubMulMixedFrac a b * 2 ^ 150) + 2 * 2 ^ 149 := by
        rw [Nat.mul_add, Nat.add_zero]
      _ = f32SubMulMixedFrac a b * 2 ^ 151 + 2 ^ 150 := by
        rw [h151]
        rw [← Nat.mul_assoc (f32SubMulMixedFrac a b) (2 ^ 150) 2,
          Nat.mul_comm 2 (f32SubMulMixedFrac a b * 2 ^ 150)]


/-- The encoded mixed product is within half a subnormal ulp of the exact
subnormal-times-normal product value. -/
theorem f32SubValue_f32SubMulMixedWord_halfUlp (a b : Word) (s : Bool)
    (hb : f32Exp b ≤ 149) (hf : f32SubMulMixedFrac a b < 2 ^ 23) :
    f32SubValue (f32SubMulMixedWord s a b) - f32SubValue a * f32Value b ≤
        (2 : Rat) ^ (-150 : Int) ∧
      f32SubValue a * f32Value b - f32SubValue (f32SubMulMixedWord s a b) ≤
        (2 : Rat) ^ (-150 : Int) := by
  let D : Rat := (2 : Rat) ^ 300
  have hDpos : (0 : Rat) < D := Rat.pow_pos (by decide)
  have hDne : D ≠ 0 := Rat.ne_of_gt hDpos
  have hDinv_nonneg : (0 : Rat) ≤ D⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hDpos)
  have hL : f32SubValue (f32SubMulMixedWord s a b) * D =
      ((f32SubMulMixedFrac a b * 2 ^ 151 : Nat) : Rat) :=
    f32SubValue_encode_mul_two_pow_300 s (f32SubMulMixedFrac a b) hf
  have hR : (f32SubValue a * f32Value b) * D =
      ((f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 : Nat) : Rat) := by
    rw [f32SubValue_mul_f32Value_mul_two_pow_300]
    congr 1
    rw [f32Scaled, Nat.mul_assoc (f32Frac a) (f32Sig b) (2 ^ f32Exp b)]
  have hint := mixed_scaled_double a b hb
  constructor
  · have hle1 : ((f32SubMulMixedFrac a b * 2 ^ 151 : Nat) : Rat) ≤
        ((f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 + 2 ^ 150 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hint.1
    rw [Rat.natCast_add] at hle1
    have h1 := Rat.mul_le_mul_of_nonneg_right hle1 hDinv_nonneg
    rw [Rat.add_mul] at h1
    have h1' : f32SubValue (f32SubMulMixedWord s a b) ≤
        f32SubValue a * f32Value b + ((2 ^ 150 : Nat) : Rat) / D := by
      calc
        f32SubValue (f32SubMulMixedWord s a b) =
            ((f32SubMulMixedFrac a b * 2 ^ 151 : Nat) : Rat) * D⁻¹ := by
          rw [← hL, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]
        _ ≤ ((f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 : Nat) : Rat) * D⁻¹ +
            ((2 ^ 150 : Nat) : Rat) * D⁻¹ := h1
        _ = f32SubValue a * f32Value b + ((2 ^ 150 : Nat) : Rat) / D := by
          rw [show ((f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 : Nat) : Rat) * D⁻¹ =
              f32SubValue a * f32Value b from by
            rw [← hR, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]]
          rfl
    rw [rat_two_pow_150_div_300] at h1'
    rw [Rat.add_comm] at h1'
    exact Rat.le_add_iff_sub_le.mp h1'
  · have hle2 : ((f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 : Nat) : Rat) ≤
        ((f32SubMulMixedFrac a b * 2 ^ 151 + 2 ^ 150 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hint.2
    rw [Rat.natCast_add] at hle2
    have h2 := Rat.mul_le_mul_of_nonneg_right hle2 hDinv_nonneg
    rw [Rat.add_mul] at h2
    have h2' : f32SubValue a * f32Value b ≤
        f32SubValue (f32SubMulMixedWord s a b) + ((2 ^ 150 : Nat) : Rat) / D := by
      calc
        f32SubValue a * f32Value b =
            ((f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 : Nat) : Rat) * D⁻¹ := by
          rw [← hR, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]
        _ ≤ ((f32SubMulMixedFrac a b * 2 ^ 151 : Nat) : Rat) * D⁻¹ +
            ((2 ^ 150 : Nat) : Rat) * D⁻¹ := h2
        _ = f32SubValue (f32SubMulMixedWord s a b) + ((2 ^ 150 : Nat) : Rat) / D := by
          rw [show ((f32SubMulMixedFrac a b * 2 ^ 151 : Nat) : Rat) * D⁻¹ =
              f32SubValue (f32SubMulMixedWord s a b) from by
            rw [← hL, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]]
          rfl
    rw [rat_two_pow_150_div_300] at h2'
    rw [Rat.add_comm] at h2'
    exact Rat.le_add_iff_sub_le.mp h2'

end IntelGpu
