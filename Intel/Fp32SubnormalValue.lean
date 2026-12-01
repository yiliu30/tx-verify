-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalMul
public import Intel.Fp32ValueError

@[expose] public section

/-!
# The subnormal multiply value bound

The stage-475 grid bound divided back into the value domain: the encoded
subnormal word is within half a subnormal ulp (`2^-150`) of the exact
product. The stage-471 exact product `2^-64 * 2^-64 = 2^-128` is recovered
through the model as a concrete check.
-/

namespace IntelGpu

/-- The model reproduces the exact `2^-64 * 2^-64` subnormal fraction. -/
theorem f32SubMulFrac_two_pow_neg_64 :
    f32SubMulFrac (encodeF32Normal false 63 0) (encodeF32Normal false 63 0) =
      2 ^ 21 := by
  unfold f32SubMulFrac f32SubMulShift fpMulSig f32Sig
  rw [f32Frac_encodeF32Normal false 63 0 (by decide) (by decide)]
  rw [f32Exp_encodeF32Normal false 63 0 (by decide) (by decide)]
  simp only [Nat.add_zero]
  have hq : 2 ^ 23 * 2 ^ 23 = 2 ^ 21 * 2 ^ 25 := by rw [← Nat.pow_add]
  have hs : 151 - (63 + 63) = 25 := by decide
  rw [hq, hs]
  exact roundShiftEven_shift (2 ^ 21) 25 (by decide)

/-- The model encodes the same word as the stage-471 value example. -/
theorem f32SubMulWord_two_pow_neg_64 :
    f32SubMulWord false (encodeF32Normal false 63 0)
        (encodeF32Normal false 63 0) =
      encodeF32Normal false 0 (2 ^ 21) := by
  unfold f32SubMulWord
  rw [f32SubMulFrac_two_pow_neg_64]

/-- The modelled value is exactly `2^-128`. -/
theorem f32SubValue_f32SubMulWord_two_pow_neg_64 :
    f32SubValue (f32SubMulWord false (encodeF32Normal false 63 0)
        (encodeF32Normal false 63 0)) = (2 : Rat) ^ (-128) := by
  rw [f32SubMulWord_two_pow_neg_64, subnormalValue_two_pow_neg_128]

/-- `2^300 = 2^149 * 2^151` in the rationals. -/
theorem rat_two_pow_300_eq_149 :
    (2 : Rat) ^ 300 = (2 : Rat) ^ 149 * (2 : Rat) ^ 151 := by
  change (2 : Rat) ^ (300 : Int) =
    (2 : Rat) ^ (149 : Int) * (2 : Rat) ^ (151 : Int)
  rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have h : (149 : Int) + 151 = 300 := by decide
  rw [h]

/-- Scaling a subnormal value by `2^300` reads the fraction over the
`2^151` grid. -/
theorem f32SubValue_mul_two_pow_300 (x : Word) :
    f32SubValue x * (2 : Rat) ^ 300 = ((f32Frac x * 2 ^ 151 : Nat) : Rat) := by
  rw [rat_two_pow_300_eq_149]
  unfold f32SubValue
  rw [Rat.div_def]
  rw [Rat.mul_assoc]
  rw [← Rat.mul_assoc ((2 : Rat) ^ 149)⁻¹ ((2 : Rat) ^ 149) ((2 : Rat) ^ 151)]
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide)))]
  rw [Rat.one_mul]
  rw [rat_two_eq_natCast]
  rw [← Rat.natCast_pow, ← Rat.natCast_mul]

/-- Scaling an encoded subnormal word by `2^300` reads the fraction over the
`2^151` grid. -/
theorem f32SubValue_encode_mul_two_pow_300 (s : Bool) (f : Nat)
    (hf : f < 2 ^ 23) :
    f32SubValue (encodeF32Normal s 0 f) * (2 : Rat) ^ 300 =
      ((f * 2 ^ 151 : Nat) : Rat) := by
  rw [f32SubValue_mul_two_pow_300, f32Frac_encodeF32Normal s 0 f (by decide) hf]

/-- The modelled subnormal word is within half a subnormal ulp of the exact
product. -/
theorem f32SubValue_f32SubMulWord_halfUlp (a b : Word) (s : Bool)
    (hab : f32Exp a + f32Exp b ≤ 150)
    (hf : f32SubMulFrac a b < 2 ^ 23) :
    f32SubValue (f32SubMulWord s a b) - f32Value a * f32Value b ≤
        (2 : Rat) ^ (-150 : Int) ∧
      f32Value a * f32Value b - f32SubValue (f32SubMulWord s a b) ≤
        (2 : Rat) ^ (-150 : Int) := by
  let D : Rat := (2 : Rat) ^ 300
  have hDpos : (0 : Rat) < D := Rat.pow_pos (by decide)
  have hDne : D ≠ 0 := Rat.ne_of_gt hDpos
  have hDinv_nonneg : (0 : Rat) ≤ D⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hDpos)
  have hS : f32SubValue (f32SubMulWord s a b) * D =
      ((f32SubMulFrac a b * 2 ^ 151 : Nat) : Rat) :=
    f32SubValue_encode_mul_two_pow_300 s (f32SubMulFrac a b) hf
  have hT : (f32Value a * f32Value b) * D =
      ((f32Scaled a * f32Scaled b : Nat) : Rat) :=
    f32Value_mul_mul_two_pow_300 a b
  have hSD : ((f32SubMulFrac a b * 2 ^ 151 : Nat) : Rat) * D⁻¹ =
      f32SubValue (f32SubMulWord s a b) := by
    rw [← hS, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]
  have hTD : ((fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) : Nat) : Rat) * D⁻¹ =
      f32Value a * f32Value b := by
    rw [← f32Scaled_mul]
    rw [← hT, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]
  have hpow : ((2 ^ 150 : Nat) : Rat) / D = (2 : Rat) ^ (-150 : Int) := by
    dsimp only [D]
    rw [Rat.div_def]
    rw [Rat.natCast_pow, ← rat_two_eq_natCast]
    rw [show ((2 : Rat) ^ 300)⁻¹ = (2 : Rat) ^ (-(300 : Int)) from
      (Rat.zpow_neg (2 : Rat) (300 : Int)).symm]
    rw [← Rat.zpow_natCast (2 : Rat) 150]
    rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
    congr 1
  have hint := f32SubMulFrac_scaled_half a b hab
  constructor
  · have hle1 : ((f32SubMulFrac a b * 2 ^ 151 : Nat) : Rat) ≤
        ((fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) + 2 ^ 150 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hint.1
    rw [Rat.natCast_add] at hle1
    have h1 := Rat.mul_le_mul_of_nonneg_right hle1 hDinv_nonneg
    rw [Rat.add_mul] at h1
    have h1' : f32SubValue (f32SubMulWord s a b) ≤
        f32Value a * f32Value b + ((2 ^ 150 : Nat) : Rat) / D := by
      calc
        f32SubValue (f32SubMulWord s a b) =
            ((f32SubMulFrac a b * 2 ^ 151 : Nat) : Rat) * D⁻¹ := hSD.symm
        _ ≤ ((fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) : Nat) : Rat) * D⁻¹ +
            ((2 ^ 150 : Nat) : Rat) * D⁻¹ := h1
        _ = f32Value a * f32Value b + ((2 ^ 150 : Nat) : Rat) / D := by
          rw [hTD]
          rfl
    rw [hpow] at h1'
    rw [Rat.add_comm] at h1'
    exact Rat.le_add_iff_sub_le.mp h1'
  · have hle2 : ((fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) : Nat) : Rat) ≤
        ((f32SubMulFrac a b * 2 ^ 151 + 2 ^ 150 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hint.2
    rw [Rat.natCast_add] at hle2
    have h2 := Rat.mul_le_mul_of_nonneg_right hle2 hDinv_nonneg
    rw [Rat.add_mul] at h2
    have h2' : f32Value a * f32Value b ≤
        f32SubValue (f32SubMulWord s a b) + ((2 ^ 150 : Nat) : Rat) / D := by
      calc
        f32Value a * f32Value b =
            ((fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) : Nat) : Rat) * D⁻¹ :=
          hTD.symm
        _ ≤ ((f32SubMulFrac a b * 2 ^ 151 : Nat) : Rat) * D⁻¹ +
            ((2 ^ 150 : Nat) : Rat) * D⁻¹ := h2
        _ = f32SubValue (f32SubMulWord s a b) + ((2 ^ 150 : Nat) : Rat) / D := by
          rw [hSD]
          rfl
    rw [hpow] at h2'
    rw [Rat.add_comm] at h2'
    exact Rat.le_add_iff_sub_le.mp h2'


end IntelGpu
