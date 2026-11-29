-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32ValueAlg

@[expose] public section

/-!
# The FP32 multiply value error

Stage 410 read a normal word as a rational and checked exact products. This
module translates the 24-bit rounding bound into the value domain:

* `f32Exp_fp32Mul`/`f32Sig_fp32Mul` expose the encoded product fields;
* `fp32MulExp_add` factors the result exponent as
  `ea + eb + shift + carry`;
* `f32Scaled300_fp32Mul_error` is the two-sided integer bound after scaling
  by `2^300`;
* `f32Value_fp32Mul_error` divides the bound back into `Rat`;
* `f32Value_fp32Mul_halfUlp` states it as half an ulp of the result.

The hypotheses `127 ≤ exp a + exp b` and `1 ≤ fp32MulExp a b ≤ 254` keep the
result in the normal range; subnormal/underflow results stay out of scope.
-/

namespace IntelGpu

/-- The encoded product exponent is `fp32MulExp`. -/
theorem f32Exp_fp32Mul (a b : Word) (he2 : fp32MulExp a b ≤ 254) :
    f32Exp (fp32Mul a b) = fp32MulExp a b := by
  have hp1 := (fpMulSig_bounds a b).1
  have hp2 := (fpMulSig_bounds a b).2
  have hfrac := fpMulSigFinal_frac_lt (fpMulSig a b) hp1 hp2
  have hle : fp32MulExp a b ≤ 255 := by omega
  unfold fp32Mul
  exact f32Exp_encodeF32Normal _ _ _ hle hfrac

/-- The encoded product significand is the final 24-bit significand. -/
theorem f32Sig_fp32Mul (a b : Word) (he2 : fp32MulExp a b ≤ 254) :
    f32Sig (fp32Mul a b) = fpMulSigFinal (fpMulSig a b) := by
  have hp1 := (fpMulSig_bounds a b).1
  have hp2 := (fpMulSig_bounds a b).2
  have hfrac := fpMulSigFinal_frac_lt (fpMulSig a b) hp1 hp2
  have hrange := fpMulSigFinal_range (fpMulSig a b) hp1 hp2
  have hle : fp32MulExp a b ≤ 255 := by omega
  unfold f32Sig fp32Mul
  rw [f32Frac_encodeF32Normal _ _ _ hle hfrac]
  omega

/-- The rounded significand times its quantum is the rounded integer. -/
theorem fpMulRoundSig_mul (p : Nat) :
    fpMulRoundSig p * 2 ^ fpMulShift p = fpMulRoundNat p := by
  unfold fpMulRoundSig
  exact Nat.div_mul_cancel (fpMulRoundNat_dvd p)

/-- The value scaled by `2^300 = 2^150 * 2^150`. -/
def f32Scaled300 (x : Word) : Nat :=
  f32Scaled x * 2 ^ 150

/-- The product exponent plus 150 factors as operands plus shift and carry. -/
theorem fp32MulExp_add (a b : Word)
    (hab : 127 ≤ f32Exp a + f32Exp b) (he : 1 ≤ fp32MulExp a b) :
    fp32MulExp a b + 150 =
      (f32Exp a + f32Exp b) + fpMulShift (fpMulSig a b) +
        fpMulCarry (fpMulSig a b) := by
  unfold fp32MulExp
  by_cases hs : fpMulShift (fpMulSig a b) = 24
  · simp [hs]
    omega
  · have hs23 : fpMulShift (fpMulSig a b) = 23 := by
      have hp : fpMulSig a b < 2 ^ 47 := by
        rw [← Nat.not_le]
        intro hge
        have h24 : fpMulShift (fpMulSig a b) = 24 := by
          unfold fpMulShift
          simp [hge]
        exact hs h24
      unfold fpMulShift
      simp [hp]
    simp [hs23]
    omega

/-- The scaled final significand factors through the rounded significand. -/
theorem fpMulSigFinal_scale (a b : Word)
    (hab : 127 ≤ f32Exp a + f32Exp b) (he : 1 ≤ fp32MulExp a b) :
    fpMulSigFinal (fpMulSig a b) * 2 ^ (fp32MulExp a b + 150) =
      (fpMulRoundSig (fpMulSig a b) * 2 ^ fpMulShift (fpMulSig a b)) *
        2 ^ (f32Exp a + f32Exp b) := by
  have hE := fp32MulExp_add a b hab he
  have hc_le : fpMulCarry (fpMulSig a b) ≤ 1 := fpMulCarry_le _
  by_cases hc1 : fpMulCarry (fpMulSig a b) = 1
  · have hq : fpMulRoundSig (fpMulSig a b) = 2 ^ 24 := by
      unfold fpMulCarry at hc1
      split at hc1 <;> simp_all
    have hsf : fpMulSigFinal (fpMulSig a b) = 2 ^ 23 := by
      unfold fpMulSigFinal
      rw [if_pos hc1]
    rw [hsf, hq, hE]
    simp only [← Nat.pow_add]
    congr 1
    omega
  · have hsf : fpMulSigFinal (fpMulSig a b) = fpMulRoundSig (fpMulSig a b) := by
      unfold fpMulSigFinal
      rw [if_neg hc1]
    have hc0 : fpMulCarry (fpMulSig a b) = 0 := by omega
    have hE0 := hE
    rw [hc0] at hE0
    rw [hsf, hE0]
    simp [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The integer-scaled product is within `2^(exp+149)` of the exact product. -/
theorem f32Scaled300_fp32Mul_error (a b : Word)
    (hab : 127 ≤ f32Exp a + f32Exp b)
    (he : 1 ≤ fp32MulExp a b) (he2 : fp32MulExp a b ≤ 254) :
    f32Scaled300 (fp32Mul a b) ≤
        f32Scaled a * f32Scaled b + 2 ^ (fp32MulExp a b + 149) ∧
      f32Scaled a * f32Scaled b ≤
        f32Scaled300 (fp32Mul a b) + 2 ^ (fp32MulExp a b + 149) := by
  let p := fpMulSig a b
  let k := f32Exp a + f32Exp b
  let s := fpMulShift p
  let q := fpMulRoundSig p
  have hleft : f32Scaled300 (fp32Mul a b) =
      fpMulSigFinal p * 2 ^ (fp32MulExp a b + 150) := by
    unfold f32Scaled300 f32Scaled
    rw [f32Sig_fp32Mul a b he2, f32Exp_fp32Mul a b he2]
    rw [Nat.pow_add, Nat.mul_assoc]
  have hright : f32Scaled a * f32Scaled b = p * 2 ^ k := by
    unfold f32Scaled p k fpMulSig
    simp [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hscale := fpMulSigFinal_scale a b hab he
  have hscale' : fpMulSigFinal p * 2 ^ (fp32MulExp a b + 150) =
      (q * 2 ^ s) * 2 ^ k := by
    simpa [p, k, s, q] using hscale
  have hround : q * 2 ^ s = fpMulRoundNat p := by
    simp [q, s, fpMulRoundSig_mul]
  have hhalf := fpMulRoundNat_half p
  rw [← hround] at hhalf
  have hlo : q * 2 ^ s ≤ p + 2 ^ (s - 1) := hhalf.1
  have hhi : p ≤ q * 2 ^ s + 2 ^ (s - 1) := hhalf.2
  have hspos : 1 ≤ s := fpMulShift_pos p
  have hE : fp32MulExp a b + 149 =
      k + (s - 1 + fpMulCarry p) := by
    have h := fp32MulExp_add a b hab he
    simp only [p, k, s] at h hspos ⊢
    omega
  have hstep : 2 ^ (s - 1) ≤ 2 ^ (s - 1 + fpMulCarry p) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)
  have hb : 2 ^ (s - 1) * 2 ^ k ≤ 2 ^ (fp32MulExp a b + 149) := by
    calc
      2 ^ (s - 1) * 2 ^ k ≤ 2 ^ (s - 1 + fpMulCarry p) * 2 ^ k :=
        Nat.mul_le_mul_right _ hstep
      _ = 2 ^ (k + (s - 1 + fpMulCarry p)) := by
        rw [← Nat.pow_add, Nat.add_comm]
      _ = 2 ^ (fp32MulExp a b + 149) := by rw [hE]
  constructor
  · calc
      f32Scaled300 (fp32Mul a b) = (q * 2 ^ s) * 2 ^ k := by rw [hleft, hscale']
      _ ≤ (p + 2 ^ (s - 1)) * 2 ^ k := Nat.mul_le_mul_right _ hlo
      _ = p * 2 ^ k + 2 ^ (s - 1) * 2 ^ k := Nat.add_mul _ _ _
      _ ≤ p * 2 ^ k + 2 ^ (fp32MulExp a b + 149) :=
        Nat.add_le_add_left hb _
      _ = f32Scaled a * f32Scaled b + 2 ^ (fp32MulExp a b + 149) := by
        rw [hright]
  · calc
      f32Scaled a * f32Scaled b = p * 2 ^ k := hright
      _ ≤ (q * 2 ^ s + 2 ^ (s - 1)) * 2 ^ k := Nat.mul_le_mul_right _ hhi
      _ = (q * 2 ^ s) * 2 ^ k + 2 ^ (s - 1) * 2 ^ k := Nat.add_mul _ _ _
      _ ≤ (q * 2 ^ s) * 2 ^ k + 2 ^ (fp32MulExp a b + 149) :=
        Nat.add_le_add_left hb _
      _ = f32Scaled300 (fp32Mul a b) + 2 ^ (fp32MulExp a b + 149) := by
        rw [hleft, hscale']

/-- Multiplying a value by `2^150` reads its scaled significand. -/
theorem f32Value_mul_two_pow_150 (x : Word) :
    f32Value x * (2 : Rat) ^ 150 = ((f32Scaled x : Nat) : Rat) := by
  rw [f32Value_eq_scaled_div, rat_two_eq_natCast, ← Rat.natCast_pow]
  exact Rat.div_mul_cancel (by
    simp only [Rat.natCast_eq_zero_iff, ne_eq]
    decide)

/-- `2^300 = 2^150 * 2^150` in the rationals. -/
theorem rat_two_pow_300_eq :
    (2 : Rat) ^ 300 = (2 : Rat) ^ 150 * (2 : Rat) ^ 150 := by
  rw [rat_two_eq_natCast]
  simp only [← Rat.natCast_pow]
  rw [← Rat.natCast_mul]
  rw [Rat.natCast_inj]
  rw [← Nat.pow_add]

/-- Left commutativity of rational multiplication (not in core). -/
theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm a b]

/-- Scaling a value by `2^300` reads its `f32Scaled300` integer. -/
theorem f32Value_mul_two_pow_300 (x : Word) :
    f32Value x * (2 : Rat) ^ 300 = ((f32Scaled300 x : Nat) : Rat) := by
  rw [rat_two_pow_300_eq, f32Scaled300]
  rw [← Rat.mul_assoc, f32Value_mul_two_pow_150]
  rw [rat_two_eq_natCast]
  rw [← Rat.natCast_pow]
  rw [Rat.natCast_mul]

/-- Scaling a product by `2^300` reads the scaled significand product. -/
theorem f32Value_mul_mul_two_pow_300 (a b : Word) :
    (f32Value a * f32Value b) * (2 : Rat) ^ 300 =
      ((f32Scaled a * f32Scaled b : Nat) : Rat) := by
  rw [rat_two_pow_300_eq]
  calc
    (f32Value a * f32Value b) * ((2 : Rat) ^ 150 * (2 : Rat) ^ 150) =
        (f32Value a * (2 : Rat) ^ 150) * (f32Value b * (2 : Rat) ^ 150) := by
      simp [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
    _ = ((f32Scaled a : Nat) : Rat) * ((f32Scaled b : Nat) : Rat) := by
      rw [f32Value_mul_two_pow_150, f32Value_mul_two_pow_150]
    _ = ((f32Scaled a * f32Scaled b : Nat) : Rat) := by
      rw [Rat.natCast_mul]

/-- The rounded product is within `2^(exp+149)/2^300` of the exact product. -/
theorem f32Value_fp32Mul_error (a b : Word)
    (hab : 127 ≤ f32Exp a + f32Exp b)
    (he : 1 ≤ fp32MulExp a b) (he2 : fp32MulExp a b ≤ 254) :
    f32Value (fp32Mul a b) - f32Value a * f32Value b ≤
        ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) / (2 : Rat) ^ 300 ∧
      f32Value a * f32Value b - f32Value (fp32Mul a b) ≤
        ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) / (2 : Rat) ^ 300 := by
  let D : Rat := (2 : Rat) ^ 300
  have hDpos : (0 : Rat) < D := Rat.pow_pos (by decide)
  have hDne : D ≠ 0 := Rat.ne_of_gt hDpos
  have hDinv_nonneg : (0 : Rat) ≤ D⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr hDpos)
  have hS := f32Value_mul_two_pow_300 (fp32Mul a b)
  have hT := f32Value_mul_mul_two_pow_300 a b
  have hSD : ((f32Scaled300 (fp32Mul a b) : Nat) : Rat) * D⁻¹ =
      f32Value (fp32Mul a b) := by
    rw [← hS, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]
  have hTD : ((f32Scaled a * f32Scaled b : Nat) : Rat) * D⁻¹ =
      f32Value a * f32Value b := by
    rw [← hT, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]
  have hint := f32Scaled300_fp32Mul_error a b hab he he2
  have hle1 : ((f32Scaled300 (fp32Mul a b) : Nat) : Rat) ≤
      ((f32Scaled a * f32Scaled b + 2 ^ (fp32MulExp a b + 149) : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hint.1
  rw [Rat.natCast_add] at hle1
  have h1 := Rat.mul_le_mul_of_nonneg_right hle1 hDinv_nonneg
  rw [Rat.add_mul] at h1
  have h1' : f32Value (fp32Mul a b) ≤
      f32Value a * f32Value b +
        ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) / D := by
    calc
      f32Value (fp32Mul a b) = ((f32Scaled300 (fp32Mul a b) : Nat) : Rat) * D⁻¹ :=
        hSD.symm
      _ ≤ ((f32Scaled a * f32Scaled b : Nat) : Rat) * D⁻¹ +
          ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) * D⁻¹ := h1
      _ = f32Value a * f32Value b +
          ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) / D := by
        rw [hTD]
        rfl
  constructor
  · rw [Rat.add_comm] at h1'
    exact Rat.le_add_iff_sub_le.mp h1'
  · have hle2 : ((f32Scaled a * f32Scaled b : Nat) : Rat) ≤
        ((f32Scaled300 (fp32Mul a b) + 2 ^ (fp32MulExp a b + 149) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hint.2
    rw [Rat.natCast_add] at hle2
    have h2 := Rat.mul_le_mul_of_nonneg_right hle2 hDinv_nonneg
    rw [Rat.add_mul] at h2
    have h2' : f32Value a * f32Value b ≤ f32Value (fp32Mul a b) +
        ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) / D := by
      calc
        f32Value a * f32Value b = ((f32Scaled a * f32Scaled b : Nat) : Rat) * D⁻¹ :=
          hTD.symm
        _ ≤ ((f32Scaled300 (fp32Mul a b) : Nat) : Rat) * D⁻¹ +
            ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) * D⁻¹ := h2
        _ = f32Value (fp32Mul a b) +
            ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) / D := by
          rw [hSD]
          rfl
    rw [Rat.add_comm] at h2'
    exact Rat.le_add_iff_sub_le.mp h2'

/-- The scaled half-ulp equals `2^(exp-151)`. -/
theorem rat_pow_div_eq (E : Nat) :
    ((2 ^ (E + 149) : Nat) : Rat) / (2 : Rat) ^ 300 =
      (2 : Rat) ^ ((E : Int) - 151) := by
  rw [rat_two_eq_natCast]
  rw [Rat.natCast_pow]
  rw [← Rat.zpow_natCast, ← Rat.zpow_natCast]
  rw [Rat.div_def, ← Rat.zpow_neg]
  rw [← Rat.zpow_add (by decide : ((2 : Nat) : Rat) ≠ 0)]
  have hE1 : ((E + 149 : Nat) : Int) = (E : Int) + 149 := by omega
  rw [hE1]
  have h300 : ((300 : Nat) : Int) = 300 := rfl
  rw [h300]
  have h : (E : Int) + 149 + -300 = (E : Int) - 151 := by omega
  rw [h]

/-- Half an ulp of a normal word with exponent `exp`. -/
def f32HalfUlp (x : Word) : Rat :=
  (2 : Rat) ^ ((f32Exp x : Int) - 151)

/-- Half an ulp as `2^exp / 2^151`. -/
theorem f32HalfUlp_eq_div (x : Word) :
    f32HalfUlp x = (2 : Rat) ^ f32Exp x / (2 : Rat) ^ 151 := by
  unfold f32HalfUlp
  rw [rat_two_eq_natCast]
  rw [← Rat.zpow_natCast, ← Rat.zpow_natCast]
  rw [Rat.div_def, ← Rat.zpow_neg]
  rw [← Rat.zpow_add (by decide : ((2 : Nat) : Rat) ≠ 0)]
  have h151 : ((151 : Nat) : Int) = 151 := rfl
  rw [h151]
  congr 1

/-- The rounded product is within half an ulp of the exact product. -/
theorem f32Value_fp32Mul_halfUlp (a b : Word)
    (hab : 127 ≤ f32Exp a + f32Exp b)
    (he : 1 ≤ fp32MulExp a b) (he2 : fp32MulExp a b ≤ 254) :
    f32Value (fp32Mul a b) - f32Value a * f32Value b ≤
        f32HalfUlp (fp32Mul a b) ∧
      f32Value a * f32Value b - f32Value (fp32Mul a b) ≤
        f32HalfUlp (fp32Mul a b) := by
  have h := f32Value_fp32Mul_error a b hab he he2
  constructor
  · have h1 := h.1
    rw [rat_pow_div_eq (fp32MulExp a b)] at h1
    simpa [f32HalfUlp, f32Exp_fp32Mul a b he2] using h1
  · have h2 := h.2
    rw [rat_pow_div_eq (fp32MulExp a b)] at h2
    simpa [f32HalfUlp, f32Exp_fp32Mul a b he2] using h2

end IntelGpu
