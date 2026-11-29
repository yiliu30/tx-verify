-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32ValueError

@[expose] public section

/-!
# Signed FP32 values

`f32Value` is a magnitude. The FMHA epilogue and LSE values are signed, so
this module adds `f32SignedValue`, proves its absolute value is `f32Value`,
and lifts the stage-411 half-ulp bound to signed products:

* `f32Sign_fp32Mul` exposes the xor sign of the encoded product;
* `f32SignedValue_abs` recovers the magnitude;
* `f32SignedValue_fp32Mul_halfUlp` bounds the signed product error by
  `f32HalfUlp`.

The sign convention is `-0 = 0` in the rational value domain.
-/

namespace IntelGpu

/-- A normal finite FP32 word. -/
def f32Normal (x : Word) : Prop :=
  1 ≤ f32Exp x ∧ f32Exp x ≤ 254

/-- The encoded product sign is `fpMulSign`. -/
theorem f32Sign_fp32Mul (a b : Word) (he2 : fp32MulExp a b ≤ 254) :
    f32Sign (fp32Mul a b) = fpMulSign a b := by
  have hp1 := (fpMulSig_bounds a b).1
  have hp2 := (fpMulSig_bounds a b).2
  have hfrac := fpMulSigFinal_frac_lt (fpMulSig a b) hp1 hp2
  have hle : fp32MulExp a b ≤ 255 := by omega
  unfold fp32Mul
  exact f32Sign_encodeF32Normal _ _ _ hle hfrac

/-- The signed rational value of a normal word. -/
def f32SignedValue (x : Word) : Rat :=
  if f32Sign x then -(f32Value x) else f32Value x

/-- A positive sign reads as `f32Value`. -/
theorem f32SignedValue_of_sign_false (x : Word) (h : f32Sign x = false) :
    f32SignedValue x = f32Value x := by
  simp [f32SignedValue, h]

/-- A negative sign reads as `-f32Value`. -/
theorem f32SignedValue_of_sign_true (x : Word) (h : f32Sign x = true) :
    f32SignedValue x = -f32Value x := by
  simp [f32SignedValue, h]

/-- Magnitudes are nonnegative. -/
theorem f32Value_nonneg (x : Word) : 0 ≤ f32Value x := by
  unfold f32Value
  rw [Rat.div_def]
  apply Rat.mul_nonneg
  · exact Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.pow_pos (by decide : (0 : Rat) < 2)))
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide : (0 : Rat) < 2)))

/-- The absolute signed value is the magnitude. -/
theorem f32SignedValue_abs (x : Word) :
    (f32SignedValue x).abs = f32Value x := by
  by_cases h : f32Sign x
  · rw [f32SignedValue_of_sign_true x h, Rat.abs_neg,
      Rat.abs_of_nonneg (f32Value_nonneg x)]
  · have hf : f32Sign x = false := by
      cases hs : f32Sign x <;> simp_all
    rw [f32SignedValue_of_sign_false x hf,
      Rat.abs_of_nonneg (f32Value_nonneg x)]

/-- Two one-sided bounds give a rational absolute bound. -/
theorem rat_abs_le_of_bounds {d B : Rat} (h1 : d ≤ B) (h2 : -d ≤ B) :
    d.abs ≤ B := by
  unfold Rat.abs
  split
  · assumption
  · assumption

/-- Negating both operands preserves the absolute difference. -/
theorem rat_abs_neg_sub_neg (a b : Rat) :
    (-a - -b).abs = (a - b).abs := by
  rw [show -a - -b = b - a by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]]
  rw [Rat.abs_sub_comm]

/-- The signed rounded product is within half an ulp of the exact product. -/
theorem f32SignedValue_fp32Mul_halfUlp (a b : Word)
    (hab : 127 ≤ f32Exp a + f32Exp b)
    (he : 1 ≤ fp32MulExp a b) (he2 : fp32MulExp a b ≤ 254) :
    (f32SignedValue (fp32Mul a b) -
        f32SignedValue a * f32SignedValue b).abs ≤
      f32HalfUlp (fp32Mul a b) := by
  have hm := f32Value_fp32Mul_halfUlp a b hab he he2
  have hbase := rat_abs_le_of_bounds hm.1 (by simpa [Rat.neg_sub] using hm.2)
  cases ha : f32Sign a <;> cases hb : f32Sign b <;>
    simpa [f32SignedValue, fpMulSign, ha, hb,
      f32Sign_fp32Mul a b he2, Rat.abs_neg, Rat.abs_sub_comm,
      rat_abs_neg_sub_neg,
      Rat.neg_mul, Rat.mul_neg,
      Rat.neg_neg, Rat.add_comm, Rat.add_left_comm,
      Rat.add_assoc] using hbase

/-- `-1.0` scales to `2^150` (magnitude one). -/
theorem f32Scaled_negone : f32Scaled f32NegOne = 2 ^ 150 := by
  unfold f32Scaled
  decide

/-- `-1.0` has magnitude one. -/
theorem f32Value_negone : f32Value f32NegOne = 1 :=
  f32Value_of_scaled_eq (by simpa using f32Scaled_negone)

/-- `-1.0` has signed value `-1`. -/
theorem f32SignedValue_negone : f32SignedValue f32NegOne = -1 := by
  rw [f32SignedValue_of_sign_true _ (by decide : f32Sign f32NegOne = true),
    f32Value_negone]

/-- `-1.0 x 2.0` has signed value `-2`. -/
theorem f32SignedValue_mul_negone_two :
    f32SignedValue (fp32Mul f32NegOne f32Two) = -2 := by
  rw [f32SignedValue_of_sign_true _ f32Sign_mul_negone_two,
    f32Value_mul_negone_two]

end IntelGpu
