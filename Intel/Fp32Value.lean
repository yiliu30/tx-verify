-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32MulResult

@[expose] public section

/-!
# The FP32 value domain

`f32Value x = f32Sig x * 2^exp / 2^150` reads a normal word as a rational
value. The encoder and the rounded product become monomials in this
domain, the base for the value-level error translation.
-/

namespace IntelGpu

/-- The rational value of a normal FP32 word. -/
def f32Value (x : Word) : Rat :=
  (f32Sig x : Rat) * (2 : Rat) ^ f32Exp x / (2 : Rat) ^ 150

theorem f32Value_encodeF32Normal (sign : Bool) (e f : Nat)
    (he : e ≤ 255) (hf : f < 2 ^ 23) :
    f32Value (encodeF32Normal sign e f) =
      ((2 ^ 23 + f : Nat) : Rat) * (2 : Rat) ^ e / (2 : Rat) ^ 150 := by
  unfold f32Value
  have hs : f32Sig (encodeF32Normal sign e f) = 2 ^ 23 + f := by
    unfold f32Sig
    rw [f32Frac_encodeF32Normal sign e f he hf]
  rw [hs, f32Exp_encodeF32Normal sign e f he hf]

/-- The rounded product is the monomial of its final significand and
carry-adjusted exponent. -/
theorem f32Value_fp32Mul (a b : Word) (he2 : fp32MulExp a b ≤ 254) :
    f32Value (fp32Mul a b) =
      (fpMulSigFinal (fpMulSig a b) : Rat) * (2 : Rat) ^ fp32MulExp a b /
        (2 : Rat) ^ 150 := by
  have hp1 := (fpMulSig_bounds a b).1
  have hp2 := (fpMulSig_bounds a b).2
  have hfrac := fpMulSigFinal_frac_lt (fpMulSig a b) hp1 hp2
  have hle : fp32MulExp a b ≤ 255 := by omega
  have hrange := fpMulSigFinal_range (fpMulSig a b) hp1 hp2
  unfold f32Value fp32Mul
  have hs : f32Sig (encodeF32Normal (fpMulSign a b) (fp32MulExp a b)
      (fpMulSigFinal (fpMulSig a b) - 2 ^ 23)) =
      fpMulSigFinal (fpMulSig a b) := by
    unfold f32Sig
    rw [f32Frac_encodeF32Normal _ _ _ hle hfrac]
    omega
  rw [hs, f32Exp_encodeF32Normal _ _ _ hle hfrac]

/-- The integer half-ulp bound on the rounded product. -/
theorem fpMulRoundNat_error (p : Nat) :
    (fpMulRoundNat p : Int) - (p : Int) ≤ (2 ^ (fpMulShift p - 1) : Nat) ∧
    (p : Int) - (fpMulRoundNat p : Int) ≤ (2 ^ (fpMulShift p - 1) : Nat) := by
  obtain ⟨hlo, hhi⟩ := fpMulRoundNat_half p
  constructor <;> omega

/-- The FP32 value 1.0. -/
def f32One : Word := encodeF32Normal false 127 0

/-- The FP32 value 2.0. -/
def f32Two : Word := encodeF32Normal false 128 0

set_option maxRecDepth 1000000 in
/-- The 1.0 x 2.0 significand product is exactly two 24-bit significands. -/
theorem fpMulSig_one_two : fpMulSig f32One f32Two = 2 ^ 23 * 2 ^ 23 := by
  unfold fpMulSig f32Sig f32Frac f32One f32Two encodeF32Normal
  decide

set_option maxRecDepth 1000000 in
/-- The 1.0 x 2.0 product has biased exponent 128. -/
theorem f32Exp_mul_one_two : f32Exp (fp32Mul f32One f32Two) = 128 := by
  decide

set_option maxRecDepth 1000000 in
/-- The 1.0 x 2.0 product has zero fraction. -/
theorem f32Frac_mul_one_two : f32Frac (fp32Mul f32One f32Two) = 0 := by
  decide

set_option maxRecDepth 1000000 in
/-- The 1.0 x 2.0 product is positive. -/
theorem f32Sign_mul_one_two : f32Sign (fp32Mul f32One f32Two) = false := by
  decide

/-- The FP32 value 1.5. -/
def f32OneHalf : Word := encodeF32Normal false 127 (2 ^ 22)

set_option maxRecDepth 1000000 in
/-- 1.5 x 2.0 keeps the fraction and exponent. -/
theorem f32Frac_mul_onehalf_two : f32Frac (fp32Mul f32OneHalf f32Two) = 2 ^ 22 := by
  decide

set_option maxRecDepth 1000000 in
/-- 1.5 x 2.0 has biased exponent 128. -/
theorem f32Exp_mul_onehalf_two : f32Exp (fp32Mul f32OneHalf f32Two) = 128 := by
  decide

set_option maxRecDepth 1000000 in
/-- 1.5 x 2.0 has significand `2^23 + 2^22`. -/
theorem f32Sig_mul_onehalf_two :
    f32Sig (fp32Mul f32OneHalf f32Two) = 2 ^ 23 + 2 ^ 22 := by
  unfold f32Sig
  rw [show f32Frac (fp32Mul f32OneHalf f32Two) = 2 ^ 22 by decide]

/-- The FP32 value 3.0. -/
def f32Three : Word := encodeF32Normal false 128 (2 ^ 22)

/-- The FP32 value 0.5. -/
def f32Half : Word := encodeF32Normal false 126 0

/-- The FP32 value -1.0. -/
def f32NegOne : Word := encodeF32Normal true 127 0

set_option maxRecDepth 1000000 in
theorem f32Exp_mul_three_half : f32Exp (fp32Mul f32Three f32Half) = 127 := by
  decide

set_option maxRecDepth 1000000 in
theorem f32Frac_mul_three_half : f32Frac (fp32Mul f32Three f32Half) = 2 ^ 22 := by
  decide

set_option maxRecDepth 1000000 in
theorem f32Sign_mul_negone_two : f32Sign (fp32Mul f32NegOne f32Two) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem f32Exp_mul_negone_two : f32Exp (fp32Mul f32NegOne f32Two) = 128 := by
  decide

set_option maxRecDepth 1000000 in
theorem f32Frac_mul_negone_two : f32Frac (fp32Mul f32NegOne f32Two) = 0 := by
  decide

set_option maxRecDepth 1000000 in
/-- 3.0 x 3.0 exercises the 24-bit shift: biased exponent 130. -/
theorem f32Exp_mul_three_three : f32Exp (fp32Mul f32Three f32Three) = 130 := by
  decide

set_option maxRecDepth 1000000 in
/-- 3.0 x 3.0 has fraction `2^20` (9.0 = 1.125 * 2^3). -/
theorem f32Frac_mul_three_three : f32Frac (fp32Mul f32Three f32Three) = 2 ^ 20 := by
  decide

end IntelGpu




