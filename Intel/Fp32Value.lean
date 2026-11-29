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

end IntelGpu
