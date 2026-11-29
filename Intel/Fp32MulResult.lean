-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32Encode

@[expose] public section

/-!
# FP32 multiply result composition

The result's sign is the xor of the operand signs; the exponent adds the
biased exponents and a carry when the rounded significand reaches `2^24`.
The final significand is `2^23` on a carry and the rounded quotient
otherwise, so its fraction is `sig - 2^23`.
-/

namespace IntelGpu

/-- The product sign is the xor of the operand signs. -/
def fpMulSign (a b : Word) : Bool := f32Sign a != f32Sign b

/-- The binade carry: the rounded significand reached `2^24`. -/
def fpMulCarry (p : Nat) : Nat := if fpMulRoundSig p = 2 ^ 24 then 1 else 0

/-- The final 24-bit significand (carry renormalizes to `2^23`). -/
def fpMulSigFinal (p : Nat) : Nat :=
  if fpMulCarry p = 1 then 2 ^ 23 else fpMulRoundSig p

theorem fpMulCarry_le (p : Nat) : fpMulCarry p ≤ 1 := by
  unfold fpMulCarry
  split <;> decide

theorem fpMulSigFinal_range (p : Nat) (h1 : 2 ^ 46 ≤ p) (h2 : p < 2 ^ 48) :
    2 ^ 23 ≤ fpMulSigFinal p ∧ fpMulSigFinal p < 2 ^ 24 := by
  have hr := fpMulRoundSig_range p h1 h2
  have hcarry : fpMulCarry p = if fpMulRoundSig p = 2 ^ 24 then 1 else 0 := rfl
  by_cases hc : fpMulRoundSig p = 2 ^ 24
  · have hc1 : fpMulCarry p = 1 := by rw [hcarry, if_pos hc]
    unfold fpMulSigFinal
    rw [if_pos hc1]
    decide
  · have hc0 : fpMulCarry p = 0 := by rw [hcarry, if_neg hc]
    have hne : fpMulCarry p ≠ 1 := by rw [hc0]; decide
    unfold fpMulSigFinal
    rw [if_neg hne]
    exact ⟨hr.1, by omega⟩

theorem fpMulSigFinal_frac_lt (p : Nat) (h1 : 2 ^ 46 ≤ p) (h2 : p < 2 ^ 48) :
    fpMulSigFinal p - 2 ^ 23 < 2 ^ 23 := by
  have h := fpMulSigFinal_range p h1 h2
  omega

/-- The product's biased exponent: the operand exponents minus the bias,
plus one when the 24-bit shift renormalizes and one more on the rounding
carry. -/
def fp32MulExp (a b : Word) : Nat :=
  f32Exp a + f32Exp b - 127 +
    (if fpMulShift (fpMulSig a b) = 24 then 1 else 0) +
    fpMulCarry (fpMulSig a b)

/-- The FP32 product of two normal values, rounded to nearest-even. -/
def fp32Mul (a b : Word) : Word :=
  encodeF32Normal (fpMulSign a b) (fp32MulExp a b)
    (fpMulSigFinal (fpMulSig a b) - 2 ^ 23)

/-- The product of two normal values decodes back to its fields. -/
theorem decodeF32_fp32Mul (a b : Word)
    (ha : 1 ≤ f32Exp a) (ha2 : f32Exp a ≤ 254)
    (hb : 1 ≤ f32Exp b) (hb2 : f32Exp b ≤ 254)
    (he : 1 ≤ fp32MulExp a b) (he2 : fp32MulExp a b ≤ 254) :
    decodeF32 (fp32Mul a b) =
      .normal (fpMulSign a b) (fp32MulExp a b)
        (fpMulSigFinal (fpMulSig a b) - 2 ^ 23) := by
  obtain ⟨hp1, hp2⟩ := fpMulSig_bounds a b
  have hfrac := fpMulSigFinal_frac_lt (fpMulSig a b) hp1 hp2
  have hle : fp32MulExp a b ≤ 255 := by omega
  have hexp : f32Exp (fp32Mul a b) = fp32MulExp a b :=
    f32Exp_encodeF32Normal _ _ _ hle hfrac
  have hsign : f32Sign (fp32Mul a b) = fpMulSign a b :=
    f32Sign_encodeF32Normal _ _ _ hle hfrac
  have hf : f32Frac (fp32Mul a b) =
      fpMulSigFinal (fpMulSig a b) - 2 ^ 23 :=
    f32Frac_encodeF32Normal _ _ _ hle hfrac
  have hdec : decodeF32 (fp32Mul a b) =
      .normal (f32Sign (fp32Mul a b)) (f32Exp (fp32Mul a b))
        (f32Frac (fp32Mul a b)) :=
    decodeF32_normal (fp32Mul a b) (by rw [hexp]; exact he)
      (by rw [hexp]; exact he2)
  rw [hdec, hexp, hsign, hf]

end IntelGpu
