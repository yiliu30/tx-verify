-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalMixed
public import Intel.Fp32SubnormalValue

@[expose] public section

/-!
# The mixed product value bound

The stage-494 scaled grid bound divided back into values: the encoded
mixed product is within half a subnormal ulp (`2^-150`) of the exact
subnormal-times-normal product value.
-/

namespace IntelGpu

theorem f32SubValue_mul_two_pow_149 (x : Word) :
    f32SubValue x * (2 : Rat) ^ 149 = (f32Frac x : Rat) := by
  unfold f32SubValue
  exact Rat.div_mul_cancel (by
    simp only [Rat.natCast_eq_zero_iff, ne_eq]
    decide)

theorem rat_div_149_mul_150 (fa : Nat) :
    (fa : Rat) / (2 : Rat) ^ 149 * (2 : Rat) ^ 150 = (fa : Rat) * 2 := by
  rw [Rat.div_def]
  rw [Rat.mul_assoc]
  rw [← Rat.zpow_natCast (2 : Rat) 149, ← Rat.zpow_neg,
    ← Rat.zpow_natCast (2 : Rat) 150]
  rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have h : (-(↑(149 : Nat) : Int)) + (↑(150 : Nat) : Int) = 1 := by decide
  rw [h]
  have h1 : (2 : Rat) ^ ((1 : Int)) = 2 := Rat.pow_one 2
  rw [h1]

theorem rat_mul_mul_swap (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc b c d, ← Rat.mul_assoc a (b * c) d,
    Rat.mul_comm b c, ← Rat.mul_assoc a c b, Rat.mul_assoc (a * c) b d]

theorem rat_mixed_scaled_mul (fa S : Nat) :
    (fa : Rat) / (2 : Rat) ^ 149 * ((S : Rat) / (2 : Rat) ^ 150) *
        (2 : Rat) ^ 300 = ((fa * S * 2 : Nat) : Rat) := by
  rw [rat_two_pow_300_eq]
  rw [rat_mul_mul_swap]
  rw [rat_div_149_mul_150 fa]
  rw [Rat.div_mul_cancel (by
    simp only [Rat.natCast_eq_zero_iff, ne_eq]
    decide : ((2 : Rat) ^ 150) ≠ 0)]
  rw [Rat.mul_assoc, Rat.mul_comm (2 : Rat) (S : Rat), ← Rat.mul_assoc]
  simp only [Nat.mul_assoc, Rat.natCast_mul, ← rat_two_eq_natCast]
  exact Rat.mul_assoc (fa : Rat) (S : Rat) 2

theorem f32SubValue_mul_f32Value_mul_two_pow_300 (a b : Word) :
    (f32SubValue a * f32Value b) * (2 : Rat) ^ 300 =
      ((f32Frac a * f32Scaled b * 2 : Nat) : Rat) := by
  rw [f32Value_eq_scaled_div]
  unfold f32SubValue
  exact rat_mixed_scaled_mul (f32Frac a) (f32Scaled b)


end IntelGpu
