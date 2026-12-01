-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalValue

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



end IntelGpu
