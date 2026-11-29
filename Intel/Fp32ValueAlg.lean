-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32Value

@[expose] public section

/-!
# FP32 value-level checks

`f32Value` reads a normal word as a rational. The value checks reduce the
significand-exponent monomial to a natural-number identity and cast it back
to `Rat`, so they stay inside core Lean: the `Intel` library does not import
Mathlib.

* `f32Scaled x = f32Sig x * 2^f32Exp x` is the numerator over `2^150`;
* `f32Value_of_scaled_eq` turns `f32Scaled x = n * 2^150` into `f32Value x = n`;
* the products 1.0 x 2.0, 1.5 x 2.0, 3.0 x 3.0 and -1.0 x 2.0 are checked.
-/

namespace IntelGpu

/-- The significand-exponent product: `f32Value` scaled by `2^150`. -/
def f32Scaled (x : Word) : Nat :=
  f32Sig x * 2 ^ f32Exp x

/-- The rational `2` is the cast of the natural number `2`. -/
theorem rat_two_eq_natCast : (2 : Rat) = ((2 : Nat) : Rat) := rfl

/-- A normal word's value is its scaled integer over `2^150`. -/
theorem f32Value_eq_scaled_div (x : Word) :
    f32Value x = ((f32Scaled x : Nat) : Rat) / (2 : Rat) ^ 150 := by
  unfold f32Value f32Scaled
  rw [rat_two_eq_natCast]
  rw [← Rat.natCast_pow]
  rw [← Rat.natCast_pow]
  rw [← Rat.natCast_mul]

/-- An exact scaled identity gives the rational value. -/
theorem f32Value_of_scaled_eq {x : Word} {n : Nat}
    (h : f32Scaled x = n * 2 ^ 150) :
    f32Value x = n := by
  rw [f32Value_eq_scaled_div, h, Rat.natCast_mul]
  rw [rat_two_eq_natCast]
  rw [← Rat.natCast_pow]
  exact Rat.mul_div_cancel (by
    simp only [Rat.natCast_eq_zero_iff, ne_eq]
    decide)

set_option maxRecDepth 1000000 in
/-- 1.0 x 2.0 scales to `2 * 2^150`. -/
theorem f32Scaled_mul_one_two :
    f32Scaled (fp32Mul f32One f32Two) = 2 * 2 ^ 150 := by
  unfold f32Scaled
  decide

/-- 1.0 x 2.0 has value 2. -/
theorem f32Value_mul_one_two : f32Value (fp32Mul f32One f32Two) = 2 :=
  f32Value_of_scaled_eq f32Scaled_mul_one_two

set_option maxRecDepth 1000000 in
/-- 1.5 x 2.0 scales to `3 * 2^150`. -/
theorem f32Scaled_mul_onehalf_two :
    f32Scaled (fp32Mul f32OneHalf f32Two) = 3 * 2 ^ 150 := by
  unfold f32Scaled
  decide

/-- 1.5 x 2.0 has value 3. -/
theorem f32Value_mul_onehalf_two : f32Value (fp32Mul f32OneHalf f32Two) = 3 :=
  f32Value_of_scaled_eq f32Scaled_mul_onehalf_two

set_option maxRecDepth 1000000 in
/-- 3.0 x 3.0 scales to `9 * 2^150`, the stage-409 regression. -/
theorem f32Scaled_mul_three_three :
    f32Scaled (fp32Mul f32Three f32Three) = 9 * 2 ^ 150 := by
  unfold f32Scaled
  decide

/-- 3.0 x 3.0 has value 9. -/
theorem f32Value_mul_three_three : f32Value (fp32Mul f32Three f32Three) = 9 :=
  f32Value_of_scaled_eq f32Scaled_mul_three_three

set_option maxRecDepth 1000000 in
/-- -1.0 x 2.0 has magnitude `2 * 2^150`. -/
theorem f32Scaled_mul_negone_two :
    f32Scaled (fp32Mul f32NegOne f32Two) = 2 * 2 ^ 150 := by
  unfold f32Scaled
  decide

/-- -1.0 x 2.0 has magnitude 2 (`f32Value` is unsigned). -/
theorem f32Value_mul_negone_two : f32Value (fp32Mul f32NegOne f32Two) = 2 :=
  f32Value_of_scaled_eq f32Scaled_mul_negone_two

end IntelGpu
