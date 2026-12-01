-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalValue
public import Intel.Fp32SubnormalBounds

@[expose] public section

/-!
# Flags of the subnormal multiply

The inexact flag of the subnormal rounding: the exact significand product
misses the `2^(151 - (ea + eb))` grid. An exact model result reproduces the
exact product value with zero error; an inexact result is off the grid.
-/

namespace IntelGpu

/-- The rounding is exact exactly when the product is on the grid. -/
theorem roundShiftEven_mul_eq_iff (p s : Nat) (hs : 0 < s) :
    roundShiftEven p s * 2 ^ s = p ↔ p % 2 ^ s = 0 := by
  constructor
  · intro h
    rw [← h, Nat.mul_comm]
    exact Nat.mul_mod_right _ _
  · intro h
    rw [roundShiftEven_exact p s hs h]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)

/-- The inexact flag of the subnormal rounding. -/
def f32SubMulInexact (a b : Word) : Bool :=
  decide (fpMulSig a b % 2 ^ f32SubMulShift a b ≠ 0)

/-- The flag is set exactly when the rounded result is off the grid. -/
theorem f32SubMulInexact_iff (a b : Word)
    (hab : f32Exp a + f32Exp b ≤ 150) :
    f32SubMulInexact a b = true ↔
      f32SubMulFrac a b * 2 ^ f32SubMulShift a b ≠ fpMulSig a b := by
  unfold f32SubMulInexact f32SubMulFrac
  rw [decide_eq_true_eq]
  have hiff := roundShiftEven_mul_eq_iff (fpMulSig a b) (f32SubMulShift a b)
    (f32SubMulShift_pos a b hab)
  constructor
  · intro h hgrid
    exact h (hiff.mp hgrid)
  · intro h hmod
    exact h (hiff.mpr hmod)

/-- An exact model result has zero error against the exact product value. -/
theorem f32SubValue_f32SubMulWord_exact (a b : Word) (s : Bool)
    (hab : f32Exp a + f32Exp b ≤ 150)
    (hf23 : f32SubMulFrac a b < 2 ^ 23)
    (h : f32SubMulFrac a b * 2 ^ f32SubMulShift a b = fpMulSig a b) :
    f32SubValue (f32SubMulWord s a b) = f32Value a * f32Value b := by
  let D : Rat := (2 : Rat) ^ 300
  have hDne : D ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have hnat : f32SubMulFrac a b * 2 ^ 151 =
      fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) := by
    rw [← f32SubMulShift_add a b hab, Nat.pow_add, ← Nat.mul_assoc, h]
  have hL : f32SubValue (f32SubMulWord s a b) * D =
      ((f32SubMulFrac a b * 2 ^ 151 : Nat) : Rat) :=
    f32SubValue_encode_mul_two_pow_300 s (f32SubMulFrac a b) hf23
  have hR : (f32Value a * f32Value b) * D =
      ((fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) : Nat) : Rat) := by
    rw [f32Value_mul_mul_two_pow_300, f32Scaled_mul]
  have hmul : f32SubValue (f32SubMulWord s a b) * D =
      (f32Value a * f32Value b) * D := by
    rw [hL, hR, hnat]
  calc
    f32SubValue (f32SubMulWord s a b) =
        f32SubValue (f32SubMulWord s a b) * D * D⁻¹ := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]
    _ = (f32Value a * f32Value b) * D * D⁻¹ := by rw [hmul]
    _ = f32Value a * f32Value b := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]

/-- The underflow flag: the rounded fraction is below the normal range. -/
def f32SubMulUnderflow (a b : Word) : Bool :=
  decide (f32SubMulFrac a b < 2 ^ 23)

theorem f32SubMulUnderflow_iff (a b : Word) :
    f32SubMulUnderflow a b = true ↔ f32SubMulFrac a b < 2 ^ 23 := by
  unfold f32SubMulUnderflow
  rw [decide_eq_true_eq]


end IntelGpu
