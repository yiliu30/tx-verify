-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32WeightedSum

@[expose] public section

/-!
# Signed weighted-sum error

PV values are signed, so the weighted-sum bridge needs the magnitude
budget: `(x - y) * v <= d * |v|` for any sign of `v`. Each term is a
quadruple `(model, exact, budget, signed value)`; the budgets sum over the
absolute magnitudes.
-/

namespace IntelGpu

theorem rat_mul_le_abs_mul_abs (x y : Rat) : x * y ≤ x.abs * y.abs := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy]
      exact Rat.le_refl
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hxy : x * y ≤ 0 := by
        have h := Rat.mul_le_mul_of_nonneg_left hy0 hx
        rwa [Rat.mul_zero] at h
      have hya : y.abs = -y := Rat.abs_of_nonpos hy0
      have hpos : 0 ≤ x * -y := Rat.mul_nonneg hx (by simpa using Rat.neg_le_neg hy0)
      rw [Rat.abs_of_nonneg hx, hya]
      exact Rat.le_trans hxy hpos
  · have hx0 : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    by_cases hy : 0 ≤ y
    · have hxy : x * y ≤ 0 := by
        have h := Rat.mul_le_mul_of_nonneg_right hx0 hy
        rwa [Rat.zero_mul] at h
      have hxa : x.abs = -x := Rat.abs_of_nonpos hx0
      have hpos : 0 ≤ -x * y := Rat.mul_nonneg (by simpa using Rat.neg_le_neg hx0) hy
      rw [hxa, Rat.abs_of_nonneg hy]
      exact Rat.le_trans hxy hpos
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hxa : x.abs = -x := Rat.abs_of_nonpos hx0
      have hya : y.abs = -y := Rat.abs_of_nonpos hy0
      rw [hxa, hya]
      rw [show -x * -y = x * y by rw [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg]]
      exact Rat.le_refl

/-- The model weighted sum of the term quadruples. -/
def ratQuadModel : List (Rat × Rat × Rat × Rat) → Rat
  | [] => 0
  | (x, _, _, v) :: rest => x * v + ratQuadModel rest

/-- The exact weighted sum of the term quadruples. -/
def ratQuadExact : List (Rat × Rat × Rat × Rat) → Rat
  | [] => 0
  | (_, y, _, v) :: rest => y * v + ratQuadExact rest

/-- The magnitude-weighted budget sum of the term quadruples. -/
def ratQuadBudget : List (Rat × Rat × Rat × Rat) → Rat
  | [] => 0
  | (_, _, d, v) :: rest => d * v.abs + ratQuadBudget rest

/-- Termwise two-sided budgets with nonnegative budget values. -/
def RatQuadTermwise : List (Rat × Rat × Rat × Rat) → Prop
  | [] => True
  | (x, y, d, _) :: rest =>
      x - y ≤ d ∧ y - x ≤ d ∧ 0 ≤ d ∧ RatQuadTermwise rest

/-- The signed weighted sums differ by at most the magnitude-weighted
budget sum. -/
theorem ratQuad_error : ∀ (l : List (Rat × Rat × Rat × Rat)),
    RatQuadTermwise l →
    ratQuadModel l - ratQuadExact l ≤ ratQuadBudget l ∧
      ratQuadExact l - ratQuadModel l ≤ ratQuadBudget l
  | [], _ => by
    constructor <;>
      (show (0 : Rat) - 0 ≤ 0
       rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
       exact Rat.le_refl)
  | (x, y, d, v) :: rest, h => by
    obtain ⟨h1, h2, hd0, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := ratQuad_error rest hrest
    have habs : (x - y).abs ≤ d :=
      rat_abs_le_of_bounds h1 (by simpa [Rat.neg_sub] using h2)
    have htv : (x - y) * v ≤ d * v.abs :=
      Rat.le_trans (rat_mul_le_abs_mul_abs (x - y) v)
        (Rat.mul_le_mul_of_nonneg_right habs (rat_abs_nonneg v))
    have hnx : (-(x - y)).abs ≤ d := by simpa [Rat.abs_neg] using habs
    have htv2 : (-(x - y)) * v ≤ d * v.abs :=
      Rat.le_trans (rat_mul_le_abs_mul_abs (-(x - y)) v)
        (Rat.mul_le_mul_of_nonneg_right hnx (rat_abs_nonneg v))
    constructor
    · rw [ratQuadModel, ratQuadExact, ratQuadBudget, rat_add_sub_add]
      rw [show x * v - y * v = (x - y) * v from (rat_sub_mul x y v).symm]
      exact rat_add_le_add htv ih1
    · rw [ratQuadModel, ratQuadExact, ratQuadBudget, rat_add_sub_add]
      rw [show y * v - x * v = (-(x - y)) * v from by
        rw [← rat_sub_mul y x v, ← Rat.neg_sub x y]]
      exact rat_add_le_add htv2 ih2
