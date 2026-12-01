-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32Softmax

@[expose] public section

/-!
# Weighted-sum error composition

The PV weighting stage: model weights within per-term budgets of the exact
weights, multiplied by nonnegative value magnitudes. The weighted sums
differ by at most the budget-weighted sum, the bridge between the softmax
row bound and the PV dot-product bound.
-/

namespace IntelGpu

theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.sub_eq_add_neg]

/-- The magnitude-weighted sum of two parallel lists. -/
def ratMulSum : List Rat → List Rat → Rat
  | x :: xs, y :: ys => x * y + ratMulSum xs ys
  | _, _ => 0

/-- Matching weight triples with nonnegative magnitudes. -/
def RatWeightedTermwise : List Rat → List Rat → List Rat → List Rat → Prop
  | x :: xs, y :: ys, d :: ds, v :: vs =>
      x - y ≤ d ∧ y - x ≤ d ∧ 0 ≤ v ∧ RatWeightedTermwise xs ys ds vs
  | [], [], [], [] => True
  | _, _, _, _ => False

/-- The weighted sums differ by at most the budget-weighted sum. -/
theorem ratMulSum_error : ∀ (ws ws0 ds vs : List Rat),
    RatWeightedTermwise ws ws0 ds vs →
    ratMulSum ws vs - ratMulSum ws0 vs ≤ ratMulSum ds vs ∧
      ratMulSum ws0 vs - ratMulSum ws vs ≤ ratMulSum ds vs
  | x :: xs, y :: ys, d :: ds, v :: vs, h => by
    obtain ⟨hxy, hyx, hv, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := ratMulSum_error xs ys ds vs hrest
    have ht1 : x * v - y * v ≤ d * v := by
      rw [← rat_sub_mul]
      exact Rat.mul_le_mul_of_nonneg_right hxy hv
    have ht2 : y * v - x * v ≤ d * v := by
      rw [← rat_sub_mul]
      exact Rat.mul_le_mul_of_nonneg_right hyx hv
    constructor
    · rw [ratMulSum, ratMulSum, ratMulSum, rat_add_sub_add]
      exact rat_add_le_add ht1 ih1
    · rw [ratMulSum, ratMulSum, ratMulSum, rat_add_sub_add]
      exact rat_add_le_add ht2 ih2
  | [], [], [], [], _ => by
    constructor <;>
      (show (0 : Rat) - 0 ≤ 0
       rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
       exact Rat.le_refl)
  | [], [], [], _ :: _, h => by simp [RatWeightedTermwise] at h
  | [], [], _ :: _, _, h => by simp [RatWeightedTermwise] at h
  | [], _ :: _, _, _, h => by simp [RatWeightedTermwise] at h
  | _ :: _, [], _, _, h => by simp [RatWeightedTermwise] at h
  | _ :: _, _ :: _, [], _, h => by simp [RatWeightedTermwise] at h


end IntelGpu
