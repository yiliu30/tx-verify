-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SumError

@[expose] public section

/-!
# Rational absolute-value bounds

Core Rat lacks the triangle inequality and multiplicativity of `abs`. This
module proves them, then the product-of-approximations error lemma used by
the softmax normalization: `|a*b - a0*b0| <= |a-a0|*|b0| + |a|*|b-b0|`.
-/

namespace IntelGpu

theorem rat_abs_nonneg (x : Rat) : 0 ≤ x.abs := by
  by_cases h : 0 ≤ x
  · rw [Rat.abs_of_nonneg h]
    exact h
  · have hx0 : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have h0 : (0 : Rat) ≤ -x := by simpa using Rat.neg_le_neg hx0
    rw [Rat.abs_of_nonpos hx0]
    exact h0

theorem rat_add_nonpos {a b : Rat} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have h1 : a + b ≤ 0 + b := (Rat.add_le_add_right (c := b)).mpr ha
  have h2 : 0 + b ≤ 0 := by
    rw [Rat.zero_add]
    exact hb
  exact Rat.le_trans h1 h2

theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ x + y := Rat.add_nonneg hx hy
      rw [Rat.abs_of_nonneg hxy, Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy]
      exact Rat.le_refl
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hny : y ≤ -y := by
        have h0 : (0 : Rat) ≤ -y := by simpa using Rat.neg_le_neg hy0
        exact Rat.le_trans hy0 h0
      have hnx : -x ≤ x := by
        have h0 : -x ≤ 0 := by simpa using Rat.neg_le_neg hx
        exact Rat.le_trans h0 hx
      rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos hy0]
      by_cases hxy : 0 ≤ x + y
      · rw [Rat.abs_of_nonneg hxy]
        exact (Rat.add_le_add_left (c := x)).mpr hny
      · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hxy)), Rat.neg_add]
        exact (Rat.add_le_add_right (c := -y)).mpr hnx
  · have hx0 : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    by_cases hy : 0 ≤ y
    · have hnx : x ≤ -x := by
        have h0 : (0 : Rat) ≤ -x := by simpa using Rat.neg_le_neg hx0
        exact Rat.le_trans hx0 h0
      have hny : -y ≤ y := by
        have h0 : -y ≤ 0 := by simpa using Rat.neg_le_neg hy
        exact Rat.le_trans h0 hy
      rw [Rat.abs_of_nonpos hx0, Rat.abs_of_nonneg hy]
      by_cases hxy : 0 ≤ x + y
      · rw [Rat.abs_of_nonneg hxy]
        exact (Rat.add_le_add_right (c := y)).mpr hnx
      · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hxy)), Rat.neg_add]
        exact (Rat.add_le_add_left (c := -x)).mpr hny
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hxy : x + y ≤ 0 := rat_add_nonpos hx0 hy0
      rw [Rat.abs_of_nonpos hxy, Rat.abs_of_nonpos hx0, Rat.abs_of_nonpos hy0,
        Rat.neg_add]
      exact Rat.le_refl

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  by_cases hx : 0 ≤ x
  · have hxa : x.abs = x := Rat.abs_of_nonneg hx
    by_cases hy : 0 ≤ y
    · have hya : y.abs = y := Rat.abs_of_nonneg hy
      have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
      rw [Rat.abs_of_nonneg hxy, hxa, hya]
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hya : y.abs = -y := Rat.abs_of_nonpos hy0
      have hxy : x * y ≤ 0 := by
        have h := Rat.mul_le_mul_of_nonneg_left hy0 hx
        rwa [Rat.mul_zero] at h
      rw [Rat.abs_of_nonpos hxy, hxa, hya, Rat.mul_neg]
  · have hx0 : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    have hxa : x.abs = -x := Rat.abs_of_nonpos hx0
    by_cases hy : 0 ≤ y
    · have hya : y.abs = y := Rat.abs_of_nonneg hy
      have hxy : x * y ≤ 0 := by
        have h := Rat.mul_le_mul_of_nonneg_right hx0 hy
        rwa [Rat.zero_mul] at h
      rw [Rat.abs_of_nonpos hxy, hxa, hya, ← Rat.neg_mul]
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hxa : x.abs = -x := Rat.abs_of_nonpos hx0
      have hya : y.abs = -y := Rat.abs_of_nonpos hy0
      have hx0' : (0 : Rat) ≤ -x := by simpa using Rat.neg_le_neg hx0
      have hy0' : (0 : Rat) ≤ -y := by simpa using Rat.neg_le_neg hy0
      have hxy : 0 ≤ x * y := by
        have h := Rat.mul_nonneg hx0' hy0'
        rwa [show -x * -y = x * y by
          rw [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg]] at h
      rw [Rat.abs_of_nonneg hxy, hxa, hya]
      rw [show -x * -y = x * y by
        rw [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg]]

theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d := Rat.mul_le_mul_of_nonneg_left hcd hb
  exact Rat.le_trans h1 h2

theorem rat_add_cancel_form (A B C : Rat) :
    (A + -C) + (B + -A) = B + -C := by
  rw [Rat.add_assoc]
  rw [← Rat.add_assoc (-C) B (-A)]
  rw [Rat.add_comm (-C) B]
  rw [← Rat.add_assoc A (B + -C) (-A)]
  rw [Rat.add_left_comm A B (-C)]
  rw [Rat.add_assoc B (A + -C) (-A)]
  rw [Rat.add_comm (A + -C) (-A)]
  rw [← Rat.add_assoc (-A) A (-C)]
  rw [Rat.neg_add_cancel]
  rw [Rat.zero_add]

theorem rat_mul_sub_mul (a a0 b b0 : Rat) :
    a * b - a0 * b0 = (a - a0) * b0 + a * (b - b0) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_mul, Rat.mul_add, Rat.mul_neg, Rat.neg_mul]
  exact (rat_add_cancel_form (a * b0) (a * b) (a0 * b0)).symm

theorem rat_abs_mul_sub (a a0 b b0 : Rat) :
    (a * b - a0 * b0).abs ≤
      (a - a0).abs * b0.abs + a.abs * (b - b0).abs := by
  rw [rat_mul_sub_mul]
  calc
    ((a - a0) * b0 + a * (b - b0)).abs
        ≤ ((a - a0) * b0).abs + (a * (b - b0)).abs := rat_abs_add_le _ _
    _ = (a - a0).abs * b0.abs + a.abs * (b - b0).abs := by
      rw [rat_abs_mul, rat_abs_mul]

theorem rat_abs_mul_error {a a0 b b0 A B da db : Rat}
    (hda : (a - a0).abs ≤ da) (hdb : (b - b0).abs ≤ db)
    (hA : a.abs ≤ A) (hB : b0.abs ≤ B)
    (hda0 : 0 ≤ da) (hA0 : 0 ≤ A) :
    (a * b - a0 * b0).abs ≤ da * B + A * db := by
  refine Rat.le_trans (rat_abs_mul_sub a a0 b b0) ?_
  exact rat_add_le_add
    (rat_mul_le_mul hda hB (rat_abs_nonneg b0) hda0)
    (rat_mul_le_mul hA hdb (rat_abs_nonneg (b - b0)) hA0)


end IntelGpu
