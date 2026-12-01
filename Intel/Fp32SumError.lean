-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalFTZ

@[expose] public section

/-!
# Rational sum error accumulation

A list-level bound for dot products: if every approximate term is within
its budget of the exact term, the approximate sum is within the summed
budgets of the exact sum. This is the reusable composition step for the
QK and PV dot products.
-/

namespace IntelGpu

/-- Right-fold sum of rationals. -/
def ratSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + ratSum xs

/-- Matching triples of terms with two-sided error budgets. -/
def RatTermwise : List Rat → List Rat → List Rat → Prop
  | [], [], [] => True
  | x :: xs, y :: ys, d :: ds => x - y ≤ d ∧ y - x ≤ d ∧ RatTermwise xs ys ds
  | _, _, _ => False

theorem rat_add_sub_add (x y a b : Rat) :
    x + a - (y + b) = (x - y) + (a - b) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
  rw [Rat.add_assoc x a (-y + -b)]
  rw [← Rat.add_assoc a (-y) (-b)]
  rw [Rat.add_comm a (-y)]
  rw [Rat.add_assoc (-y) a (-b)]
  rw [← Rat.add_assoc x (-y) (a + -b)]

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans
    ((Rat.add_le_add_right (a := a) (b := b) (c := c)).mpr h1)
    ((Rat.add_le_add_left (a := c) (b := d) (c := b)).mpr h2)

/-- Summed error budget: the approximate sum is within the budget sum of
the exact sum, in both directions. -/
theorem ratSum_error : ∀ (xs ys ds : List Rat), RatTermwise xs ys ds →
    ratSum xs - ratSum ys ≤ ratSum ds ∧ ratSum ys - ratSum xs ≤ ratSum ds
  | [], [], [], _ => by
    constructor <;>
      (show (0 : Rat) - 0 ≤ 0
       rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
       exact Rat.le_refl)
  | x :: xs, y :: ys, d :: ds, h => by
    obtain ⟨hxy, hyx, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := ratSum_error xs ys ds hrest
    constructor
    · rw [ratSum, ratSum, ratSum, rat_add_sub_add]
      exact rat_add_le_add hxy ih1
    · rw [ratSum, ratSum, ratSum, rat_add_sub_add]
      exact rat_add_le_add hyx ih2
  | [], [], _ :: _, h => by simp [RatTermwise] at h
  | [], _ :: _, [], h => by simp [RatTermwise] at h
  | [], _ :: _, _ :: _, h => by simp [RatTermwise] at h
  | _ :: _, [], [], h => by simp [RatTermwise] at h
  | _ :: _, [], _ :: _, h => by simp [RatTermwise] at h
  | _ :: _, _ :: _, [], h => by simp [RatTermwise] at h


end IntelGpu
