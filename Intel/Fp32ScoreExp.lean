-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32WeightedSum

@[expose] public section

/-!
# Score-to-exp error propagation

The QK score budgets propagate through the MUFU exp: a score within
`dsig` of the exact score produces an exp within `expErr + L*dsig`, where
`L` is an explicit Lipschitz constant for the exp reference. The
Lipschitz constant is a documented modeling assumption supplied by the
caller.
-/

namespace IntelGpu

/-- The exp reference is `L`-Lipschitz. -/
def ExpLip (m : MufuModel) (L : Rat) : Prop :=
  0 ≤ L ∧ ∀ a b : Rat, (m.expRef a - m.expRef b).abs ≤ L * (a - b).abs

theorem rat_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  rw [Rat.add_assoc, ← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel,
    Rat.zero_add]

theorem rat_abs_sub_le_add (a b c : Rat) :
    (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  rw [← rat_sub_add_sub a b c]
  exact rat_abs_add_le (a - b) (b - c)

/-- A score budget propagates through the MUFU exp. -/
theorem mufu_exp_error (m : MufuModel) (hm : m.Spec) (L : Rat)
    (hL : ExpLip m L) (x : Word) (sigma dsig : Rat)
    (hx : (m.toRat x - sigma).abs ≤ dsig) :
    (m.toRat (m.expFun x) - m.expRef sigma).abs ≤ m.expErr + L * dsig := by
  have h1 : (m.toRat (m.expFun x) - m.expRef (m.toRat x)).abs ≤ m.expErr :=
    hm.1 x
  have h2 : (m.expRef (m.toRat x) - m.expRef sigma).abs ≤
      L * (m.toRat x - sigma).abs := hL.2 _ _
  have h3 : (m.expRef (m.toRat x) - m.expRef sigma).abs ≤ L * dsig :=
    Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_left hx hL.1)
  have htri := rat_abs_sub_le_add (m.toRat (m.expFun x))
    (m.expRef (m.toRat x)) (m.expRef sigma)
  exact Rat.le_trans htri (rat_add_le_add h1 h3)

/-- Termwise exp budgets from the score budgets. -/
theorem mufu_exp_termwise (m : MufuModel) (hm : m.Spec) (L : Rat)
    (hL : ExpLip m L) : ∀ (xs : List Word) (sigmas dsigs : List Rat),
    RatTermwise (xs.map m.toRat) sigmas dsigs →
    RatTermwise (xs.map fun x => m.toRat (m.expFun x))
      (sigmas.map m.expRef) (dsigs.map fun d => m.expErr + L * d)
  | [], [], [], _ => trivial
  | [], [], _ :: _, h => by simp [RatTermwise] at h
  | [], _ :: _, _, h => by simp [RatTermwise] at h
  | _ :: _, [], _, h => by simp [RatTermwise] at h
  | x :: xs, s :: ss, d :: ds, h => by
    obtain ⟨h1, h2, hrest⟩ := h
    have habs : (m.toRat x - s).abs ≤ d :=
      rat_abs_le_of_bounds h1 (by simpa [Rat.neg_sub] using h2)
    have hx := mufu_exp_error m hm L hL x s d habs
    have htwo := rat_abs_le_two_sided hx
    refine ⟨htwo.1, ?_, mufu_exp_termwise m hm L hL xs ss ds hrest⟩
    simpa [Rat.neg_sub] using htwo.2


end IntelGpu
