-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32ClassValue
public import Intel.Fp32Dot

@[expose] public section

/-!
# PV dot-product bound with FTZ weights

The PV side multiplies a softmax weight by a value word with the weight
flushed first. Normal weights contribute the signed half-ulp product
budget; FTZ subnormal weights contribute an exact zero term.
-/

namespace IntelGpu

/-- Two-sided bounds from an absolute bound. -/
theorem rat_abs_le_two_sided {a B : Rat} (h : a.abs ≤ B) :
    a ≤ B ∧ -a ≤ B := by
  by_cases h0 : 0 ≤ a
  · have ha : a.abs = a := Rat.abs_of_nonneg h0
    rw [ha] at h
    constructor
    · exact h
    · have hn : -a ≤ 0 := by
        rw [← Rat.neg_zero]
        exact Rat.neg_le_neg h0
      exact Rat.le_trans hn (Rat.le_trans h0 h)
  · have ha : a.abs = -a := by
      apply Rat.abs_of_nonpos
      exact Rat.le_of_lt (Rat.not_le.mp h0)
    rw [ha] at h
    constructor
    · have ha0 : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h0)
      have hn0 : (0 : Rat) ≤ -a := by
        rw [← Rat.neg_zero]
        exact Rat.neg_le_neg ha0
      exact Rat.le_trans ha0 (Rat.le_trans hn0 h)
    · exact h

/-- A PV term: a normal-product pair, or an FTZ subnormal weight with a
normal value. -/
def PVTermOk (p : Word × Word) : Prop :=
  f32MulOk p.1 p.2 ∨
    (f32Exp p.1 = 0 ∧ f32Frac p.1 ≠ 0 ∧
      1 ≤ f32Exp p.2 ∧ f32Exp p.2 ≤ 254)

/-- The modelled PV term values. -/
def fp32PVSignal (pairs : List (Word × Word)) : List Rat :=
  pairs.map fun p => f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2)

/-- The exact PV term values. -/
def fp32PVExact (pairs : List (Word × Word)) : List Rat :=
  pairs.map fun p => f32ClassValue (f32FlushSub p.1) * f32ClassValue p.2

/-- The per-term PV budgets: half an ulp for normal weights, zero for FTZ
subnormal weights. -/
def fp32PVBudget (pairs : List (Word × Word)) : List Rat :=
  pairs.map fun p =>
    if f32IsSubnormal p.1 then 0 else f32HalfUlp (fp32Mul p.1 p.2)

/-- Termwise PV budgets. -/
theorem fp32PV_term (p : Word × Word) (h : PVTermOk p) :
    f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2) -
        f32ClassValue (f32FlushSub p.1) * f32ClassValue p.2 ≤
      (if f32IsSubnormal p.1 then 0 else f32HalfUlp (fp32Mul p.1 p.2)) ∧
    f32ClassValue (f32FlushSub p.1) * f32ClassValue p.2 -
        f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2) ≤
      (if f32IsSubnormal p.1 then 0 else f32HalfUlp (fp32Mul p.1 p.2)) := by
  rcases h with hok | ⟨he, hf, hv1, hv2⟩
  · have hna : 1 ≤ f32Exp p.1 := hok.1.1
    have hna2 : f32Exp p.1 ≤ 254 := hok.1.2
    have hnb : 1 ≤ f32Exp p.2 := hok.2.1.1
    have hnb2 : f32Exp p.2 ≤ 254 := hok.2.1.2
    have hprod : 1 ≤ f32Exp (fp32Mul p.1 p.2) := by
      rw [f32Exp_fp32Mul p.1 p.2 hok.2.2.2.2]
      exact hok.2.2.2.1
    have hprod2 : f32Exp (fp32Mul p.1 p.2) ≤ 254 := by
      rw [f32Exp_fp32Mul p.1 p.2 hok.2.2.2.2]
      exact hok.2.2.2.2
    have hfl : f32IsSubnormal p.1 = false := f32IsSubnormal_normal p.1 hna
    have hmul : fp32MulFull (f32FlushSub p.1) p.2 = fp32Mul p.1 p.2 := by
      rw [f32FlushSub_normal p.1 hna]
      exact fp32MulFull_of_mulOk p.1 p.2 hok
    have hv : f32ClassValue p.2 = f32SignedValue p.2 :=
      f32ClassValue_normal p.2 hnb hnb2
    have hw : f32ClassValue (f32FlushSub p.1) = f32SignedValue p.1 := by
      rw [f32FlushSub_normal p.1 hna]
      exact f32ClassValue_normal p.1 hna hna2
    have hpv : f32ClassValue (fp32Mul p.1 p.2) =
        f32SignedValue (fp32Mul p.1 p.2) := f32ClassValue_normal _ hprod hprod2
    have hb := rat_abs_le_two_sided
      (f32SignedValue_fp32Mul_halfUlp p.1 p.2 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2)
    rw [hfl, hmul, hpv, hw, hv]
    simpa [Rat.neg_sub] using hb
  · have hfl : f32IsSubnormal p.1 = true := f32IsSubnormal_subnormal p.1 he hf
    have hz : f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2) = 0 :=
      f32ClassValue_fp32MulFull_flush_left_subnormal p.1 p.2 he hf hv1 hv2
    have hw : f32ClassValue (f32FlushSub p.1) = 0 :=
      f32ClassValue_flushSub_subnormal p.1 he hf
    rw [hfl, hz, hw]
    constructor
    · show (0 : Rat) - 0 * f32ClassValue p.2 ≤ 0
      rw [Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
      exact Rat.le_refl
    · show (0 : Rat) * f32ClassValue p.2 - 0 ≤ 0
      rw [Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
      exact Rat.le_refl

/-- Termwise budgets for the whole PV list. -/
theorem fp32PV_termwise : ∀ (pairs : List (Word × Word)),
    (∀ p ∈ pairs, PVTermOk p) →
    RatTermwise (fp32PVSignal pairs) (fp32PVExact pairs) (fp32PVBudget pairs)
  | [], _ => trivial
  | p :: ps, h => by
    have hp : PVTermOk p := h p (by simp)
    have hrest : ∀ q ∈ ps, PVTermOk q := fun q hq => h q (by simp [hq])
    exact ⟨(fp32PV_term p hp).1, (fp32PV_term p hp).2, fp32PV_termwise ps hrest⟩

/-- The PV dot-product sum is within the summed budgets of the exact sum. -/
theorem fp32PV_sum_budget (pairs : List (Word × Word))
    (h : ∀ p ∈ pairs, PVTermOk p) :
    ratSum (fp32PVSignal pairs) - ratSum (fp32PVExact pairs) ≤
        ratSum (fp32PVBudget pairs) ∧
      ratSum (fp32PVExact pairs) - ratSum (fp32PVSignal pairs) ≤
        ratSum (fp32PVBudget pairs) :=
  ratSum_error _ _ _ (fp32PV_termwise pairs h)


end IntelGpu
