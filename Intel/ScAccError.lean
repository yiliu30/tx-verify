-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.ScAcc
public import Intel.Fp32Add

@[expose] public section

/-!
# The error-bounded rolling accumulator

The PV accumulator runs `acc := add (mul acc s) d` per step. This module
proves the per-step error law and the unrolled budget: the final error
against the exact rolling value is bounded by the `stepBudget`-weighted
products of the scales, i.e. the closed form of stage 536 applied to the
absolute scales.

The bit-level multiply and add are kept behind the irreducible wrappers
`scMul`/`scAdd` so that the run's equations stay cheap to elaborate;
`scMul_eq`/`scAdd_eq` bridge them to `fp32Mul`/`f32AddNormal`.
-/

namespace IntelGpu

/-- The multiply of a rolling step, kept irreducible for cheap equations. -/
@[irreducible] def scMul (x s : Word) : Word := fp32Mul x s

/-- The add of a rolling step, kept irreducible for cheap equations. -/
@[irreducible] def scAdd (x d : Word) : Word := f32AddNormal x d

theorem scMul_eq (x s : Word) : scMul x s = fp32Mul x s := by
  unfold scMul
  rfl

theorem scAdd_eq (x d : Word) : scAdd x d = f32AddNormal x d := by
  unfold scAdd
  rfl

/-- One step's exact scale and slab, plus the mul/add rounding budgets. -/
structure ScStep where
  sr : Rat
  dr : Rat
  um : Rat
  ua : Rat

/-- The per-step error budget. -/
def stepBudget (st : ScStep) : Rat := st.um + st.ua

/-- A word-level step: scale word, slab word, and the Rat specification. -/
structure WStep where
  s : Word
  d : Word
  st : ScStep

/-- The word-level rolling run. -/
def runSteps (x0 : Word) : List WStep → Word
  | [] => x0
  | w :: rest => runSteps (scAdd (scMul x0 w.s) w.d) rest

/-- The exact Rat steps of a word-level list. -/
def specSteps (l : List WStep) : List (Rat × Rat) :=
  l.map fun w => (w.st.sr, w.st.dr)

/-- The error-budget steps of a word-level list. -/
def errSteps (l : List WStep) : List (Rat × Rat) :=
  l.map fun w => (w.st.sr.abs, stepBudget w.st)

theorem rat_sub_add_cancel_diff (p dd a : Rat) :
    (p + dd) - (a + dd) = p - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
  calc
    (p + dd) + (-(a) + -dd) = ((p + dd) + -(a)) + -dd :=
      (Rat.add_assoc (p + dd) (-(a)) (-dd)).symm
    _ = (p + (dd + -(a))) + -dd := by rw [Rat.add_assoc (p) (dd) (-(a))]
    _ = p + ((dd + -(a)) + -dd) := Rat.add_assoc p (dd + -(a)) (-dd)
    _ = p + ((-dd) + (dd + -(a))) := by
      rw [Rat.add_comm (dd + -(a)) (-dd)]
    _ = p + (((-dd) + dd) + -(a)) := by
      rw [← Rat.add_assoc (-dd) dd (-(a))]
    _ = p + ((0 : Rat) + -(a)) := by rw [Rat.neg_add_cancel]
    _ = p + -(a) := by rw [Rat.zero_add]

theorem rat_sub_sub_cancel (y A C : Rat) :
    y - C = (y - A) + (A - C) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  calc
    y + -C = y + (-A + (A + -C)) := by
      rw [← Rat.add_assoc (-A) A (-C), Rat.neg_add_cancel, Rat.zero_add]
    _ = (y + -A) + (A + -C) := by rw [Rat.add_assoc]

/-- One rolling step's error: the scaled previous error plus the budget. -/
theorem step_error (val : Word → Rat) (x s d : Word) (st : ScStep) (a e : Rat)
    (hx : (val x - a).abs ≤ e)
    (hm : (val (scMul x s) - val x * st.sr).abs ≤ st.um)
    (ha : (val (scAdd (scMul x s) d) -
      (val (scMul x s) + st.dr)).abs ≤ st.ua) :
    (val (scAdd (scMul x s) d) - (a * st.sr + st.dr)).abs ≤
      e * st.sr.abs + stepBudget st := by
  have h1 : (val (scAdd (scMul x s) d) -
      (val (scMul x s) + st.dr)).abs ≤ st.ua := ha
  have hmul : (val (scMul x s) - a * st.sr).abs ≤
      st.um + e * st.sr.abs := by
    have hsplit : val (scMul x s) - a * st.sr =
        (val (scMul x s) - val x * st.sr) +
          (val x * st.sr - a * st.sr) :=
      rat_sub_sub_cancel (val (scMul x s)) (val x * st.sr) (a * st.sr)
    have hprod : val x * st.sr - a * st.sr = (val x - a) * st.sr := by
      have h := rat_mul_sub_mul (val x) a st.sr st.sr
      rw [Rat.sub_self, Rat.mul_zero, Rat.add_zero] at h
      exact h
    have hscale : ((val x - a) * st.sr).abs ≤ e * st.sr.abs := by
      rw [rat_abs_mul]
      exact Rat.mul_le_mul_of_nonneg_right hx (rat_abs_nonneg st.sr)
    rw [hsplit, hprod]
    exact Rat.le_trans (rat_abs_add_le _ _) (rat_add_le_add hm hscale)
  have hfin : val (scAdd (scMul x s) d) - (a * st.sr + st.dr) =
      (val (scAdd (scMul x s) d) - (val (scMul x s) + st.dr)) +
        (val (scMul x s) - a * st.sr) := by
    rw [rat_sub_sub_cancel (val (scAdd (scMul x s) d))
      (val (scMul x s) + st.dr) (a * st.sr + st.dr)]
    rw [rat_sub_add_cancel_diff (val (scMul x s)) st.dr (a * st.sr)]
  rw [hfin]
  have hthis := rat_abs_add_le
    (val (scAdd (scMul x s) d) - (val (scMul x s) + st.dr))
    (val (scMul x s) - a * st.sr)
  have hb := rat_add_le_add h1 hmul
  have hcomb : st.ua + (st.um + e * st.sr.abs) =
      e * st.sr.abs + stepBudget st := by
    rw [stepBudget, ← Rat.add_assoc, Rat.add_comm st.ua st.um,
      Rat.add_comm (st.um + st.ua) (e * st.sr.abs)]
  rw [← hcomb]
  exact Rat.le_trans hthis hb

theorem runSteps_cons (x0 : Word) (w : WStep) (rest : List WStep) :
    runSteps x0 (w :: rest) = runSteps (scAdd (scMul x0 w.s) w.d) rest := by
  rw [runSteps]

theorem specSteps_cons (w : WStep) (rest : List WStep) :
    specSteps (w :: rest) = (w.st.sr, w.st.dr) :: specSteps rest := rfl

theorem errSteps_cons (w : WStep) (rest : List WStep) :
    errSteps (w :: rest) = (w.st.sr.abs, stepBudget w.st) :: errSteps rest := rfl

theorem scaledAcc_cons (init s d : Rat) (rest : List (Rat × Rat)) :
    scaledAcc init ((s, d) :: rest) = scaledAcc (init * s + d) rest := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The error of the whole run against the exact rolling value is bounded
by the running error budget. -/
theorem runSteps_error (val : Word → Rat) (steps : List WStep)
    (hstep : ∀ w ∈ steps, ∀ x : Word,
      (val (scMul x w.s) - val x * w.st.sr).abs ≤ w.st.um ∧
      (val (scAdd (scMul x w.s) w.d) -
        (val (scMul x w.s) + w.st.dr)).abs ≤ w.st.ua) :
    ∀ (x0 : Word) (init e0 : Rat),
      (val x0 - init).abs ≤ e0 → 0 ≤ e0 →
      (val (runSteps x0 steps) - scaledAcc init (specSteps steps)).abs ≤
        scaledAcc e0 (errSteps steps) := by
  induction steps with
  | nil =>
      intro x0 init e0 h0 _
      show (val x0 - init).abs ≤ e0
      exact h0
  | cons w rest ih =>
      intro x0 init e0 h0 he0
      have hw := hstep w (by simp) x0
      have hum : 0 ≤ w.st.um := Rat.le_trans (rat_abs_nonneg _) hw.1
      have hua : 0 ≤ w.st.ua := Rat.le_trans (rat_abs_nonneg _) hw.2
      have hb0 : 0 ≤ stepBudget w.st := Rat.add_nonneg hum hua
      have he1 : 0 ≤ e0 * w.st.sr.abs + stepBudget w.st :=
        Rat.add_nonneg (Rat.mul_nonneg he0 (rat_abs_nonneg _)) hb0
      have hstep1 := step_error val x0 w.s w.d w.st init e0 h0 hw.1 hw.2
      have hrest : ∀ u ∈ rest, ∀ x : Word,
          (val (scMul x u.s) - val x * u.st.sr).abs ≤ u.st.um ∧
          (val (scAdd (scMul x u.s) u.d) -
            (val (scMul x u.s) + u.st.dr)).abs ≤ u.st.ua :=
        fun u hu => hstep u (by simp [hu])
      have hih := ih hrest (scAdd (scMul x0 w.s) w.d)
        (init * w.st.sr + w.st.dr) (e0 * w.st.sr.abs + stepBudget w.st)
        hstep1 he1
      rw [runSteps_cons, specSteps_cons, errSteps_cons, scaledAcc_cons]
      exact hih

/-- The closed-form error budget of the rolling accumulator. -/
theorem runSteps_error_closed (val : Word → Rat) (x0 : Word) (init e0 : Rat)
    (h0 : (val x0 - init).abs ≤ e0) (he0 : 0 ≤ e0)
    (steps : List WStep)
    (hstep : ∀ w ∈ steps, ∀ x : Word,
      (val (scMul x w.s) - val x * w.st.sr).abs ≤ w.st.um ∧
      (val (scAdd (scMul x w.s) w.d) -
        (val (scMul x w.s) + w.st.dr)).abs ≤ w.st.ua) :
    (val (runSteps x0 steps) - scaledAcc init (specSteps steps)).abs ≤
      e0 * prodScales (errSteps steps) + scaledTerms (errSteps steps) := by
  refine Rat.le_trans (runSteps_error val steps hstep x0 init e0 h0 he0) ?_
  rw [scaledAcc_closed]
  exact Rat.le_refl

end IntelGpu
