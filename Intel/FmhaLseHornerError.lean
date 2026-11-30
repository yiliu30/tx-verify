-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseHornerFloat

@[expose] public section

/-!
# The accumulated LSE Horner error

Each Horner step is one rounded `mad`. The rational Horner fold is affine in
its initial accumulator, so the chain error is the sum of the per-step
half-ulps rather than a product-amplified recurrence.

* `hornerEvalRat` is the exact rational fold and `hornerConst` its constant
  part; `hornerEvalRat_eq_const_add` exposes the affine form.
* `hornerErrBound` sums `f32HalfUlp` along the concrete run.
* `HornerOK` carries the per-step `f32FmaOk` conditions.
* `runHornerStepsFloat_error` proves the accumulated bound;
  `lseHornerChain_error` instantiates PCs 1962-1968.

The normal-range hypotheses are inside `HornerOK`; discharging them from a
register invariant is a separate obligation.
-/

namespace IntelGpu

def hornerEvalRat (coeffs : List Rat) (x acc : Rat) : Rat :=
  coeffs.foldl (fun acc c => c * x + acc) acc

def hornerConst (cs : List Rat) (x : Rat) : Rat :=
  hornerEvalRat cs x 0

theorem hornerEvalRat_add (cs : List Rat) (x acc d : Rat) :
    hornerEvalRat cs x (acc + d) = hornerEvalRat cs x acc + d := by
  induction cs generalizing acc with
  | nil => simp [hornerEvalRat]
  | cons c cs ih =>
      simp only [hornerEvalRat, List.foldl]
      rw [← Rat.add_assoc]
      exact ih (c * x + acc)

theorem hornerEvalRat_eq_const_add (cs : List Rat) (x acc : Rat) :
    hornerEvalRat cs x acc = hornerConst cs x + acc := by
  unfold hornerConst
  have := hornerEvalRat_add cs x 0 acc
  simpa [Rat.zero_add] using this

theorem rat_le_of_abs_le {x B : Rat} (h : x.abs ≤ B) :
    x ≤ B ∧ -x ≤ B := by
  have hB : 0 ≤ B := Rat.le_trans Rat.abs_nonneg h
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx] at h
    constructor
    · exact h
    · have hnx : -x ≤ 0 := by
        simpa using Rat.neg_le_neg hx
      exact Rat.le_trans (Rat.le_trans hnx hx) h
  · have hx' : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    rw [Rat.abs_of_nonpos hx'] at h
    constructor
    · exact Rat.le_trans hx' hB
    · exact h

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := by
  exact Rat.le_trans (Rat.add_le_add_left.mpr h2) (Rat.add_le_add_right.mpr h1)

theorem rat_add_neg_add' (m P : Rat) : m + (-m + -P) = -P := by
  rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

def hornerStepUlp (st : TlaState) (c : Nat) : Rat :=
  f32HalfUlp (fmaResultWord (st.regs 1 c) (st.regs 2 2) (st.regs 2 1))

def hornerErrBound (st : TlaState) : List Nat → Rat
  | [] => 0
  | c :: cs =>
      match tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) with
      | some st1 => hornerErrBound st1 cs + hornerStepUlp st c
      | none => 0

def HornerOK (st : TlaState) : List Nat → Prop
  | [] => True
  | c :: cs =>
      f32FmaOk (st.regs 1 c) (st.regs 2 2) (st.regs 2 1) ∧
        ∀ st1, tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) = some st1 →
          HornerOK st1 cs

theorem runHornerStepsFloat_error (st st' : TlaState) (cs : List Nat)
    (hok : HornerOK st cs) (h : runHornerStepsFloat st cs = some st') :
    (f32SignedValue (st'.regs 2 1) -
      hornerEvalRat (cs.map (fun c => f32SignedValue (st.regs 1 c)))
        (f32SignedValue (st.regs 2 2)) (f32SignedValue (st.regs 2 1))).abs
      ≤ hornerErrBound st cs := by
  induction cs generalizing st with
  | nil =>
      simp [runHornerStepsFloat] at h
      subst h
      simp [hornerErrBound, hornerEvalRat, Rat.sub_self]
  | cons c cs ih =>
      simp only [HornerOK] at hok
      obtain ⟨hstep_ok, hok_tail⟩ := hok
      unfold runHornerStepsFloat at h
      cases hstep : tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) with
      | none => simp [hstep] at h
      | some st1 =>
          simp [hstep] at h
          obtain ⟨s1, hs1, _hword, hbound⟩ :=
            fmhaHornerStep_float_value st c hstep_ok
          rw [hstep] at hs1
          cases hs1
          have hIH := ih st1 (hok_tail st1 hstep) h
          have hmap : cs.map (fun d => f32SignedValue (st1.regs 1 d)) =
              cs.map (fun d => f32SignedValue (st.regs 1 d)) := by
            apply List.map_congr_left
            intro d hd
            rw [fmhaHornerStep_float_frame1 st st1 c d hstep]
          have hx : f32SignedValue (st1.regs 2 2) = f32SignedValue (st.regs 2 2) := by
            rw [fmhaHornerStep_float_frame22 st st1 c hstep]
          rw [hmap, hx] at hIH
          have herr : hornerErrBound st (c :: cs) =
              hornerErrBound st1 cs + hornerStepUlp st c := by
            simp [hornerErrBound, hstep]
          have hcons :
              hornerEvalRat ((c :: cs).map (fun d => f32SignedValue (st.regs 1 d)))
                  (f32SignedValue (st.regs 2 2)) (f32SignedValue (st.regs 2 1)) =
                hornerConst (cs.map (fun d => f32SignedValue (st.regs 1 d)))
                    (f32SignedValue (st.regs 2 2)) +
                  (f32SignedValue (st.regs 1 c) * f32SignedValue (st.regs 2 2) +
                    f32SignedValue (st.regs 2 1)) := by
            change hornerEvalRat (cs.map (fun d => f32SignedValue (st.regs 1 d)))
                (f32SignedValue (st.regs 2 2))
                (f32SignedValue (st.regs 1 c) * f32SignedValue (st.regs 2 2) +
                  f32SignedValue (st.regs 2 1)) = _
            exact hornerEvalRat_eq_const_add _ _ _
          have hm :
              hornerEvalRat (cs.map (fun d => f32SignedValue (st.regs 1 d)))
                  (f32SignedValue (st.regs 2 2))
                  (f32SignedValue (st1.regs 2 1)) =
                hornerConst (cs.map (fun d => f32SignedValue (st.regs 1 d)))
                    (f32SignedValue (st.regs 2 2)) +
                  f32SignedValue (st1.regs 2 1) :=
            hornerEvalRat_eq_const_add _ _ _
          have hdecomp :
              f32SignedValue (st'.regs 2 1) -
                hornerEvalRat ((c :: cs).map (fun d => f32SignedValue (st.regs 1 d)))
                  (f32SignedValue (st.regs 2 2)) (f32SignedValue (st.regs 2 1)) =
                (f32SignedValue (st'.regs 2 1) -
                  hornerEvalRat (cs.map (fun d => f32SignedValue (st.regs 1 d)))
                    (f32SignedValue (st.regs 2 2)) (f32SignedValue (st1.regs 2 1))) +
                  (f32SignedValue (st1.regs 2 1) -
                    (f32SignedValue (st.regs 1 c) * f32SignedValue (st.regs 2 2) +
                      f32SignedValue (st.regs 2 1))) := by
            rw [hcons, hm]
            simp [Rat.sub_eq_add_neg, Rat.neg_add, rat_add_neg_add',
              Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
          rw [hdecomp, herr]
          obtain ⟨hIH_le, hIH_neg⟩ := rat_le_of_abs_le hIH
          obtain ⟨hbound_le, hbound_neg⟩ := rat_le_of_abs_le hbound
          apply rat_abs_le_of_bounds
          · exact rat_add_le_add hIH_le hbound_le
          · rw [Rat.neg_add]
            exact rat_add_le_add hIH_neg hbound_neg

/-- PCs 1962-1968 with the accumulated per-step half-ulp budget. -/
theorem lseHornerChain_error (st st' : TlaState)
    (hok : HornerOK st [12, 13, 11, 10, 7, 6, 5])
    (h : runHornerStepsFloat st [12, 13, 11, 10, 7, 6, 5] = some st') :
    (f32SignedValue (st'.regs 2 1) -
      hornerEvalRat [f32SignedValue (st.regs 1 12), f32SignedValue (st.regs 1 13),
        f32SignedValue (st.regs 1 11), f32SignedValue (st.regs 1 10),
        f32SignedValue (st.regs 1 7), f32SignedValue (st.regs 1 6),
        f32SignedValue (st.regs 1 5)]
        (f32SignedValue (st.regs 2 2)) (f32SignedValue (st.regs 2 1))).abs
      ≤ hornerErrBound st [12, 13, 11, 10, 7, 6, 5] := by
  simpa using runHornerStepsFloat_error st st' [12, 13, 11, 10, 7, 6, 5] hok h

end IntelGpu
