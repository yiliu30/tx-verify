-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluConcreteBase
public import Intel.FmhaLseHorner

@[expose] public section

/-!
# The LSE Horner chain under the concrete FP32 model

PCs 1962-1968 are seven `mad r2.1 = r(c) * r2.2 + r2.1` steps. This module
runs them through `tlaAluFloatStateStep? fp32AluModel`:

* `fmhaHornerStep_float_value` gives the concrete `fmaResultWord` and its
  half-ulp bound for one step;
* `runHornerStepsFloat_value` folds the coefficient list into
  `hornerEvalConcrete`;
* `lseHornerChain_float_value` instantiates the seven coefficients.

The per-step error budget is exposed; the accumulated chain-error bound is a
separate stage.
-/

namespace IntelGpu

/-- Run Horner coefficient steps through the concrete FP32 model. -/
def runHornerStepsFloat (st : TlaState) : List Nat → Option TlaState
  | [] => some st
  | c :: cs =>
      (tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c)).bind
        (runHornerStepsFloat · cs)

/-- Concrete Horner evaluation with `fmaResultWord` at each step. -/
def hornerEvalConcrete (coeffs : List Word) (x acc : Word) : Word :=
  coeffs.foldl (fun acc c => fmaResultWord c x acc) acc

/-- One concrete FP32 Horner step: the fused word and its half-ulp budget. -/
theorem fmhaHornerStep_float_value (st : TlaState) (c : Nat)
    (hok : f32FmaOk (st.regs 1 c) (st.regs 2 2) (st.regs 2 1)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 1 c) (st.regs 2 2) (st.regs 2 1) ∧
      (f32SignedValue (st'.regs 2 1) -
        (f32SignedValue (st.regs 1 c) * f32SignedValue (st.regs 2 2) +
          f32SignedValue (st.regs 2 1))).abs ≤
        f32HalfUlp (fmaResultWord (st.regs 1 c) (st.regs 2 2) (st.regs 2 1)) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [fmhaHornerStep, fp32AluModel, readTlaSrcState, srcIndex,
      writeTlaMasked, Exec.laneActive]
  · simpa [fmhaHornerStep, fp32AluModel, readTlaSrcState, srcIndex,
      writeTlaMasked, Exec.laneActive] using fp32Fma_value _ _ _ hok

/-- One concrete FP32 Horner step writes the fused word (no budget). -/
theorem fmhaHornerStep_float_word (st : TlaState) (c : Nat) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) = some st' ∧
      st'.regs 2 1 =
        fmaResultWord (st.regs 1 c) (st.regs 2 2) (st.regs 2 1) := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaHornerStep, fp32AluModel, readTlaSrcState, srcIndex,
    writeTlaMasked, Exec.laneActive]

/-- A Horner step leaves the coefficient registers unchanged. -/
theorem fmhaHornerStep_float_frame1 (st st' : TlaState) (c d : Nat)
    (h : tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) = some st') :
    st'.regs 1 d = st.regs 1 d := by
  unfold tlaAluFloatStateStep? at h
  simp [fmhaHornerStep, tlaAluFloatFun, writeTlaMasked] at h
  cases h
  simp [writeTlaMasked, Exec.laneActive]

/-- A Horner step leaves `r2.2` unchanged. -/
theorem fmhaHornerStep_float_frame22 (st st' : TlaState) (c : Nat)
    (h : tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) = some st') :
    st'.regs 2 2 = st.regs 2 2 := by
  unfold tlaAluFloatStateStep? at h
  simp [fmhaHornerStep, tlaAluFloatFun, writeTlaMasked, Exec.laneActive] at h
  cases h
  simp [writeTlaMasked, Exec.laneActive]

/-- The float Horner fold: after the coefficient steps the accumulator is
`hornerEvalConcrete` of the initial coefficient registers. -/
theorem runHornerStepsFloat_value (st st' : TlaState) (cs : List Nat)
    (hall : cs.all (fun c => c ≠ 2)) (h : runHornerStepsFloat st cs = some st') :
    st'.regs 2 1 =
      hornerEvalConcrete (cs.map (fun c => st.regs 1 c)) (st.regs 2 2)
        (st.regs 2 1) := by
  induction cs generalizing st with
  | nil =>
      simp [runHornerStepsFloat] at h
      cases h
      simp [hornerEvalConcrete]
  | cons c cs ih =>
      simp at hall
      obtain ⟨hc2, hcs⟩ := hall
      have hcsAll : (cs.all (fun c => decide (c ≠ 2))) = true :=
        List.all_eq_true.mpr (fun x hx => decide_eq_true (hcs x hx))
      unfold runHornerStepsFloat at h
      cases hstep : tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) with
      | none => simp [hstep] at h
      | some st1 =>
          simp [hstep] at h
          have hv : st1.regs 2 1 =
              fmaResultWord (st.regs 1 c) (st.regs 2 2) (st.regs 2 1) := by
            obtain ⟨s', hs', hv'⟩ := fmhaHornerStep_float_word st c
            rw [hstep] at hs'
            cases hs'
            exact hv'
          have hx : st1.regs 2 2 = st.regs 2 2 :=
            fmhaHornerStep_float_frame22 st st1 c hstep
          have hmap : cs.map (fun d => st1.regs 1 d) =
              cs.map (fun d => st.regs 1 d) := by
            apply List.map_congr_left
            intro d hd
            exact fmhaHornerStep_float_frame1 st st1 c d hstep
          have hih := ih st1 hcsAll h
          rw [hv, hx, hmap] at hih
          simpa [hornerEvalConcrete, List.foldl] using hih

/-- PCs 1962-1968 under the concrete FP32 model. -/
theorem lseHornerChain_float_value (st st' : TlaState)
    (h : runHornerStepsFloat st [12, 13, 11, 10, 7, 6, 5] = some st') :
    st'.regs 2 1 =
      hornerEvalConcrete [st.regs 1 12, st.regs 1 13, st.regs 1 11,
        st.regs 1 10, st.regs 1 7, st.regs 1 6, st.regs 1 5]
        (st.regs 2 2) (st.regs 2 1) := by
  have hval := runHornerStepsFloat_value st st' [12, 13, 11, 10, 7, 6, 5]
    (by decide) h
  simpa using hval

end IntelGpu
