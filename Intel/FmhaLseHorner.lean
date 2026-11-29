-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseLogPoly

@[expose] public section

/-!
# The LSE log2 Horner chain

PCs 1962-1968 evaluate a Horner polynomial in `r2.2` with the coefficient
registers `r1.12`, `r1.13`, `r1.11`, `r1.10`, `r1.7`, `r1.6` and `r1.5`.
This module proves the fold: the running accumulator is the Horner value of
the coefficient list.
The Horner fold is the word-level algebraic model of the `:f` mads; FP32
rounding is not modeled here.
-/

namespace IntelGpu

/-- `mad r2.1 = r(c) * r2.2 + r2.1`. -/
def fmhaHornerStep (c : Nat) : TlaAlu :=
  ⟨.mad, ⟨1, 0, true⟩, .r ⟨2, 0, 1, 1, 1, 1⟩,
    .reg ⟨1, 0, c, 0, 1, 0⟩, .reg ⟨2, 0, 2, 0, 1, 0⟩,
    some (.reg ⟨2, 0, 1, 0, 1, 0⟩)⟩

/-- Run a list of Horner steps. -/
def runHornerSteps (st : TlaState) : List Nat → Option TlaState
  | [] => some st
  | c :: cs => (tlaAluStateStep? st (fmhaHornerStep c)).bind (runHornerSteps · cs)

/-- Horner evaluation of a coefficient list. -/
def hornerEval (coeffs : List Word) (x acc : Word) : Word :=
  coeffs.foldl (fun acc c => c * x + acc) acc

theorem fmhaHornerStep_value (st : TlaState) (c : Nat) :
    ∃ st', tlaAluStateStep? st (fmhaHornerStep c) = some st' ∧
      st'.regs 2 1 = st.regs 1 c * st.regs 2 2 + st.regs 2 1 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaHornerStep, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem fmhaHornerStep_frames (st st' : TlaState) (c d : Nat)
    (h : tlaAluStateStep? st (fmhaHornerStep c) = some st')
    (hd : d ≠ 2) :
    st'.regs d 0 = st.regs d 0 := by
  unfold tlaAluStateStep? at h
  simp [fmhaHornerStep, tlaAluFun, writeTlaMasked, Exec.laneActive] at h
  cases h
  simp [writeTlaMasked, Exec.laneActive, hd]

theorem fmhaHornerStep_frame1 (st st' : TlaState) (c d : Nat)
    (h : tlaAluStateStep? st (fmhaHornerStep c) = some st') :
    st'.regs 1 d = st.regs 1 d := by
  unfold tlaAluStateStep? at h
  simp [fmhaHornerStep, tlaAluFun, writeTlaMasked, Exec.laneActive] at h
  cases h
  simp [writeTlaMasked, Exec.laneActive]

theorem fmhaHornerStep_frame22 (st st' : TlaState) (c : Nat)
    (h : tlaAluStateStep? st (fmhaHornerStep c) = some st') :
    st'.regs 2 2 = st.regs 2 2 := by
  unfold tlaAluStateStep? at h
  simp [fmhaHornerStep, tlaAluFun, writeTlaMasked, Exec.laneActive] at h
  cases h
  simp [writeTlaMasked, Exec.laneActive]

/-- The Horner fold: after the coefficient steps the accumulator is the
Horner value of the initial coefficient registers. -/
theorem runHornerSteps_value (st st' : TlaState) (cs : List Nat)
    (hall : cs.all (fun c => c ≠ 2)) (h : runHornerSteps st cs = some st') :
    st'.regs 2 1 =
      hornerEval (cs.map (fun c => st.regs 1 c)) (st.regs 2 2) (st.regs 2 1) := by
  induction cs generalizing st with
  | nil =>
      simp [runHornerSteps] at h
      cases h
      simp [hornerEval]
  | cons c cs ih =>
      simp at hall
      obtain ⟨hc2, hcs⟩ := hall
      have hcsAll : (cs.all (fun c => decide (c ≠ 2))) = true :=
        List.all_eq_true.mpr (fun x hx => decide_eq_true (hcs x hx))
      unfold runHornerSteps at h
      cases hstep : tlaAluStateStep? st (fmhaHornerStep c) with
      | none => simp [hstep] at h
      | some st1 =>
          simp [hstep] at h
          have hv : st1.regs 2 1 = st.regs 1 c * st.regs 2 2 + st.regs 2 1 := by
            obtain ⟨s', hs', hv'⟩ := fmhaHornerStep_value st c
            rw [hstep] at hs'
            cases hs'
            exact hv'
          have hx : st1.regs 2 2 = st.regs 2 2 :=
            fmhaHornerStep_frame22 st st1 c hstep
          have hmap : cs.map (fun d => st1.regs 1 d) =
              cs.map (fun d => st.regs 1 d) := by
            apply List.map_congr_left
            intro d hd
            exact fmhaHornerStep_frame1 st st1 c d hstep
          have hih := ih st1 hcsAll h
          rw [hv, hx, hmap] at hih
          simpa [hornerEval, List.foldl] using hih

set_option maxRecDepth 1000000 in
theorem parseHorner1962 :
    (lseParsedAt 1962).bind parseTlaAluInstr = some (fmhaHornerStep 12) := by
  decide

set_option maxRecDepth 1000000 in
theorem parseHorner1963 :
    (lseParsedAt 1963).bind parseTlaAluInstr = some (fmhaHornerStep 13) := by
  decide

set_option maxRecDepth 1000000 in
theorem parseHorner1964 :
    (lseParsedAt 1964).bind parseTlaAluInstr = some (fmhaHornerStep 11) := by
  decide

set_option maxRecDepth 1000000 in
theorem parseHorner1965 :
    (lseParsedAt 1965).bind parseTlaAluInstr = some (fmhaHornerStep 10) := by
  decide

set_option maxRecDepth 1000000 in
theorem parseHorner1966 :
    (lseParsedAt 1966).bind parseTlaAluInstr = some (fmhaHornerStep 7) := by
  decide

set_option maxRecDepth 1000000 in
theorem parseHorner1967 :
    (lseParsedAt 1967).bind parseTlaAluInstr = some (fmhaHornerStep 6) := by
  decide

set_option maxRecDepth 1000000 in
theorem parseHorner1968 :
    (lseParsedAt 1968).bind parseTlaAluInstr = some (fmhaHornerStep 5) := by
  decide

/-- The seven coefficient steps (PCs 1962-1968) evaluate the Horner
polynomial in `r2.2`. -/
theorem lseHornerChain_value (st st' : TlaState)
    (h : runHornerSteps st [12, 13, 11, 10, 7, 6, 5] = some st') :
    st'.regs 2 1 =
      hornerEval [st.regs 1 12, st.regs 1 13, st.regs 1 11, st.regs 1 10,
        st.regs 1 7, st.regs 1 6, st.regs 1 5] (st.regs 2 2) (st.regs 2 1) := by
  have hval := runHornerSteps_value st st' [12, 13, 11, 10, 7, 6, 5]
    (by decide) h
  simpa using hval

end IntelGpu

