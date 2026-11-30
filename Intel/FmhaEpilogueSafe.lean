-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueStep
public import Intel.FmhaEpilogueCensus

@[expose] public section

/-!
# Housekeeping preserves the data registers

The epilogue's data registers are `r7..r110` and `r202..r225`. Every
housekeeping instruction of the range either writes a register outside
those windows (`r1`, `r240`) or writes `null`, so running it leaves the
data registers untouched. `fmhaEpilogueStep_safe` is the per-instruction
frame, `fmhaEpilogueOther_safe` is the decide-checked census over the 44
housekeeping PCs, and `fmhaEpilogueStep_otherPc_safe` packages them.
-/

namespace IntelGpu

def fmhaDataReg (r : Nat) : Bool :=
  decide (7 ≤ r ∧ r ≤ 110 ∨ 202 ≤ r ∧ r ≤ 225)

def fmhaDataFree (r : Nat) : Bool :=
  decide (r < 7 ∨ (110 < r ∧ r < 202) ∨ 225 < r)

theorem fmhaDataReg_ne_free {r g : Nat} (hr : fmhaDataReg r = true)
    (hg : fmhaDataFree g = true) : r ≠ g := by
  simp [fmhaDataReg, fmhaDataFree] at hr hg
  omega

def fmhaOtherSafe (i : TlaInstr) : Bool :=
  (parseTlaAluPlain i).isNone && (parseTlaBlock2dPlainStore i).isNone &&
    (match classifyFmha i with
     | .mov mv =>
         match mv.dst with
         | .reg g => fmhaDataFree g.num
         | .null => true
     | .alu a =>
         match a.dst with
         | .r d => fmhaDataFree d.num
         | _ => false
     | .send _ => true
     | .label => true
     | .sync => true
     | _ => false)

theorem tlaStepFmha?_label (m m' : TlaFullMachine) (i : TlaInstr) (ctl : TlaCtl)
    (hc : classifyFmha i = .label) (h : tlaStepFmha? m i = some (m', ctl)) : m' = m :=
  tlaStepWith_label classifyFmha m m' i ctl hc h

theorem tlaStepFmha?_sync (m m' : TlaFullMachine) (i : TlaInstr) (ctl : TlaCtl)
    (hc : classifyFmha i = .sync) (h : tlaStepFmha? m i = some (m', ctl)) : m' = m :=
  tlaStepWith_sync classifyFmha m m' i ctl hc h



theorem tlaStepFmha?_mov (m : TlaFullMachine) (i : TlaInstr) (mv : TlaMov)
    (h : classifyFmha i = .mov mv) :
    tlaStepFmha? m i =
      some ({ m with state := { m.state with regs := tlaMovStep m.state.regs mv } }, .next) := by
  simp [tlaStepFmha?, tlaStepWith, h]

theorem tlaStepFmha?_alu (m : TlaFullMachine) (i : TlaInstr) (a : TlaAlu)
    (h : classifyFmha i = .alu a) :
    tlaStepFmha? m i =
      (tlaAluStateStep? m.state a).map (fun st => ({ m with state := st }, .next)) := by
  simp [tlaStepFmha?, tlaStepWith, h]

theorem fmhaEpilogueStep_safe (m m' : TlaFullMachine) (i : TlaInstr) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m i = some (m', ctl)) (hs : fmhaOtherSafe i = true)
    {r : Nat} (hr : fmhaDataReg r = true) : m'.state.regs r = m.state.regs r := by
  obtain ⟨h12, hclass⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨ha, hstore⟩ := Bool.and_eq_true_iff.mp h12
  have ha' : parseTlaAluPlain i = none := Option.isNone_iff_eq_none.mp ha
  have hstore' : parseTlaBlock2dPlainStore i = none := Option.isNone_iff_eq_none.mp hstore
  rw [fmhaEpilogueStep_other m i ha' hstore'] at h
  cases hc : classifyFmha i with
  | mov mv =>
      simp only [hc] at hclass
      rw [tlaStepFmha?_mov m i mv hc] at h
      cases hds : mv.dst with
      | null =>
          cases h
          simp [tlaMovStep, hds]
      | reg g =>
          cases h
          have hg : fmhaDataFree g.num = true := by simpa [hds] using hclass
          simp only [tlaMovStep, hds]
          funext j
          exact tlaMovStep_frame m.state.regs mv.exec g mv.src r j
            (fmhaDataReg_ne_free hr hg)
  | alu a =>
      simp only [hc] at hclass
      rw [tlaStepFmha?_alu m i a hc] at h
      cases hds : a.dst with
      | r d =>
          cases hstep : tlaAluStateStep? m.state a with
          | none => simp [hstep] at h
          | some st =>
              simp [hstep] at h
              obtain ⟨rfl, rfl⟩ := h
              have hg : fmhaDataFree d.num = true := by simpa [hds] using hclass
              exact tlaAluStateStep?_frame m.state st a d hds hstep
                (fmhaDataReg_ne_free hr hg)
      | acc n sub => simp [hds] at hclass
      | addr n sub => simp [hds] at hclass
      | cr n sub => simp [hds] at hclass
      | flag n sub => simp [hds] at hclass
  | send s =>
      simp only [hc] at hclass
      rw [tlaStepWith_send_state classifyFmha m m' i s ctl hc h]
  | label =>
      simp only [hc] at hclass
      obtain rfl := tlaStepFmha?_label m m' i ctl hc h
      rfl
  | sync =>
      simp only [hc] at hclass
      obtain rfl := tlaStepFmha?_sync m m' i ctl hc h
      rfl
  | wordMov wm => simp [hc] at hclass
  | dpas d => simp [hc] at hclass
  | b2d b => simp [hc] at hclass
  | cmp c => simp [hc] at hclass
  | sel s => simp [hc] at hclass
  | bfn b => simp [hc] at hclass
  | jmp j => simp [hc] at hclass
  | syncAllwr s => simp [hc] at hclass
  | math mt => simp [hc] at hclass
  | fmhaDpas d => simp [hc] at hclass
  | other => simp [hc] at hclass



set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOther_safe :
    fmhaEpilogueOtherPcs.all (fun pc => fmhaOtherSafe (fmhaInstrAt pc)) = true := by
  decide

theorem fmhaEpilogueStep_otherPc_safe (m m' : TlaFullMachine) {pc : Nat}
    (hpc : pc ∈ fmhaEpilogueOtherPcs) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl))
    {r : Nat} (hr : fmhaDataReg r = true) : m'.state.regs r = m.state.regs r :=
  fmhaEpilogueStep_safe m m' _ ctl h
    ((List.all_eq_true.mp fmhaEpilogueOther_safe) pc hpc) hr


end IntelGpu
