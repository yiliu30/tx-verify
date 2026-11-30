-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueStep
public import Intel.FmhaEpilogueCensus

@[expose] public section

/-!
# Housekeeping preserves the protected registers

The epilogue's protected registers are `r4` and `r7..r225`: the
normalization destinations, the sources and the reciprocal register. Every
housekeeping instruction writes `r1`, `r240` or `null`, all outside that
set, so running it leaves the protected registers untouched.
`fmhaEpilogueStep_safe_prot_prot` is the per-instruction frame,
`fmhaEpilogueOther_safe_prot_prot` the decide-checked census over the 44
housekeeping PCs, and `fmhaEpilogueStep_otherPc_safe_prot_prot` packages them.
-/

namespace IntelGpu

def fmhaProtected (r : Nat) : Bool :=
  decide (r = 4 ∨ (7 ≤ r ∧ r ≤ 225))

def fmhaOutside (r : Nat) : Bool :=
  decide (r < 4 ∨ (4 < r ∧ r < 7) ∨ 225 < r)

theorem fmhaProtected_ne_outside {r g : Nat} (hr : fmhaProtected r = true)
    (hg : fmhaOutside g = true) : r ≠ g := by
  simp [fmhaProtected, fmhaOutside] at hr hg
  omega

def fmhaOtherSafeProt (i : TlaInstr) : Bool :=
  (parseTlaAluPlain i).isNone && (parseTlaBlock2dPlainStore i).isNone &&
    (match classifyFmha i with
     | .mov mv =>
         match mv.dst with
         | .reg g => fmhaOutside g.num
         | .null => true
     | .alu a =>
         match a.dst with
         | .r d => fmhaOutside d.num
         | _ => false
     | .send _ => true
     | .label => true
     | .sync => true
     | _ => false)

theorem tlaStepFmha?_label_prot (m m' : TlaFullMachine) (i : TlaInstr) (ctl : TlaCtl)
    (hc : classifyFmha i = .label) (h : tlaStepFmha? m i = some (m', ctl)) : m' = m :=
  tlaStepWith_label classifyFmha m m' i ctl hc h

theorem tlaStepFmha?_sync_prot (m m' : TlaFullMachine) (i : TlaInstr) (ctl : TlaCtl)
    (hc : classifyFmha i = .sync) (h : tlaStepFmha? m i = some (m', ctl)) : m' = m :=
  tlaStepWith_sync classifyFmha m m' i ctl hc h



theorem tlaStepFmha?_mov_prot (m : TlaFullMachine) (i : TlaInstr) (mv : TlaMov)
    (h : classifyFmha i = .mov mv) :
    tlaStepFmha? m i =
      some ({ m with state := { m.state with regs := tlaMovStep m.state.regs mv } }, .next) := by
  simp [tlaStepFmha?, tlaStepWith, h]

theorem tlaStepFmha?_alu_prot (m : TlaFullMachine) (i : TlaInstr) (a : TlaAlu)
    (h : classifyFmha i = .alu a) :
    tlaStepFmha? m i =
      (tlaAluStateStep? m.state a).map (fun st => ({ m with state := st }, .next)) := by
  simp [tlaStepFmha?, tlaStepWith, h]

theorem fmhaEpilogueStep_safe_prot (m m' : TlaFullMachine) (i : TlaInstr) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m i = some (m', ctl)) (hs : fmhaOtherSafeProt i = true)
    {r : Nat} (hr : fmhaProtected r = true) : m'.state.regs r = m.state.regs r := by
  obtain ⟨h12, hclass⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨ha, hstore⟩ := Bool.and_eq_true_iff.mp h12
  have ha' : parseTlaAluPlain i = none := Option.isNone_iff_eq_none.mp ha
  have hstore' : parseTlaBlock2dPlainStore i = none := Option.isNone_iff_eq_none.mp hstore
  rw [fmhaEpilogueStep_other m i ha' hstore'] at h
  cases hc : classifyFmha i with
  | mov mv =>
      simp only [hc] at hclass
      rw [tlaStepFmha?_mov_prot m i mv hc] at h
      cases hds : mv.dst with
      | null =>
          cases h
          simp [tlaMovStep, hds]
      | reg g =>
          cases h
          have hg : fmhaOutside g.num = true := by simpa [hds] using hclass
          simp only [tlaMovStep, hds]
          funext j
          exact tlaMovStep_frame m.state.regs mv.exec g mv.src r j
            (fmhaProtected_ne_outside hr hg)
  | alu a =>
      simp only [hc] at hclass
      rw [tlaStepFmha?_alu_prot m i a hc] at h
      cases hds : a.dst with
      | r d =>
          cases hstep : tlaAluStateStep? m.state a with
          | none => simp [hstep] at h
          | some st =>
              simp [hstep] at h
              obtain ⟨rfl, rfl⟩ := h
              have hg : fmhaOutside d.num = true := by simpa [hds] using hclass
              exact tlaAluStateStep?_frame m.state st a d hds hstep
                (fmhaProtected_ne_outside hr hg)
      | acc n sub => simp [hds] at hclass
      | addr n sub => simp [hds] at hclass
      | cr n sub => simp [hds] at hclass
      | flag n sub => simp [hds] at hclass
  | send s =>
      simp only [hc] at hclass
      rw [tlaStepWith_send_state classifyFmha m m' i s ctl hc h]
  | label =>
      simp only [hc] at hclass
      obtain rfl := tlaStepFmha?_label_prot m m' i ctl hc h
      rfl
  | sync =>
      simp only [hc] at hclass
      obtain rfl := tlaStepFmha?_sync_prot m m' i ctl hc h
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
theorem fmhaEpilogueOther_safe_prot :
    fmhaEpilogueOtherPcs.all (fun pc => fmhaOtherSafeProt (fmhaInstrAt pc)) = true := by
  decide

theorem fmhaEpilogueStep_otherPc_safe_prot (m m' : TlaFullMachine) {pc : Nat}
    (hpc : pc ∈ fmhaEpilogueOtherPcs) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl))
    {r : Nat} (hr : fmhaProtected r = true) : m'.state.regs r = m.state.regs r :=
  fmhaEpilogueStep_safe_prot m m' _ ctl h
    ((List.all_eq_true.mp fmhaEpilogueOther_safe_prot) pc hpc) hr


end IntelGpu

namespace IntelGpu

set_option maxRecDepth 1000000 in
theorem fmhaNorm_dst_ne_four :
    fmhaNormMulEntriesAll.all (fun e => decide (e.dstReg ≠ 4)) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaNorm_dst_unique_bool :
    fmhaNormMulEntriesAll.all (fun e => fmhaNormMulEntriesAll.all (fun x =>
      if x.dstReg = e.dstReg then decide (x = e) else true)) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaNorm_src_protected :
    fmhaNormMulEntriesAll.all (fun e => fmhaProtected e.src1Reg) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaNorm_dst_protected :
    fmhaNormMulEntriesAll.all (fun e => fmhaProtected e.dstReg) = true := by
  decide

theorem fmhaNorm_earlier_dst_ne_src {e x : FmhaNormMulEntry}
    (he : e ∈ fmhaNormMulEntriesAll) (hx : x ∈ fmhaNormMulEntriesAll)
    (hpc : x.pc < e.pc) : x.dstReg ≠ e.src1Reg := by
  intro h
  have hinner := (List.all_eq_true.mp fmhaNorm_read_before_write) e he
  have h2 := (List.all_eq_true.mp hinner) x hx
  simp [h] at h2
  omega

theorem fmhaNorm_dst_unique {e x : FmhaNormMulEntry}
    (he : e ∈ fmhaNormMulEntriesAll) (hx : x ∈ fmhaNormMulEntriesAll)
    (h : x.dstReg = e.dstReg) : x = e := by
  have hinner := (List.all_eq_true.mp fmhaNorm_dst_unique_bool) e he
  have h2 := (List.all_eq_true.mp hinner) x hx
  by_cases hd : x.dstReg = e.dstReg
  · simpa [hd] using h2
  · exact absurd h hd

end IntelGpu
