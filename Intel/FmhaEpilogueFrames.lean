-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueCensus
public import Intel.FmhaEpilogueFullRun
public import Intel.TlaFmhaDispatch

@[expose] public section

/-!
# Frames for the epilogue housekeeping instructions

The epilogue range mixes normalization muls and O-stores with housekeeping
instructions. These frame lemmas say what the housekeeping can change: an
integer or float ALU write touches only its destination register, `send`
changes only the machine log, and labels and syncs change nothing. The
concrete EOT send at PC 1959 and the two labels are classified here.
-/

namespace IntelGpu

theorem tlaAluStateStep?_frame (st st' : TlaState) (a : TlaAlu) (d : Grf)
    (hd : a.dst = .r d) (h : tlaAluStateStep? st a = some st') {r : Nat}
    (hr : r ≠ d.num) : st'.regs r = st.regs r := by
  have h' := h
  unfold tlaAluStateStep? at h'
  simp only [hd] at h'
  split at h'
  · cases h'
  · cases h'
    exact writeTlaMasked_neq _ _ _ _ hr

theorem tlaAluFloatStateStep?_frame (M : Fp32AluModel) (st st' : TlaState) (a : TlaAlu)
    (d : Grf) (hd : a.dst = .r d) (h : tlaAluFloatStateStep? M st a = some st')
    {r : Nat} (hr : r ≠ d.num) : st'.regs r = st.regs r := by
  have h' := h
  unfold tlaAluFloatStateStep? at h'
  simp only [hd] at h'
  split at h'
  · cases h'
  · cases h'
    exact writeTlaMasked_neq _ _ _ _ hr

theorem tlaStepWith_send_state (C : TlaInstr → TlaOp) (m m' : TlaFullMachine)
    (i : TlaInstr) (s : TlaSend) (ctl : TlaCtl) (hc : C i = .send s)
    (h : tlaStepWith C m i = some (m', ctl)) : m'.state = m.state := by
  simp [tlaStepWith, hc] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem tlaStepWith_label (C : TlaInstr → TlaOp) (m m' : TlaFullMachine)
    (i : TlaInstr) (ctl : TlaCtl) (hc : C i = .label)
    (h : tlaStepWith C m i = some (m', ctl)) : m' = m := by
  simp [tlaStepWith, hc] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem tlaStepWith_sync (C : TlaInstr → TlaOp) (m m' : TlaFullMachine)
    (i : TlaInstr) (ctl : TlaCtl) (hc : C i = .sync)
    (h : tlaStepWith C m i = some (m', ctl)) : m' = m := by
  simp [tlaStepWith, hc] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The parsed FMHA instruction at a PC (a label if the PC is absent). -/
def fmhaInstrAt (n : Nat) : TlaInstr := (fmhaParsedAt n).getD (.label "")

/-- The EOT send of PC 1959: `send.gtwy ... r240 ... {EOT,...}`. -/
def send1959 : TlaSend := ⟨⟨1, 0, true⟩, "null", "r240", "0x0", true⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaDpas_send1959 : parseFmhaDpas (fmhaInstrAt 1959) = none := by
  decide

set_option maxRecDepth 1000000 in
theorem parseTlaSend_send1959 : parseTlaSend (fmhaInstrAt 1959) = some send1959 := by
  decide

set_option maxRecDepth 1000000 in
theorem classifyFmha_send1959 : classifyFmha (fmhaInstrAt 1959) = .send send1959 := by
  decide

theorem tlaStepFmha?_send1959 (m m' : TlaFullMachine) (ctl : TlaCtl)
    (h : tlaStepFmha? m (fmhaInstrAt 1959) = some (m', ctl)) :
    m'.state = m.state :=
  tlaStepWith_send_state classifyFmha m m' _ send1959 ctl classifyFmha_send1959 h

set_option maxRecDepth 1000000 in
theorem classifyFmha_label1957 : classifyFmha (fmhaInstrAt 1957) = .label := by
  decide

set_option maxRecDepth 1000000 in
theorem classifyFmha_label1960 : classifyFmha (fmhaInstrAt 1960) = .label := by
  decide

theorem tlaStepFmha?_label1957 (m m' : TlaFullMachine) (ctl : TlaCtl)
    (h : tlaStepFmha? m (fmhaInstrAt 1957) = some (m', ctl)) : m' = m :=
  tlaStepWith_label classifyFmha m m' _ ctl classifyFmha_label1957 h

theorem tlaStepFmha?_label1960 (m m' : TlaFullMachine) (ctl : TlaCtl)
    (h : tlaStepFmha? m (fmhaInstrAt 1960) = some (m', ctl)) : m' = m :=
  tlaStepWith_label classifyFmha m m' _ ctl classifyFmha_label1960 h

end IntelGpu
