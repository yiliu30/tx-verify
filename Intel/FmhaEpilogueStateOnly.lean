-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueStep
public import Intel.FmhaEpilogueFrames
public import Intel.FmhaEpilogueSafe

@[expose] public section

/-!
# State effects of the epilogue instruction classes

`fmhaStepStateOnly` flags the instruction classes whose state update depends
only on the incoming state (not the memory). The extraction lemmas state the
exact state effect for each class: the FP32 model step for table muls, the
integer ALU step for the `or`s, the move step, and identity for send, label
and sync. These are the ingredients of the store-erasure bridge.
-/

namespace IntelGpu

def fmhaStepStateOnly (pc : Nat) : Bool :=
  match parseTlaAluPlain (fmhaInstrAt pc) with
  | some _ => true
  | none =>
      match parseTlaBlock2dPlainStore (fmhaInstrAt pc) with
      | some b => !b.isLoadAny
      | none =>
          match classifyFmha (fmhaInstrAt pc) with
          | .mov _ => true
          | .alu _ => true
          | .send _ => true
          | .label => true
          | .sync => true
          | _ => false

theorem fmhaStep_alu_state (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat) (a : TlaAlu)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = some a)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl)) :
    ∃ st, tlaAluFloatStateStep? fp32AluModel m.state a = some st ∧
      m'.state = st ∧ ctl = .next := by
  rw [fmhaEpilogueStep_alu m _ a ha] at h
  cases hs : tlaAluFloatStateStep? fp32AluModel m.state a with
  | none => simp [hs] at h
  | some st =>
      simp [hs] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨st, rfl, rfl, rfl⟩

theorem fmhaStep_aluInt_state (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat) (a : TlaAlu)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .alu a)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl)) :
    ∃ st, tlaAluStateStep? m.state a = some st ∧ m'.state = st ∧ ctl = .next := by
  rw [fmhaEpilogueStep_other m _ ha hb, tlaStepFmha?_alu m _ a hc] at h
  cases hs : tlaAluStateStep? m.state a with
  | none => simp [hs] at h
  | some st =>
      simp [hs] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨st, rfl, rfl, rfl⟩

theorem fmhaStep_mov_state (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat) (mv : TlaMov)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .mov mv)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl)) :
    m'.state = { m.state with regs := tlaMovStep m.state.regs mv } ∧ ctl = .next := by
  rw [fmhaEpilogueStep_other m _ ha hb, tlaStepFmha?_mov m _ mv hc] at h
  simp at h
  exact ⟨(congrArg (fun q => q.state) h.1).symm, h.2.symm⟩

theorem fmhaStep_send_state (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat) (s : TlaSend)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .send s)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl)) :
    m'.state = m.state ∧ ctl = .next := by
  rw [fmhaEpilogueStep_other m _ ha hb] at h
  simp [tlaStepFmha?, tlaStepWith, hc] at h
  exact ⟨(congrArg (fun q => q.state) h.1).symm, h.2.symm⟩

theorem fmhaStep_label_state (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .label)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl)) :
    m'.state = m.state ∧ ctl = .next := by
  rw [fmhaEpilogueStep_other m _ ha hb] at h
  simp [tlaStepFmha?, tlaStepWith, hc] at h
  exact ⟨(congrArg (fun q => q.state) h.1).symm, h.2.symm⟩

theorem fmhaStep_sync_state (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .sync)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl)) :
    m'.state = m.state ∧ ctl = .next := by
  rw [fmhaEpilogueStep_other m _ ha hb] at h
  simp [tlaStepFmha?, tlaStepWith, hc] at h
  exact ⟨(congrArg (fun q => q.state) h.1).symm, h.2.symm⟩


end IntelGpu
