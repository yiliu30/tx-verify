-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueStep
public import Intel.FmhaEpilogueSafe
public import Intel.TlaAluStepTotal

@[expose] public section

/-!
# Per-class totality of the epilogue step

Every epilogue instruction class executes successfully from any machine:
table ALU steps via the FP32 model, block2d stores when the address parses,
and the housekeeping classes directly.
-/

namespace IntelGpu

theorem fmhaEpilogueStep_total_alu (m : TlaFullMachine) (pc : Nat) (a : TlaAlu)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = some a) :
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c) := by
  obtain ⟨st, hs⟩ := tlaAluFloatStateStep?_total m a
  rw [fmhaEpilogueStep_alu m _ a ha, hs]
  exact ⟨_, _, rfl⟩

theorem fmhaEpilogueStep_total_store (m : TlaFullMachine) (pc : Nat) (b : TlaBlock2d)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = some b)
    (hpa : (parseTlaAddr b.addr).isSome = true) :
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c) := by
  obtain ⟨a', hpa'⟩ := Option.isSome_iff_exists.mp hpa
  rw [fmhaEpilogueStep_store m _ b ha hb]
  unfold TlaBlock2d.loadStoreStep
  cases hw : b.window? with
  | none => simp [hw]
  | some w =>
      cases hl : b.isLoadAny with
      | true =>
          unfold tlaBlock2dLoadW?
          simp [hpa']
      | false =>
          unfold tlaBlock2dStoreW?
          simp [hpa']

theorem fmhaEpilogueStep_total_mov (m : TlaFullMachine) (pc : Nat) (mv : TlaMov)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .mov mv) :
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c) := by
  rw [fmhaEpilogueStep_other m _ ha hb]
  simp [tlaStepFmha?, tlaStepWith, hc]

theorem fmhaEpilogueStep_total_aluInt (m : TlaFullMachine) (pc : Nat) (a : TlaAlu)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .alu a) :
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c) := by
  obtain ⟨st, hs⟩ := tlaAluStateStep?_total m a
  rw [fmhaEpilogueStep_other m _ ha hb, tlaStepFmha?_alu m _ a hc, hs]
  exact ⟨_, _, rfl⟩

theorem fmhaEpilogueStep_total_send (m : TlaFullMachine) (pc : Nat) (s : TlaSend)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .send s) :
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c) := by
  rw [fmhaEpilogueStep_other m _ ha hb]
  simp [tlaStepFmha?, tlaStepWith, hc]

theorem fmhaEpilogueStep_total_label (m : TlaFullMachine) (pc : Nat)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .label) :
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c) := by
  rw [fmhaEpilogueStep_other m _ ha hb]
  simp [tlaStepFmha?, tlaStepWith, hc]

theorem fmhaEpilogueStep_total_sync (m : TlaFullMachine) (pc : Nat)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hc : classifyFmha (fmhaInstrAt pc) = .sync) :
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c) := by
  rw [fmhaEpilogueStep_other m _ ha hb]
  simp [tlaStepFmha?, tlaStepWith, hc]


end IntelGpu
