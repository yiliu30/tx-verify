import Intel.FmhaEpilogueTruePrefix
import Intel.TlaAluStepTotal
namespace IntelGpu

def fmhaStepTotalB (pc : Nat) : Bool :=
  match parseTlaAluPlain (fmhaInstrAt pc) with
  | some _ => true
  | none =>
      match parseTlaBlock2dPlainStore (fmhaInstrAt pc) with
      | some b => (parseTlaAddr b.addr).isSome
      | none =>
          match classifyFmha (fmhaInstrAt pc) with
          | .mov _ => true
          | .alu _ => true
          | .send _ => true
          | .label => true
          | .sync => true
          | _ => false

theorem fmhaEpilogueStep_total (m : TlaFullMachine) (pc : Nat)
    (hok : fmhaStepTotalB pc = true) :
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c) := by
  unfold fmhaStepTotalB at hok
  cases ha : parseTlaAluPlain (fmhaInstrAt pc) with
  | some a =>
      obtain ⟨st, hs⟩ := tlaAluFloatStateStep?_total m a
      refine ⟨{ m with state := st }, .next, ?_⟩
      rw [fmhaEpilogueStep_alu m _ a ha, hs]
      rfl
  | none =>
      rw [ha] at hok
      cases hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) with
      | some b =>
          rw [hb] at hok
          change (parseTlaAddr b.addr).isSome = true at hok
          obtain ⟨a', hpa⟩ := Option.isSome_iff_exists.mp hok
          exact ⟨_, _, by
            rw [fmhaEpilogueStep_store m _ b ha hb]
            unfold TlaBlock2d.loadStoreStep
            cases hw : b.window? with
            | none => simp [hw]
            | some w =>
                cases hl : b.isLoadAny with
                | true =>
                    unfold tlaBlock2dLoadW?
                    simp [hpa]
                    exact ⟨rfl, rfl⟩
                | false =>
                    unfold tlaBlock2dStoreW?
                    simp [hpa]
                    exact ⟨rfl, rfl⟩⟩
      | none =>
          rw [hb] at hok
          cases hc : classifyFmha (fmhaInstrAt pc) with
          | mov mv =>
              exact ⟨_, _, by
                rw [fmhaEpilogueStep_other m _ ha hb]
                simp [tlaStepFmha?, tlaStepWith, hc]⟩
          | alu a =>
              obtain ⟨st, hs⟩ := tlaAluStateStep?_total m a
              refine ⟨{ m with state := st }, .next, ?_⟩
              rw [fmhaEpilogueStep_other m _ ha hb, tlaStepFmha?_alu m _ a hc, hs]
              rfl
          | send s =>
              exact ⟨_, _, by
                rw [fmhaEpilogueStep_other m _ ha hb]
                simp [tlaStepFmha?, tlaStepWith, hc]⟩
          | label =>
              exact ⟨_, _, by
                rw [fmhaEpilogueStep_other m _ ha hb]
                simp [tlaStepFmha?, tlaStepWith, hc]⟩
          | sync =>
              exact ⟨_, _, by
                rw [fmhaEpilogueStep_other m _ ha hb]
                simp [tlaStepFmha?, tlaStepWith, hc]⟩
          | wordMov wm => rw [hc] at hok; cases hok
          | dpas d => rw [hc] at hok; cases hok
          | b2d b => rw [hc] at hok; cases hok
          | cmp c => rw [hc] at hok; cases hok
          | sel s => rw [hc] at hok; cases hok
          | bfn b => rw [hc] at hok; cases hok
          | jmp j => rw [hc] at hok; cases hok
          | syncAllwr s => rw [hc] at hok; cases hok
          | math mt => rw [hc] at hok; cases hok
          | fmhaDpas d => rw [hc] at hok; cases hok
          | other => rw [hc] at hok; cases hok

end IntelGpu
