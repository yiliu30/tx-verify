-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueStateOnly
public import Intel.FmhaEpilogueRun

@[expose] public section

/-!
# State congruence for state-only epilogue steps

Machines with equal register state behave identically on every state-only
instruction: the step succeeds with the same resulting state.
`runPcs_state_only_congr` lifts this to a PC list, which is the core of the
store-erasure bridge.
-/

namespace IntelGpu

theorem fmhaEpilogueStep_state_only_succ (m1 m2 : TlaFullMachine) (pc : Nat)
    (hsame : m1.state = m2.state) (hok : fmhaStepStateOnly pc = true) :
    ∀ (m1' : TlaFullMachine) (c1 : TlaCtl),
      fmhaEpilogueStep m1 (fmhaInstrAt pc) = some (m1', c1) →
      ∃ m2' c2, fmhaEpilogueStep m2 (fmhaInstrAt pc) = some (m2', c2) ∧
        m2'.state = m1'.state := by
  intro m1' c1 h1
  unfold fmhaStepStateOnly at hok
  cases ha : parseTlaAluPlain (fmhaInstrAt pc) with
  | some a =>
      obtain ⟨st, hs, hm, hc⟩ := fmhaStep_alu_state m1 m1' c1 pc a ha h1
      rw [hsame] at hs
      refine ⟨{ m2 with state := st }, .next, ?_, ?_⟩
      · rw [fmhaEpilogueStep_alu m2 _ a ha]
        simp [hs]
      · rw [hm]
  | none =>
      rw [ha] at hok
      cases hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) with
      | some b =>
          rw [hb] at hok
          have hl : b.isLoadAny = false := by
            cases hlb : b.isLoadAny with
            | false => rfl
            | true => simp [hb, hlb] at hok
          cases hw : b.window? with
          | none =>
              rw [fmhaEpilogueStep_store m1 _ b ha hb] at h1
              simp only [TlaBlock2d.loadStoreStep, hw] at h1
              refine ⟨m2, .next, ?_, ?_⟩
              · rw [fmhaEpilogueStep_store m2 _ b ha hb]
                simp [TlaBlock2d.loadStoreStep, hw]
              · exact congrArg (fun q => q.1.state) (Option.some.inj h1).symm ▸ hsame.symm
          | some w =>
              rw [fmhaEpilogueStep_store m1 _ b ha hb] at h1
              simp only [TlaBlock2d.loadStoreStep, hw, hl] at h1
              cases hst : tlaBlock2dStoreW? m1.state m1.mem m1.bti w b with
              | none => simp [hst] at h1
              | some p1 =>
                  simp [hst] at h1
                  have hp : ∃ a', parseTlaAddr b.addr = some a' := by
                    unfold tlaBlock2dStoreW? at hst
                    cases hpa : parseTlaAddr b.addr with
                    | none => simp [hpa] at hst
                    | some a' => exact ⟨a', rfl⟩
                  obtain ⟨a', hpa⟩ := hp
                  refine ⟨{ m2 with state := m2.state, mem :=
                    (m2.mem.storeTile (a'.effAddr m2.state m2.bti)
                      (fun l => if b.exec.elementActive l then
                        m2.state.regs (w.laneReg l) (w.laneElem l)
                        else m2.mem.loadTile (a'.effAddr m2.state m2.bti) l)) }, .next, ?_, ?_⟩
                  · rw [fmhaEpilogueStep_store m2 _ b ha hb]
                    simp only [TlaBlock2d.loadStoreStep, hw, hl]
                    unfold tlaBlock2dStoreW?
                    simp [hpa]
                  · obtain ⟨rfl, rfl⟩ := h1
                    rw [tlaBlock2dStoreW?_regs m1.state m1.mem m1.bti w b p1 hst]
                    exact hsame.symm
      | none =>
          rw [hb] at hok
          cases hc : classifyFmha (fmhaInstrAt pc) with
          | mov mv =>
              rw [hc] at hok
              obtain ⟨hm, hctl⟩ := fmhaStep_mov_state m1 m1' c1 pc mv ha hb hc h1
              refine ⟨{ m2 with state := { m2.state with regs := tlaMovStep m2.state.regs mv } }, .next, ?_, ?_⟩
              · rw [fmhaEpilogueStep_other m2 _ ha hb, tlaStepFmha?_mov m2 _ mv hc]
              · rw [hm]
                rw [← hsame]
          | alu a =>
              rw [hc] at hok
              obtain ⟨st, hs, hm, hctl⟩ := fmhaStep_aluInt_state m1 m1' c1 pc a ha hb hc h1
              rw [hsame] at hs
              refine ⟨{ m2 with state := st }, .next, ?_, ?_⟩
              · rw [fmhaEpilogueStep_other m2 _ ha hb, tlaStepFmha?_alu m2 _ a hc]
                simp [hs]
              · rw [hm]
          | send s =>
              rw [hc] at hok
              obtain ⟨hm, hctl⟩ := fmhaStep_send_state m1 m1' c1 pc s ha hb hc h1
              refine ⟨{ m2 with log := tlaSendStep m2.log s }, .next, ?_, ?_⟩
              · rw [fmhaEpilogueStep_other m2 _ ha hb]
                simp [tlaStepFmha?, tlaStepWith, hc]
              · rw [hm, hsame]
          | label =>
              rw [hc] at hok
              obtain ⟨hm, hctl⟩ := fmhaStep_label_state m1 m1' c1 pc ha hb hc h1
              refine ⟨m2, .next, ?_, ?_⟩
              · rw [fmhaEpilogueStep_other m2 _ ha hb]
                simp [tlaStepFmha?, tlaStepWith, hc]
              · rw [hm, hsame]
          | sync =>
              rw [hc] at hok
              obtain ⟨hm, hctl⟩ := fmhaStep_sync_state m1 m1' c1 pc ha hb hc h1
              refine ⟨m2, .next, ?_, ?_⟩
              · rw [fmhaEpilogueStep_other m2 _ ha hb]
                simp [tlaStepFmha?, tlaStepWith, hc]
              · rw [hm, hsame]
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



theorem runPcs_state_only_congr (m1 m2 : TlaFullMachine) (pcs : List Nat)
    (hsame : m1.state = m2.state)
    (hall : pcs.all fmhaStepStateOnly = true)
    (m1' : TlaFullMachine) (h1 : runPcs m1 pcs = some m1') :
    ∃ m2', runPcs m2 pcs = some m2' ∧ m2'.state = m1'.state := by
  induction pcs generalizing m1 m2 with
  | nil =>
      simp only [runPcs, Option.some.injEq] at h1
      exact ⟨m2, rfl, by rw [← h1]; exact hsame.symm⟩
  | cons pc rest ih =>
      simp only [runPcs] at h1
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨hpc, hrest⟩ := hall
      cases hs : fmhaEpilogueStep m1 (fmhaInstrAt pc) with
      | none => simp [hs] at h1
      | some mp =>
          obtain ⟨m1a, c1⟩ := mp
          simp [hs] at h1
          obtain ⟨m2a, c2, hs2, hstate⟩ :=
            fmhaEpilogueStep_state_only_succ m1 m2 pc hsame hpc m1a c1 hs
          obtain ⟨m2', h2', hst⟩ := ih m1a m2a hstate.symm hrest h1
          exact ⟨m2', by simp [runPcs, hs2, h2'], hst⟩


end IntelGpu
