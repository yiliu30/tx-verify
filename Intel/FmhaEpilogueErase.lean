-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueStateCongr

@[expose] public section

/-!
# Store erasure for the epilogue run

`fmhaIsStorePc` identifies the store instructions. Running an epilogue PC
list minus its store PCs yields the same final state as the full list:
stores leave the register state unchanged and the surrounding steps are
state-only, so the state congruence applies to the erased suffix.
-/

namespace IntelGpu

def fmhaIsStorePc (pc : Nat) : Bool :=
  (parseTlaAluPlain (fmhaInstrAt pc)).isNone && (parseTlaBlock2dPlainStore (fmhaInstrAt pc)).isSome

theorem filter_all_of_all {l : List Nat} {f g : Nat → Bool}
    (h : l.all f = true) : (l.filter g).all f = true := by
  induction l with
  | nil => rfl
  | cons pc rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hpc, hrest⟩ := h
      have ih' := ih hrest
      by_cases hg : g pc = true
      · simp [List.filter, hg, hpc, ih']
      · simp [List.filter, hg, ih']

theorem runPcs_filter_store_state (l : List Nat) :
    ∀ (m : TlaFullMachine), l.all fmhaStepStateOnly = true →
    ∀ (m' : TlaFullMachine), runPcs m l = some m' →
      ∃ m'', runPcs m (l.filter (fun pc => !fmhaIsStorePc pc)) = some m'' ∧
        m''.state = m'.state := by
  induction l with
  | nil =>
      intro m hall m' h
      exact ⟨m', h, rfl⟩
  | cons pc rest ih =>
      intro m hall m' h
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨hpc, hrest⟩ := hall
      simp only [runPcs] at h
      cases hs : fmhaEpilogueStep m (fmhaInstrAt pc) with
      | none => simp [hs] at h
      | some mp =>
          obtain ⟨m1, c1⟩ := mp
          simp [hs] at h
          by_cases hstore : fmhaIsStorePc pc = true
          · obtain ⟨halu, hstp⟩ := Bool.and_eq_true_iff.mp hstore
            have ha : parseTlaAluPlain (fmhaInstrAt pc) = none := Option.isNone_iff_eq_none.mp halu
            cases hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) with
            | none => rw [hb] at hstp; cases hstp
            | some b =>
                have hl : b.isLoadAny = false := by
                  unfold fmhaStepStateOnly at hpc
                  rw [ha] at hpc
                  rw [hb] at hpc
                  change (!b.isLoadAny) = true at hpc
                  cases hlb : b.isLoadAny with
                  | false => rfl
                  | true => rw [hlb] at hpc; cases hpc
                have hstate : m1.state = m.state := by
                  cases hw : b.window? with
                  | none =>
                      rw [fmhaEpilogueStep_store m _ b ha hb] at hs
                      simp only [TlaBlock2d.loadStoreStep, hw] at hs
                      exact congrArg (fun q => q.1.state) (Option.some.inj hs).symm
                  | some w =>
                      exact fmhaEpilogueStep_store_state m m1 _ b w c1 ha hb hw hl hs
                obtain ⟨m'', h'', hst''⟩ := ih m1 hrest m' h
                have hcong := runPcs_state_only_congr m1 m (rest.filter (fun pc => !fmhaIsStorePc pc))
                  hstate (filter_all_of_all hrest) m'' h''
                obtain ⟨m2', h2', hst2⟩ := hcong
                exact ⟨m2', by simpa [List.filter, hstore] using h2', by rw [hst2, hst'']⟩
          · obtain ⟨m'', h'', hst''⟩ := ih m1 hrest m' h
            refine ⟨m'', ?_, hst''⟩
            have hkeep : (!fmhaIsStorePc pc) = true := by simp [hstore]
            simp only [List.filter]
            rw [hkeep]
            simp only [runPcs, hs, Option.bind_some]
            exact h''

end IntelGpu
