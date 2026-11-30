-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueStepTotal
public import Intel.FmhaEpilogueRun

@[expose] public section

/-!
# Range-level totality of the epilogue step

`FmhaStepTotal` is the per-PC executability predicate: ALU parses, stores
with parsed addresses, and the housekeeping classes. `runPcs_total` proves
any epilogue PC list whose instructions are all total executes successfully
from any machine.
-/

namespace IntelGpu

def FmhaStepTotal (pc : Nat) : Prop :=
  match parseTlaAluPlain (fmhaInstrAt pc) with
  | some a => True
  | none =>
      match parseTlaBlock2dPlainStore (fmhaInstrAt pc) with
      | some b => (parseTlaAddr b.addr).isSome = true
      | none =>
          match classifyFmha (fmhaInstrAt pc) with
          | .mov _ => True
          | .alu _ => True
          | .send _ => True
          | .label => True
          | .sync => True
          | _ => False

theorem fmhaEpilogueStep_total_of (m : TlaFullMachine) (pc : Nat)
    (h : FmhaStepTotal pc) :
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c) := by
  unfold FmhaStepTotal at h
  split at h
  · rename_i a ha
    exact fmhaEpilogueStep_total_alu m pc a ha
  · rename_i ha
    split at h
    · rename_i b hb
      exact fmhaEpilogueStep_total_store m pc b ha hb h
    · rename_i hb
      split at h
      · rename_i mv hc
        exact fmhaEpilogueStep_total_mov m pc mv ha hb hc
      · rename_i a hc
        exact fmhaEpilogueStep_total_aluInt m pc a ha hb hc
      · rename_i s hc
        exact fmhaEpilogueStep_total_send m pc s ha hb hc
      · rename_i hc
        exact fmhaEpilogueStep_total_label m pc ha hb hc
      · rename_i hc
        exact fmhaEpilogueStep_total_sync m pc ha hb hc
      all_goals cases h



theorem runPcs_total (m : TlaFullMachine) (pcs : List Nat)
    (hall : ∀ pc ∈ pcs, FmhaStepTotal pc) :
    ∃ m', runPcs m pcs = some m' := by
  induction pcs generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons pc rest ih =>
      obtain ⟨m1, c1, hs⟩ := fmhaEpilogueStep_total_of m pc (hall pc (by simp))
      obtain ⟨m', h⟩ := ih m1 (fun q hq => hall q (List.mem_cons_of_mem pc hq))
      exact ⟨m', by simp [runPcs, hs, h]⟩


end IntelGpu
