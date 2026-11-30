-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueRun
public import Intel.FmhaEpilogueFullRun

@[expose] public section

/-!
# The mul-PC program-order run

Running the normalization table's PCs in program order through the
float-aware epilogue step gives exactly the state of the model run
`fmhaNormMulOps`. Consequently the data registers after the program-order
mul run carry the verified `fp32Mul` values of the original sources.
-/

namespace IntelGpu

theorem runPcs_mulList (m : TlaFullMachine) (es : List FmhaNormMulEntry)
    (hall : ∀ e ∈ es, e ∈ fmhaNormMulEntriesAll) :
    runPcs m (es.map (fun e => e.pc)) =
      (runLseOps m.state (es.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e)))).map
        (fun st => { m with state := st }) := by
  induction es generalizing m with
  | nil => rfl
  | cons e rest ih =>
      have he : e ∈ fmhaNormMulEntriesAll := hall e (by simp)
      have hrest : ∀ x ∈ rest, x ∈ fmhaNormMulEntriesAll :=
        fun x hx => hall x (List.mem_cons_of_mem e hx)
      rw [List.map_cons, runPcs, List.map_cons, runLseOps, fmhaEpilogueStep_mulPC m e he]
      have hle : lseOpStep m.state (LseOp.alu (fmhaNormMulEntryAlu e)) =
          tlaAluFloatStateStep? fp32AluModel m.state (fmhaNormMulEntryAlu e) := rfl
      rw [hle]
      cases hstep : tlaAluFloatStateStep? fp32AluModel m.state (fmhaNormMulEntryAlu e) with
      | none => simp
      | some st =>
          simp only [Option.map_some, Option.bind_some]
          exact ih { m with state := st } hrest


theorem runPcs_aluPcs (m m' : TlaFullMachine)
    (h : runPcs m fmhaEpilogueAluPcs = some m') :
    ∃ st', runLseOps m.state fmhaNormMulOps = some st' ∧ m'.state = st' := by
  have h1 := runPcs_mulList m fmhaNormMulEntriesAll (fun e he => he)
  rw [fmhaEpilogueAluPcs_eq] at h
  rw [show fmhaNormPcsAll = fmhaNormMulEntriesAll.map (fun e => e.pc) from rfl] at h
  rw [h1] at h
  rcases hr : runLseOps m.state
      (fmhaNormMulEntriesAll.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) with _ | st
  · rw [hr] at h
    simp at h
  · rw [hr] at h
    simp at h
    exact ⟨st, hr, by rw [← h]⟩


theorem runPcs_aluPcs_values (m m' : TlaFullMachine)
    (h : runPcs m fmhaEpilogueAluPcs = some m') :
    ∀ e ∈ fmhaNormMulEntriesAll, ∀ k < 16,
      m'.state.regs e.dstReg k = fp32Mul (m.state.regs e.src1Reg k) (m.state.regs 4 e.src2Sub) := by
  obtain ⟨st', hrun, hst⟩ := runPcs_aluPcs m m' h
  obtain ⟨st'', hrun', hval⟩ := fmhaNormAllRun m.state
  have heq : st'' = st' := by
    rw [hrun'] at hrun
    exact Option.some.inj hrun
  intro e he k hk
  rw [hst, ← heq]
  exact hval e he k hk

end IntelGpu
