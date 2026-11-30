-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueNormOps

@[expose] public section

/-!
# The first epilogue window, end to end

`firstNormRun` executes the eight normalization muls at PCs 1777-1784 in
PC order. The final state has `r218..r225` equal to `fp32Mul` of the
original sources `r74..r81` and the reciprocals `r4.0..r4.7`.
-/

namespace IntelGpu

def firstNormEntries : List FmhaNormMulEntry :=
  [⟨1777, 218, 74, 0, 0⟩, ⟨1778, 219, 75, 0, 1⟩,
   ⟨1779, 220, 76, 0, 2⟩, ⟨1780, 221, 77, 0, 3⟩,
   ⟨1781, 222, 78, 0, 4⟩, ⟨1782, 223, 79, 0, 5⟩,
   ⟨1783, 224, 80, 0, 6⟩, ⟨1784, 225, 81, 0, 7⟩]

def firstNormOps : List LseOp :=
  firstNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem firstNormRun (st : TlaState) :
    ∃ st', runLseOps st firstNormOps = some st' ∧
      (∀ k < 16, st'.regs 218 k = fp32Mul (st.regs 74 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 219 k = fp32Mul (st.regs 75 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 220 k = fp32Mul (st.regs 76 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 221 k = fp32Mul (st.regs 77 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 222 k = fp32Mul (st.regs 78 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 223 k = fp32Mul (st.regs 79 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 224 k = fp32Mul (st.regs 80 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 225 k = fp32Mul (st.regs 81 k) (st.regs 4 7)) := by
  simp [runLseOps, firstNormOps, firstNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

end IntelGpu
