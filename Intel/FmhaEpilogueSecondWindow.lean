-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueFirstWindow

@[expose] public section

/-!
# The second epilogue window, end to end

`secondNormRun` executes the eight normalization muls at PCs 1785-1793 in
PC order. The final state has `r210..r217` equal to `fp32Mul` of the
original sources `r82..r89` and the reciprocals `r4.8..r4.15`.

`secondNormEntries_eq_table` anchors the window to the parser-derived
complete table: it is exactly the second eight-entry slice.
-/

namespace IntelGpu

def secondNormEntries : List FmhaNormMulEntry :=
  [⟨1785, 210, 82, 0, 8⟩, ⟨1786, 211, 83, 0, 9⟩,
   ⟨1788, 212, 84, 0, 10⟩, ⟨1789, 213, 85, 0, 11⟩,
   ⟨1790, 214, 86, 0, 12⟩, ⟨1791, 215, 87, 0, 13⟩,
   ⟨1792, 216, 88, 0, 14⟩, ⟨1793, 217, 89, 0, 15⟩]

set_option maxRecDepth 1000000 in
theorem secondNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 8).take 8 = secondNormEntries := by
  decide

def secondNormOps : List LseOp :=
  secondNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem secondNormRun (st : TlaState) :
    ∃ st', runLseOps st secondNormOps = some st' ∧
      (∀ k < 16, st'.regs 210 k = fp32Mul (st.regs 82 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 211 k = fp32Mul (st.regs 83 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 212 k = fp32Mul (st.regs 84 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 213 k = fp32Mul (st.regs 85 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 214 k = fp32Mul (st.regs 86 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 215 k = fp32Mul (st.regs 87 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 216 k = fp32Mul (st.regs 88 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 217 k = fp32Mul (st.regs 89 k) (st.regs 4 15)) := by
  simp [runLseOps, secondNormOps, secondNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

end IntelGpu
