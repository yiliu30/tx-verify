-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseControl

@[expose] public section

/-!
# The LSE exponent select chain

PC 1950 loads `-23.0` into `r2.1`. PCs 1952/1953 then select the exponent
correction and the scaled mantissa from the subnormal flag `f3.1`:

* `lseLogSel7` writes `0` for subnormals and `-23.0` otherwise;
* `lseLogSel1` writes the scaled mantissa `r2.3` for subnormals and `r2.2`
  otherwise.

`lseLogSelectChain` threads the move and both selects and exposes the final
`r2.7`/`r2.1` values.
-/

namespace IntelGpu

def lseLogNeg23 : TlaMov :=
  ⟨⟨1, 0, true⟩, .reg ⟨2, 0, 1, 1, 1, 1⟩, .imm (0xC1B80000 : Int) .ud⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogNeg23 :
    (lseParsedAt 1950).bind parseTlaMovInstr = some lseLogNeg23 := by decide

theorem lseLogNeg23_value (rf : RegFile) :
    tlaMovStep rf lseLogNeg23 2 1 = BitVec.ofInt 32 (0xC1B80000 : Int) := by
  unfold tlaMovStep
  simp [lseLogNeg23, readTlaSrc, writeTlaMasked, Exec.laneActive]

theorem lseLogSel7_step (st : TlaState) :
    (TlaSel.step st lseLogSel7).regs 2 7 = TlaSel.value st lseLogSel7 0 := by
  unfold TlaSel.step
  simp [lseLogSel7, writeTlaMasked, Exec.laneActive]

theorem lseLogSel1_step (st : TlaState) :
    (TlaSel.step st lseLogSel1).regs 2 1 = TlaSel.value st lseLogSel1 0 := by
  unfold TlaSel.step
  simp [lseLogSel1, writeTlaMasked, Exec.laneActive]

theorem lseLogSel7_step_flags (st : TlaState) :
    (TlaSel.step st lseLogSel7).flags = st.flags := by
  unfold TlaSel.step
  simp [lseLogSel7]

theorem lseLogSel7_step_regs22 (st : TlaState) :
    (TlaSel.step st lseLogSel7).regs 2 2 = st.regs 2 2 := by
  unfold TlaSel.step
  simp [lseLogSel7, writeTlaMasked]

theorem lseLogSel7_step_regs23 (st : TlaState) :
    (TlaSel.step st lseLogSel7).regs 2 3 = st.regs 2 3 := by
  unfold TlaSel.step
  simp [lseLogSel7, writeTlaMasked]

theorem lseLogNeg23_frame22 (st : TlaState) :
    ({ st with regs := tlaMovStep st.regs lseLogNeg23 }).regs 2 2 = st.regs 2 2 := by
  simp [lseLogNeg23, tlaMovStep, writeTlaMasked, Exec.laneActive]

theorem lseLogNeg23_frame23 (st : TlaState) :
    ({ st with regs := tlaMovStep st.regs lseLogNeg23 }).regs 2 3 = st.regs 2 3 := by
  simp [lseLogNeg23, tlaMovStep, writeTlaMasked, Exec.laneActive]

theorem lseLogSelectChain (st st1 st2 st3 : TlaState)
    (h1 : st1 = { st with regs := tlaMovStep st.regs lseLogNeg23 })
    (h2 : st2 = TlaSel.step st1 lseLogSel7)
    (h3 : st3 = TlaSel.step st2 lseLogSel1) :
    st2.regs 2 7 =
        (if st.flags 3 1 = 0 then (0#32 : Word) else (BitVec.ofInt 32 (0xC1B80000 : Int))) ∧
      st3.regs 2 1 =
        (if st.flags 3 1 = 0 then st.regs 2 2 else st.regs 2 3) := by
  constructor
  · rw [h2, lseLogSel7_step, lseLogSel7_value]
    simp [h1, lseLogNeg23_value]
  · rw [h3, lseLogSel1_step, lseLogSel1_value]
    rw [h2]
    rw [lseLogSel7_step_flags, lseLogSel7_step_regs22, lseLogSel7_step_regs23]
    rw [h1]
    rw [lseLogNeg23_frame22, lseLogNeg23_frame23]

end IntelGpu
