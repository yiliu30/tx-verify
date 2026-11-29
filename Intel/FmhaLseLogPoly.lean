-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseMad

@[expose] public section

/-!
# The LSE software log2 path

Positive finite inputs take the software path at PCs 1948-1972. The
mantissa is extracted by `and 0x7FFFFF`, the exponent by `asr 23`, and the
final polynomial step is `mad r2.4 = r2.1 * r1.3 + r2.3`.
-/

namespace IntelGpu

/-- PC 1955: `and r2.1 = r2.2 & 0x7FFFFF`. -/
def lseLogMant : TlaAlu :=
  ⟨.and, ⟨1, 0, true⟩, .r ⟨2, 0, 1, 1, 1, 1⟩,
    .reg ⟨2, 0, 2, 0, 1, 0⟩, .imm 8388607 .d32, none⟩

/-- PC 1957: `asr r2.1 = r2.2 >>> 23` (arithmetic). -/
def lseLogExp : TlaAlu :=
  ⟨.asr, ⟨1, 0, true⟩, .r ⟨2, 0, 1, 1, 1, 1⟩,
    .reg ⟨2, 0, 2, 0, 1, 0⟩, .imm 23 .w16, none⟩

/-- PC 1972: `mad r2.4 = r2.1 * r1.3 + r2.3`. -/
def lseLogFinal : TlaAlu :=
  ⟨.mad, ⟨1, 0, true⟩, .r ⟨2, 0, 4, 1, 1, 1⟩,
    .reg ⟨2, 0, 1, 0, 1, 0⟩, .reg ⟨1, 0, 3, 0, 1, 0⟩,
    some (.reg ⟨2, 0, 3, 0, 1, 0⟩)⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogMant :
    (lseParsedAt 1955).bind parseTlaAluInstr = some lseLogMant := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLseLogExp :
    (lseParsedAt 1957).bind parseTlaAluInstr = some lseLogExp := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLseLogFinal :
    (lseParsedAt 1972).bind parseTlaAluInstr = some lseLogFinal := by
  decide

theorem lseLogMant_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st lseLogMant = some st' ∧
      st'.regs 2 1 = st.regs 2 2 &&& 8388607 := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogMant, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem lseLogExp_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st lseLogExp = some st' ∧
      st'.regs 2 1 = (st.regs 2 2).sshiftRight 23 := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogExp, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem lseLogFinal_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st lseLogFinal = some st' ∧
      st'.regs 2 4 = st.regs 2 1 * st.regs 1 3 + st.regs 2 3 := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogFinal, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

end IntelGpu
