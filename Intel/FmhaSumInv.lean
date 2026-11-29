-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaRowMax
public import Intel.TlaMath

@[expose] public section

/-!
# The final sum and reciprocal

PC 1773 adds the two partial sums into `r4.0`; PC 1774 takes the reciprocal
with `math.inv`. This is the softmax denominator used by the epilogue.
-/

namespace IntelGpu

/-- PC 1773: `add r4.0 = r7.0 + r4.0`. -/
def fmhaSumFinal : TlaAlu :=
  ⟨.add, ⟨16, 0, true⟩, .r ⟨4, 0, 0, 1, 1, 1⟩,
    .reg ⟨7, 0, 0, 1, 1, 0⟩, .reg ⟨4, 0, 0, 1, 1, 0⟩, none⟩

/-- PC 1774: `math.inv r4.0 = 1 / r4.0`. -/
def fmhaSumInv : TlaMath :=
  ⟨.inv, ⟨16, 0, true⟩, ⟨4, 0, 0, 1, 1, 1⟩, .reg ⟨4, 0, 0, 1, 1, 0⟩⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaSumFinal :
    (fmhaParsedAt 1773).bind parseTlaAluInstr = some fmhaSumFinal := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaSumInv :
    (fmhaParsedAt 1774).bind parseTlaMath = some fmhaSumInv := by
  decide

theorem fmhaSumFinal_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaSumFinal = some st' ∧
      st'.regs 4 0 = st.regs 7 0 + st.regs 4 0 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaSumFinal, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

/-- The reciprocal writes `invFun` of the denominator into each active lane. -/
theorem fmhaSumInv_step (model : MufuModel) (rf : RegFile) (i : Nat)
    (hi : i < 16) :
    TlaMath.step model rf fmhaSumInv 4 i = model.invFun (rf 4 i) := by
  have hd : fmhaSumInv.dst.hstride = 1 := by decide
  have ha : fmhaSumInv.exec.elementActive i = true := by
    simp [fmhaSumInv, Exec.elementActive, Exec.laneActive, Exec.laneForElement, hi]
  have h := TlaMath.step_value model rf fmhaSumInv i hd ha
  simpa [fmhaSumInv, TlaMath.value, readTlaSrc, readTlaSrcState, srcIndex,
    Grf.dstIndex] using h

end IntelGpu
