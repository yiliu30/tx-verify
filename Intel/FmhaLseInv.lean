-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseLog

@[expose] public section

/-!
# The LSE input reciprocal

The LSE log subroutine starts at PC 1940 with
`(W) math.inv r2.2 = inv(r4.0)`. This module records the parse and the
`MufuModel.invFun` value law.
-/

namespace IntelGpu

/-- PC 1940: `(W) math.inv r2.2 = inv(r4.0)`. -/
def lseInv : TlaMath :=
  ⟨.inv, ⟨1, 0, true⟩, ⟨2, 0, 2, 1, 1, 1⟩, .reg ⟨4, 0, 0, 0, 1, 0⟩⟩

set_option maxRecDepth 1000000 in
theorem parseLseInv :
    (lseParsedAt 1940).bind parseTlaMath = some lseInv := by
  decide

/-- The reciprocal writes `invFun` of the source into `r2.2`. -/
theorem lseInv_value (model : MufuModel) (rf : RegFile) :
    TlaMath.step model rf lseInv 2 2 = model.invFun (rf 4 0) := by
  have hd : lseInv.dst.hstride = 1 := by decide
  have ha : lseInv.exec.elementActive 0 = true := by
    simp [lseInv, Exec.elementActive, Exec.laneActive, Exec.laneForElement]
  have h := TlaMath.step_value model rf lseInv 0 hd ha
  simpa [lseInv, TlaMath.value, readTlaSrc, readTlaSrcState, srcIndex,
    Grf.dstIndex] using h

end IntelGpu
