-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaMath
public import Intel.FmhaLseCoverage

@[expose] public section

/-!
# The LSE log value

The LSE kernel evaluates `math.log` 16 times, all from `r2.2`. PC 1946 is
the first: `math.log r2.4 = log(r2.2)`. This module records the parse and
the `MufuModel.logFun` value law.
-/

namespace IntelGpu

/-- The parsed LSE instruction at a program counter. -/
def lseParsedAt (n : Nat) : Option TlaInstr :=
  (lsePc.find? (fun p => p.1 = n)).map (fun p => p.2)

/-- PC 1946: `(W) math.log r2.4 = log(r2.2)`. -/
def lseLog : TlaMath :=
  ⟨.log, ⟨1, 0, true⟩, ⟨2, 0, 4, 1, 1, 1⟩, .reg ⟨2, 0, 2, 0, 1, 0⟩⟩

set_option maxRecDepth 1000000 in
theorem parseLseLog :
    (lseParsedAt 1946).bind parseTlaMath = some lseLog := by
  decide

/-- The log writes `logFun` of the source into `r2.4`. -/
theorem lseLog_value (model : MufuModel) (rf : RegFile) :
    TlaMath.step model rf lseLog 2 4 = model.logFun (rf 2 2) := by
  have hd : lseLog.dst.hstride = 1 := by decide
  have ha : lseLog.exec.elementActive 0 = true := by
    simp [lseLog, Exec.elementActive, Exec.laneActive, Exec.laneForElement]
  have h := TlaMath.step_value model rf lseLog 0 hd ha
  simpa [lseLog, TlaMath.value, readTlaSrc, readTlaSrcState, srcIndex,
    Grf.dstIndex] using h

end IntelGpu
