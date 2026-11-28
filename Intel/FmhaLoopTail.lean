-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLoop
public import Intel.TlaJmpCond

@[expose] public section

/-!
# The FMHA KV-tile loop tail

The loop tail increments `r1.10`, computes the bound `r2.2 = r1.14 >> 5`,
sets `f3.0 = (r1.10 < r2.2)`, and exits via `(W&~f3.0) jmpi _0_034` when the
counter has reached the bound; otherwise the unconditional
`(W) jmpi _0_035` is the back edge.
-/

namespace IntelGpu

def fmhaExitJmp : TlaJmp := ⟨"(W&~f3.0) jmpi", "_0_034"⟩

def fmhaBackJmp : TlaJmp := ⟨"(W) jmpi", "_0_035"⟩

theorem fmhaExitJmp_cond : parseTlaCond fmhaExitJmp.predicate = .flag 3 0 true := by
  decide

theorem fmhaBackJmp_cond : parseTlaCond fmhaBackJmp.predicate = .always := by decide

theorem fmhaExitJmp_taken (st : TlaState) :
    (parseTlaCond fmhaExitJmp.predicate).taken st = true ↔ st.flags 3 0 = 0 := by
  rw [fmhaExitJmp_cond]
  simp [TlaCond.taken]

theorem fmhaBackJmp_taken (st : TlaState) :
    (parseTlaCond fmhaBackJmp.predicate).taken st = true := by
  rw [fmhaBackJmp_cond]
  rfl

/-- The loop-tail comparison at PC 1679. -/
def fmhaLoopCmp : TlaCmp :=
  ⟨"(W) cmp", ⟨16, 0, true⟩, "lt", 3, 0,
    .reg ⟨1, 0, 10, 0, 1, 0⟩, .reg ⟨2, 0, 2, 0, 1, 0⟩⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaLoopCmp :
    (fmhaParsedAt 1679).bind parseTlaCmpInstr = some fmhaLoopCmp := by decide

theorem fmhaLoopCmp_holds (st : TlaState) :
    fmhaLoopCmp.holds st = decide (st.regs 1 10 < st.regs 2 2) := by
  simp [fmhaLoopCmp, TlaCmp.holds, TlaCmp.valL, TlaCmp.valR, readTlaSrcState, srcIndex]

theorem fmhaLoopCmp_step (st : TlaState) :
    TlaCmp.step st fmhaLoopCmp =
      { st with flags := writeBank st.flags 3 0 (if fmhaLoopCmp.holds st then 1 else 0) } := by
  have h : fmhaLoopCmp.condFlag = none := by decide
  rw [TlaCmp.step_unconditional st fmhaLoopCmp h]
  simp [fmhaLoopCmp, TlaCmp.writeFlag]

/-- After the comparison, the exit jump is taken exactly when the counter
has reached the bound. -/
theorem fmhaLoopExit_iff (st : TlaState) :
    (parseTlaCond fmhaExitJmp.predicate).taken (TlaCmp.step st fmhaLoopCmp) = true ↔
      ¬ st.regs 1 10 < st.regs 2 2 := by
  rw [fmhaExitJmp_taken, fmhaLoopCmp_step]
  simp [writeBank_same, fmhaLoopCmp_holds]

end IntelGpu
