-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLaunchEntry
public import Intel.FmhaLoop

@[expose] public section

/-!
# The cache-relative-start branch

PC 496 compares the cache-relative start `r2.2` with zero and PC 503 jumps
to `_0_030` when `f0.1` is clear. With the zero start proved in
`Intel.FmhaLaunchEntry`, the jump is taken and the payload-offset update
block at `_0_031` (PC 504) is skipped.
-/

namespace IntelGpu

/-- PC 496: `(W) cmp (gt)f0.1 null r2.2 0:w`. -/
def fmhaStartCmp : TlaCmp :=
  ⟨"(W) cmp", ⟨16, 0, true⟩, "gt", 0, 1,
    .reg ⟨2, 0, 2, 0, 1, 0⟩, .imm 0 .w16⟩

/-- PC 503: `(W&~f0.1) jmpi _0_030`. -/
def fmhaStartJmp : TlaJmp := ⟨"(W&~f0.1) jmpi", "_0_030"⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaStartCmp :
    (fmhaParsedAt 496).bind parseTlaCmpInstr = some fmhaStartCmp := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaStartJmp :
    (fmhaParsedAt 503).bind parseTlaJmpInstr = some fmhaStartJmp := by
  decide

theorem fmhaStartCmp_holds (st : TlaState) :
    fmhaStartCmp.holds st = decide (0#32 < st.regs 2 2) := by
  simp [fmhaStartCmp, TlaCmp.holds, TlaCmp.valL, TlaCmp.valR,
    readTlaSrcState, srcIndex]

theorem fmhaStartCmp_step (st : TlaState) :
    TlaCmp.step st fmhaStartCmp =
      { st with flags :=
          writeBank st.flags 0 1 (if fmhaStartCmp.holds st then 1 else 0) } := by
  have h : fmhaStartCmp.condFlag = none := by decide
  rw [TlaCmp.step_unconditional st fmhaStartCmp h]
  simp [fmhaStartCmp, TlaCmp.writeFlag]

theorem fmhaStartJmp_cond :
    parseTlaCond fmhaStartJmp.predicate = .flag 0 1 true := by
  decide

theorem fmhaStartJmp_taken (st : TlaState) (h : st.flags 0 1 = 0) :
    (parseTlaCond fmhaStartJmp.predicate).taken st = true := by
  rw [fmhaStartJmp_cond]
  simp [TlaCond.taken, h]

set_option maxRecDepth 1000000 in
/-- The jump target `_0_030` is PC 577. -/
theorem fmhaStartJmp_target : fmhaLabelPc "_0_030" = some 577 := by
  decide

set_option maxRecDepth 1000000 in
/-- The skipped payload-update block `_0_031` is PC 504. -/
theorem fmhaSkippedBlock : fmhaLabelPc "_0_031" = some 504 := by
  decide

/-- A zero cache-relative start clears `f0.1`, so the jump to `_0_030` is
taken and the payload-offset update block is skipped. -/
theorem fmhaStartBranch (st st' : TlaState) (seqKv seqKvCache : Nat)
    (hbridge : FmhaIndividualLoopBridge st seqKv seqKvCache)
    (hcmp : TlaCmp.step st fmhaStartCmp = st') :
    (parseTlaCond fmhaStartJmp.predicate).taken st' = true := by
  have hzero : st.regs 2 2 = 0#32 := hbridge.start
  have hholds : fmhaStartCmp.holds st = false := by
    rw [fmhaStartCmp_holds, hzero]
    decide
  have hflag : st'.flags 0 1 = 0 := by
    rw [← hcmp, fmhaStartCmp_step]
    simp [hholds, writeBank]
  exact fmhaStartJmp_taken st' hflag

end IntelGpu
