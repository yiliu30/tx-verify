-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueNormAll

@[expose] public section

/-!
# Normalization mul ordering

The 128 epilogue normalization muls are schedulable in PC order:

* their destination registers are unique;
* destinations lie in `r7..r110` or `r202..r225`;
* every read of a source register happens before any write to it.

These facts are the dependencies needed for the state-threaded epilogue
run.
-/

namespace IntelGpu

def fmhaNormDstRegsAll : List Nat :=
  fmhaNormMulEntriesAll.map (fun e => e.dstReg)

def fmhaNormSrcRegsAll : List Nat :=
  fmhaNormMulEntriesAll.map (fun e => e.src1Reg)

set_option maxRecDepth 1000000 in
theorem fmhaNormDstRegsAll_range :
    fmhaNormDstRegsAll.all (fun d =>
      decide (7 ≤ d ∧ d ≤ 110 ∨ 202 ≤ d ∧ d ≤ 225)) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaNormDstRegsAll_nodup : fmhaNormDstRegsAll.Nodup := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem fmhaNorm_read_before_write :
    fmhaNormMulEntriesAll.all (fun e =>
      fmhaNormMulEntriesAll.all (fun e' =>
        if e'.dstReg = e.src1Reg then decide (e.pc < e'.pc) else true)) = true := by
  decide

end IntelGpu
