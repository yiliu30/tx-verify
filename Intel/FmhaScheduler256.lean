-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaSchedulerLoop

@[expose] public section

/-!
# The 256x256 prefill scheduler instance

The hardware conformance runs use one V block, one Q block, one batch and one
head. This module instantiates the scheduler enumeration at that shape:

* one workgroup `(0,0,0)`;
* KV tiles `0..7`;
* the Individual coordinate map returns `(0,0,0,0)`.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
/-- The single workgroup of the 256x256, batch-1, one-head shape. -/
theorem fmhaWorkgroups_256 :
    fmhaWorkgroups 1 1 1 = [⟨0, 0, 0⟩] := by
  decide

set_option maxRecDepth 1000000 in
/-- The eight KV tiles of a 256-element KV sequence. -/
theorem fmhaKvTiles_256 :
    fmhaKvTiles 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by
  decide

set_option maxRecDepth 1000000 in
/-- The Individual coordinate map at the single 256x256 workgroup. -/
theorem fmhaIndividualCoord_256 :
    fmhaIndividualCoord 1 1 1 0 0 0 = ⟨0, 0, 0, 0⟩ := by
  decide

/-- End-to-end scheduler instance for the hardware-tested 256x256 shape. -/
theorem fmha_scheduler_256 :
    fmhaWorkgroups 1 1 1 = [⟨0, 0, 0⟩] ∧
      fmhaKvTiles 8 = [0, 1, 2, 3, 4, 5, 6, 7] ∧
      fmhaIndividualCoord 1 1 1 0 0 0 = ⟨0, 0, 0, 0⟩ :=
  ⟨fmhaWorkgroups_256, fmhaKvTiles_256, fmhaIndividualCoord_256⟩

end IntelGpu
