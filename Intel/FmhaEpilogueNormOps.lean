-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueNormAllValue
public import Intel.FmhaLseChain

@[expose] public section

/-!
# Normalization mul execution list

`fmhaNormMulOps` is the 128-entry ALU execution list for the epilogue
normalization muls. The table's PCs are strictly increasing and distinct,
so the list is a valid PC-order schedule.
-/

namespace IntelGpu


def fmhaNormMulOps : List LseOp :=
  fmhaNormMulEntriesAll.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

def fmhaNormPcsAll : List Nat :=
  fmhaNormMulEntriesAll.map (fun e => e.pc)

def sortedNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && sortedNat (b :: rest)

theorem fmhaNormMulOps_length : fmhaNormMulOps.length = 128 := by
  rw [fmhaNormMulOps, List.length_map]
  exact fmhaNormMulEntriesAll_length

set_option maxRecDepth 1000000 in
theorem fmhaNormPcsAll_sorted : sortedNat fmhaNormPcsAll = true := by decide

set_option maxRecDepth 1000000 in
theorem fmhaNormPcsAll_nodup : fmhaNormPcsAll.Nodup := by decide

end IntelGpu
