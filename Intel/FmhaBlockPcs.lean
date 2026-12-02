-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaBlockSums
public import Intel.FmhaPvInterleave

@[expose] public section

/-!
# Per-block atom program counters

The PV atom PC list of the schedule module coincides with the
interleaving census list. Zipping the PCs with the accumulator blocks
gives the exact atom PCs of every block: two per PV block and eight per
QK^T block. The QK^T phase sum is rewritten as `init + l.sum` with an
eight-element slab list.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
/-- The two PV atom PC lists coincide. -/
theorem pvDpasPcs_eq_interleave : pvDpasPcs = pvInterleavePcs := by
  decide

def pvBlockPcs : List (Nat × Nat) :=
  pvDpasPcs.zip (pvDpas.map fun d => d.acc0)

set_option maxRecDepth 1000000 in
theorem pvBlockPcs_length : pvBlockPcs.length = 32 := by
  decide

/-- The atom PCs of each PV block, in `pvBlocks` order. -/
def pvBlockAtomPcs : List (List Nat) :=
  pvBlocks.map fun a => (pvBlockPcs.filter fun t => t.2 = a).map fun t => t.1

set_option maxRecDepth 1000000 in
theorem pvBlockAtomPcs_eq :
    pvBlockAtomPcs =
      [[1459, 1470], [1460, 1471], [1457, 1469], [1456, 1468],
       [1579, 1585], [1580, 1586], [1582, 1588], [1581, 1587],
       [1619, 1629], [1620, 1630], [1622, 1632], [1621, 1631],
       [1646, 1651], [1647, 1652], [1649, 1654], [1648, 1653]] := by
  decide

set_option maxRecDepth 1000000 in
theorem pvBlockAtomPcs_two :
    (pvBlockAtomPcs.all fun l => l.length == 2) = true := by
  decide

def qkBlockPcs : List (Nat × Nat) :=
  qkDpasPcs.zip (qkDpas.map fun d => d.acc0)

/-- The atom PCs of each QK^T block, in `qkBlocks` order. -/
def qkBlockAtomPcs : List (List Nat) :=
  qkBlocks.map fun a => (qkBlockPcs.filter fun t => t.2 = a).map fun t => t.1

set_option maxRecDepth 1000000 in
theorem qkBlockAtomPcs_eq :
    qkBlockAtomPcs =
      [[1008, 1021, 1068, 1076, 1116, 1124, 1159, 1162],
       [1007, 1020, 1067, 1075, 1115, 1123, 1158, 1161],
       [995, 1015, 1057, 1063, 1105, 1111, 1149, 1157],
       [1006, 1014, 1056, 1062, 1104, 1110, 1148, 1156]] := by
  decide

set_option maxRecDepth 1000000 in
theorem qkBlockAtomPcs_eight :
    (qkBlockAtomPcs.all fun l => l.length == 8) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Each QK^T block is its initial value plus an eight-element slab sum. -/
theorem qkPhase_eight_slabs (rf : RegFile) (a : Nat) (ha : a ∈ qkBlocks)
    (m n : Nat) (hm : m < 8) (hn : n < 8) :
    ∃ l : List Word, l.length = 8 ∧
      readTileC (runFmhaDpas rf qkDpas) a m n =
        readTileC rf a m n + l.sum := by
  rw [qkPhase_sums rf a ha m n hm hn]
  refine ⟨(qkDpas.filter (fun d => decide (d.acc0 = a))).map
    (fun d => fmhaBf16Slab rf d m n), ?_, rfl⟩
  rw [List.length_map]
  exact qkBlocks_eight a ha

end IntelGpu
