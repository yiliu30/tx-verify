-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Asm

@[expose] public section

/-!
# FMHA workgroup and KV-tile enumeration

The prefill kernel assigns one Q tile to each workgroup and iterates over KV
tiles. This module fixes the scheduler's enumeration contract:

* `fmhaWorkgroups` enumerates batch, head and Q block;
* `mem_fmhaWorkgroups` characterizes membership by the three bounds;
* `fmhaWorkgroups_length` counts the launch;
* `fmhaKvTiles` enumerates the KV-tile loop.

The remaining bridge is the assembly's `r1.10 = r10.0 + r9.0` launch-id
arithmetic to `qBlock`; this module deliberately keeps that mapping explicit.
-/

namespace IntelGpu

/-- One FMHA workgroup: batch, head and Q block. -/
structure FmhaWorkgroup where
  batch : Nat
  head : Nat
  qBlock : Nat
  deriving DecidableEq, Repr

/-- Enumerate batch-major, then head, then Q block. -/
def fmhaWorkgroups (batchCount headCount qBlockCount : Nat) : List FmhaWorkgroup :=
  (List.range batchCount).flatMap fun b =>
    (List.range headCount).flatMap fun h =>
      (List.range qBlockCount).map fun q => ⟨b, h, q⟩

/-- Scheduler membership is exactly the three launch bounds. -/
theorem mem_fmhaWorkgroups (batchCount headCount qBlockCount : Nat)
    (w : FmhaWorkgroup) :
    w ∈ fmhaWorkgroups batchCount headCount qBlockCount ↔
      w.batch < batchCount ∧ w.head < headCount ∧ w.qBlock < qBlockCount := by
  simp only [fmhaWorkgroups, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨b, hb, h, hh, q, hq, rfl⟩
    exact ⟨hb, hh, hq⟩
  · rintro ⟨hb, hh, hq⟩
    exact ⟨w.batch, hb, w.head, hh, w.qBlock, hq, rfl⟩

theorem fmhaWorkgroupRow_length (b headCount qBlockCount : Nat) :
    ((List.range headCount).flatMap fun h =>
      (List.range qBlockCount).map fun q => FmhaWorkgroup.mk b h q).length =
      headCount * qBlockCount := by
  induction headCount with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append]
      simp [ih, Nat.succ_mul]

/-- The launch has `batch * head * Q-block` workgroups. -/
theorem fmhaWorkgroups_length (batchCount headCount qBlockCount : Nat) :
    (fmhaWorkgroups batchCount headCount qBlockCount).length =
      batchCount * (headCount * qBlockCount) := by
  induction batchCount with
  | zero => simp [fmhaWorkgroups]
  | succ n ih =>
      rw [fmhaWorkgroups, List.range_succ, List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change (fmhaWorkgroups n headCount qBlockCount).length +
        ((List.range headCount).flatMap fun h =>
          (List.range qBlockCount).map fun q => FmhaWorkgroup.mk n h q).length =
        (n + 1) * (headCount * qBlockCount)
      rw [ih, fmhaWorkgroupRow_length n headCount qBlockCount, Nat.succ_mul]

/-- Enumerate the KV tiles visited by one Q workgroup. -/
def fmhaKvTiles (kvTileCount : Nat) : List Nat :=
  List.range kvTileCount

/-- A KV tile is visited exactly when it is below the loop bound. -/
theorem mem_fmhaKvTiles (kvTileCount i : Nat) :
    i ∈ fmhaKvTiles kvTileCount ↔ i < kvTileCount := by
  simp [fmhaKvTiles]

/-- The KV-tile list has the requested length. -/
theorem fmhaKvTiles_length (kvTileCount : Nat) :
    (fmhaKvTiles kvTileCount).length = kvTileCount := by
  simp [fmhaKvTiles]

/-- A coordinate produced by the Individual tile scheduler. -/
structure FmhaBlockCoord where
  qBlock : Nat
  vBlock : Nat
  head : Nat
  batch : Nat
  deriving DecidableEq, Repr

/-- The Individual scheduler's `get_block_coord`, with `(x,y,z)` as the
three `BlockIdx` components. The Q axis is reversed: `grid.y - 1 - y`. -/
def fmhaIndividualCoord (qBlocks _vBlocks heads z y x : Nat) : FmhaBlockCoord :=
  { qBlock := qBlocks - 1 - y
    vBlock := x
    head := z % heads
    batch := z / heads }

theorem fmhaIndividualCoord_head_lt (qBlocks vBlocks heads z y x : Nat)
    (hh : 0 < heads) :
    (fmhaIndividualCoord qBlocks vBlocks heads z y x).head < heads := by
  simp [fmhaIndividualCoord, Nat.mod_lt _ hh]

theorem fmhaIndividualCoord_batch_lt (qBlocks vBlocks heads batchCount z y x : Nat)
    (hh : 0 < heads) (hz : z < batchCount * heads) :
    (fmhaIndividualCoord qBlocks vBlocks heads z y x).batch < batchCount := by
  unfold fmhaIndividualCoord
  rw [Nat.div_lt_iff_lt_mul hh]
  exact hz

theorem fmhaIndividualCoord_q_lt (qBlocks vBlocks heads z y x : Nat)
    (hy : y < qBlocks) :
    (fmhaIndividualCoord qBlocks vBlocks heads z y x).qBlock < qBlocks := by
  dsimp [fmhaIndividualCoord]
  omega

/-- The scheduler's merged `z` axis splits into batch and head. -/
theorem fmhaIndividualCoord_batch_head (qBlocks vBlocks heads z y x : Nat) :
    (fmhaIndividualCoord qBlocks vBlocks heads z y x).batch * heads +
        (fmhaIndividualCoord qBlocks vBlocks heads z y x).head = z := by
  unfold fmhaIndividualCoord
  rw [Nat.mul_comm]
  exact Nat.div_add_mod z heads

/-- The Individual scheduler coordinate is in range for every valid block id. -/
theorem fmhaIndividualCoord_bounds (qBlocks vBlocks heads batchCount z y x : Nat)
    (hh : 0 < heads) (hx : x < vBlocks) (hy : y < qBlocks)
    (hz : z < batchCount * heads) :
    let c := fmhaIndividualCoord qBlocks vBlocks heads z y x
    c.vBlock < vBlocks ∧ c.qBlock < qBlocks ∧ c.head < heads ∧
      c.batch < batchCount := by
  dsimp only
  exact ⟨hx, fmhaIndividualCoord_q_lt qBlocks vBlocks heads z y x hy,
    fmhaIndividualCoord_head_lt qBlocks vBlocks heads z y x hh,
    fmhaIndividualCoord_batch_lt qBlocks vBlocks heads batchCount z y x hh hz⟩

end IntelGpu
