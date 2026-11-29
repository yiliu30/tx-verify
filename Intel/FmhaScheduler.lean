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

/-- Ceiling division for the persistent scheduler. -/
def fmhaCeilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- The KV tile count used by the persistent scheduler. -/
def fmhaLocalKBlocks (seqKv tileK : Nat) : Nat := fmhaCeilDiv seqKv tileK

/-- KV blocks assigned to each workgroup. -/
def fmhaBlocksPerWg (localK numBatchHeads gridZ : Nat) : Nat :=
  fmhaCeilDiv (localK * numBatchHeads) gridZ

/-- First batch-head index handled by a persistent workgroup. -/
def fmhaStartBatchHead (wg blocksPerWg localK : Nat) : Nat :=
  wg * blocksPerWg / localK

/-- A persistent scheduler coordinate. -/
structure FmhaPersistentCoord where
  qBlock : Nat
  vBlock : Nat
  head : Nat
  batch : Nat
  deriving DecidableEq, Repr

/-- Split a batch-head id into head and batch. -/
def fmhaPersistentCoord (qBlock vBlock heads batchHead : Nat) : FmhaPersistentCoord :=
  { qBlock := qBlock
    vBlock := vBlock
    head := batchHead % heads
    batch := batchHead / heads }

theorem fmhaPersistentCoord_head_lt (qBlock vBlock heads batchHead : Nat)
    (hh : 0 < heads) :
    (fmhaPersistentCoord qBlock vBlock heads batchHead).head < heads := by
  simp [fmhaPersistentCoord, Nat.mod_lt _ hh]

theorem fmhaPersistentCoord_batch_lt (qBlock vBlock heads batchCount batchHead : Nat)
    (hh : 0 < heads) (hb : batchHead < batchCount * heads) :
    (fmhaPersistentCoord qBlock vBlock heads batchHead).batch < batchCount := by
  unfold fmhaPersistentCoord
  rw [Nat.div_lt_iff_lt_mul hh]
  exact hb

theorem fmhaPersistentCoord_batch_head (qBlock vBlock heads batchHead : Nat) :
    (fmhaPersistentCoord qBlock vBlock heads batchHead).batch * heads +
        (fmhaPersistentCoord qBlock vBlock heads batchHead).head = batchHead := by
  unfold fmhaPersistentCoord
  rw [Nat.mul_comm]
  exact Nat.div_add_mod batchHead heads

/-- A half-open KV tile interval emitted by one mainloop call. -/
structure FmhaKvSlice where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- One step of the persistent scheduler's K-range/budget update. -/
def fmhaKvSlice (computed budget localK : Nat) : FmhaKvSlice × Nat :=
  if localK - computed ≤ budget then
    (⟨computed, localK⟩, budget - (localK - computed))
  else
    (⟨computed, computed + budget⟩, 0)

/-- A KV slice stays ordered and within the local K range; it either finishes
the batch head or exhausts the workgroup budget. -/
theorem fmhaKvSlice_bounds (computed budget localK : Nat)
    (hc : computed ≤ localK) :
    let r := fmhaKvSlice computed budget localK
    r.1.start ≤ r.1.stop ∧ r.1.stop ≤ localK ∧ (r.1.stop = localK ∨ r.2 = 0) := by
  unfold fmhaKvSlice
  split
  · rename_i hle
    simp only
    exact ⟨hc, Nat.le_refl _, Or.inl trivial⟩
  · rename_i hnot
    have hlt : budget < localK - computed := Nat.lt_of_not_ge hnot
    simp only
    exact ⟨by omega, by omega, Or.inr trivial⟩

/-- The first KV block of a persistent workgroup: the remainder after
assigning whole local-K spans to earlier batch heads. -/
def fmhaNumComputedBlocks (wg blocksPerWg localK : Nat) : Nat :=
  wg * blocksPerWg % localK

theorem fmhaNumComputedBlocks_eq_sub (wg blocksPerWg localK : Nat) :
    fmhaNumComputedBlocks wg blocksPerWg localK =
      wg * blocksPerWg - fmhaStartBatchHead wg blocksPerWg localK * localK := by
  unfold fmhaNumComputedBlocks fmhaStartBatchHead
  have h := Nat.div_add_mod (wg * blocksPerWg) localK
  calc
    wg * blocksPerWg % localK =
        (localK * (wg * blocksPerWg / localK) + wg * blocksPerWg % localK) -
          (wg * blocksPerWg / localK) * localK := by
      rw [Nat.mul_comm localK (wg * blocksPerWg / localK),
        Nat.add_sub_cancel_left]
    _ = wg * blocksPerWg - (wg * blocksPerWg / localK) * localK := by rw [h]

theorem fmhaNumComputedBlocks_lt (wg blocksPerWg localK : Nat) (hL : 0 < localK) :
    fmhaNumComputedBlocks wg blocksPerWg localK < localK := by
  unfold fmhaNumComputedBlocks
  exact Nat.mod_lt _ hL

theorem fmhaNumComputedBlocks_slice_bounds (wg blocksPerWg localK : Nat)
    (hL : 0 < localK) :
    let c := fmhaNumComputedBlocks wg blocksPerWg localK
    let r := fmhaKvSlice c blocksPerWg localK
    r.1.start ≤ r.1.stop ∧ r.1.stop ≤ localK ∧
      (r.1.stop = localK ∨ r.2 = 0) :=
  fmhaKvSlice_bounds _ _ _ (Nat.le_of_lt (fmhaNumComputedBlocks_lt _ _ _ hL))

end IntelGpu
