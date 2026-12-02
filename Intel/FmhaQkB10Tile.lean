-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaQkTile

@[expose] public section

/-!
# The QK^T B window tiling

The base-10 BF16 B tile is covered by the `r18:4` load (PC 1023) and the
`r10:8` load (PC 1024). After both, every depth `k < 16` and column
`n < 8` reads a memory tile: the `r10:8` tile while `n + k/8 < 8`, and
the `r18:4` tile at the boundary `n + k/8 = 8`.
-/

namespace IntelGpu

theorem load1023_lane_active (i : Nat) (hi : i < 32) :
    load1023.exec.elementActive i = true := by
  unfold load1023 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

set_option maxHeartbeats 4000000 in
/-- The `r10:8` load covers the interior of the B tile. -/
theorem qkB10_tiled_low (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 : TlaState × TlaMem) (a1 a2 : TlaAddr)
    (h1 : tlaBlock2dLoadW? st mem bti ⟨18, 4⟩ load1023 = some p1)
    (hp1 : parseTlaAddr load1023.addr = some a1)
    (h2 : tlaBlock2dLoadW? p1.1 mem bti ⟨10, 8⟩ qkLoad1024 = some p2)
    (hp2 : parseTlaAddr qkLoad1024.addr = some a2)
    (k n : Nat) (hk : k < 16) (hn : n < 8) (hc : n + k / 8 < 8) :
    readTileB (flat p2.1.regs) 10 0 k n =
      mem.loadTile (a2.effAddr p1.1 bti) (bLane n k) := by
  have s1 := loadStep_regs st mem bti ⟨18, 4⟩ load1023 p1 a1 h1 hp1
  have s2 := loadStep_regs p1.1 mem bti ⟨10, 8⟩ qkLoad1024 p2 a2 h2 hp2
  unfold readTileB flat
  simp only [Nat.zero_add]
  rw [s2, s1]
  have hidx : (⟨10, 8⟩ : TlaWindow).index (10 + n + k / 8) (k % 8) = some (bLane n k) := by
    unfold TlaWindow.index bLane
    simp only [show (⟨10, 8⟩ : TlaWindow).base = 10 from rfl,
      show (⟨10, 8⟩ : TlaWindow).count = 8 from rfl]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  rw [writeWindow_active _ ⟨10, 8⟩ _ _ _ _ _ hidx]
  exact qkLoad1024_active n k hn hk hc

set_option maxHeartbeats 4000000 in
/-- The `r18:4` load covers the boundary `n + k/8 = 8`. -/
theorem qkB10_tiled_high (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 : TlaState × TlaMem) (a1 a2 : TlaAddr)
    (h1 : tlaBlock2dLoadW? st mem bti ⟨18, 4⟩ load1023 = some p1)
    (hp1 : parseTlaAddr load1023.addr = some a1)
    (h2 : tlaBlock2dLoadW? p1.1 mem bti ⟨10, 8⟩ qkLoad1024 = some p2)
    (hp2 : parseTlaAddr qkLoad1024.addr = some a2)
    (k n : Nat) (hk : k < 16) (hn : n < 8) (hc : n + k / 8 = 8) :
    readTileB (flat p2.1.regs) 10 0 k n =
      mem.loadTile (a1.effAddr st bti) (k % 8) := by
  have s1 := loadStep_regs st mem bti ⟨18, 4⟩ load1023 p1 a1 h1 hp1
  have s2 := loadStep_regs p1.1 mem bti ⟨10, 8⟩ qkLoad1024 p2 a2 h2 hp2
  unfold readTileB flat
  simp only [Nat.zero_add]
  rw [s2, s1]
  rw [show 10 + n + k / 8 = 18 by omega]
  rw [writeWindow_out_n _ 10 8 _ _ _ _ (by omega)]
  have hidx : (⟨18, 4⟩ : TlaWindow).index 18 (k % 8) = some (k % 8) := by
    unfold TlaWindow.index
    simp only [show (⟨18, 4⟩ : TlaWindow).base = 18 from rfl,
      show (⟨18, 4⟩ : TlaWindow).count = 4 from rfl]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  rw [writeWindow_active _ ⟨18, 4⟩ _ _ _ _ _ hidx]
  exact load1023_lane_active (k % 8) (by omega)

end IntelGpu
