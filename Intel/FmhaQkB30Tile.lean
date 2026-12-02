-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaQkB22Tile

@[expose] public section

/-!
# The base-30 B tile for the eight-deep read

The eight-register QK loads fill eight columns of eight depths. For the
eight-deep BF16 B read (`k < 8`) the base-30 tile is therefore covered by
the single `r30:8` load (PC 1026); the coverage gap recorded at stage 548
concerns only the sixteen-deep flat read (`k ≥ 8`).
-/

namespace IntelGpu

/-- The eight-deep read stays inside an eight-register B window. -/
theorem qkB30_low_lane (k n : Nat) (hk : k < 8) (hn : n < 8) :
    n + k / 8 < 8 := by
  omega

set_option maxHeartbeats 4000000 in
/-- The `r30:8` load covers the base-30 B tile for the eight-deep read. -/
theorem qkB30_tiled_8 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h : tlaBlock2dLoadW? st mem bti ⟨30, 8⟩ load1026 = some p)
    (hp : parseTlaAddr load1026.addr = some a)
    (k n : Nat) (hk : k < 8) (hn : n < 8) :
    readTileB (flat p.1.regs) 30 0 k n =
      mem.loadTile (a.effAddr st bti) (bLane n k) := by
  have s := loadStep_regs st mem bti ⟨30, 8⟩ load1026 p a h hp
  unfold readTileB flat
  simp only [Nat.zero_add]
  rw [s]
  have hidx : (⟨30, 8⟩ : TlaWindow).index (30 + n + k / 8) (k % 8) = some (bLane n k) := by
    unfold TlaWindow.index bLane
    simp only [show (⟨30, 8⟩ : TlaWindow).base = 30 from rfl,
      show (⟨30, 8⟩ : TlaWindow).count = 8 from rfl]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  rw [writeWindow_active _ ⟨30, 8⟩ _ _ _ _ _ hidx]
  exact load1026_active n k hn (by omega) (qkB30_low_lane k n hk hn)

end IntelGpu
