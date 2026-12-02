-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaQkB10Tile

@[expose] public section

/-!
# The base-22 B tile and the base-30 gap

The base-22 BF16 B tile is covered by the `r30:8` load (PC 1026) and the
`r22:8` load (PC 1027): the `r22:8` tile while `n + k/8 < 8` and the
`r30:8` tile at the boundary `n + k/8 = 8`.

The base-30 tile, by contrast, is only covered for `n + k/8 < 8` by the
`r30:8` load; its boundary register `r38` lies outside every recorded QK
load window, which is recorded as an explicit coverage gap.
-/

namespace IntelGpu

def load1026 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d32t.a64", ⟨64, 0, true⟩, "r30:8", "[r20:1]"⟩

def load1027 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d32t.a64", ⟨64, 0, true⟩, "r22:8", "[r21:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1026 :
    (fmhaParsedAt 1026).bind parseTlaBlock2dPlain = some load1026 := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLoad1027 :
    (fmhaParsedAt 1027).bind parseTlaBlock2dPlain = some load1027 := by
  decide

theorem load1026_active (n k : Nat) (hn : n < 8) (hk : k < 16)
    (hc : n + k / 8 < 8) :
    load1026.exec.elementActive (bLane n k) = true := by
  unfold load1026 bLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1027_active (n k : Nat) (hn : n < 8) (hk : k < 16)
    (hc : n + k / 8 < 8) :
    load1027.exec.elementActive (bLane n k) = true := by
  unfold load1027 bLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1026_lane_active (i : Nat) (hi : i < 64) :
    load1026.exec.elementActive i = true := by
  unfold load1026 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

set_option maxHeartbeats 4000000 in
/-- The `r22:8` load covers the interior of the base-22 B tile. -/
theorem qkB22_tiled_low (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 : TlaState × TlaMem) (a1 a2 : TlaAddr)
    (h1 : tlaBlock2dLoadW? st mem bti ⟨30, 8⟩ load1026 = some p1)
    (hp1 : parseTlaAddr load1026.addr = some a1)
    (h2 : tlaBlock2dLoadW? p1.1 mem bti ⟨22, 8⟩ load1027 = some p2)
    (hp2 : parseTlaAddr load1027.addr = some a2)
    (k n : Nat) (hk : k < 16) (hn : n < 8) (hc : n + k / 8 < 8) :
    readTileB (flat p2.1.regs) 22 0 k n =
      mem.loadTile (a2.effAddr p1.1 bti) (bLane n k) := by
  have s1 := loadStep_regs st mem bti ⟨30, 8⟩ load1026 p1 a1 h1 hp1
  have s2 := loadStep_regs p1.1 mem bti ⟨22, 8⟩ load1027 p2 a2 h2 hp2
  unfold readTileB flat
  simp only [Nat.zero_add]
  rw [s2, s1]
  have hidx : (⟨22, 8⟩ : TlaWindow).index (22 + n + k / 8) (k % 8) = some (bLane n k) := by
    unfold TlaWindow.index bLane
    simp only [show (⟨22, 8⟩ : TlaWindow).base = 22 from rfl,
      show (⟨22, 8⟩ : TlaWindow).count = 8 from rfl]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  rw [writeWindow_active _ ⟨22, 8⟩ _ _ _ _ _ hidx]
  exact load1027_active n k hn hk hc

set_option maxHeartbeats 4000000 in
/-- The `r30:8` load covers the boundary `n + k/8 = 8`. -/
theorem qkB22_tiled_high (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 : TlaState × TlaMem) (a1 a2 : TlaAddr)
    (h1 : tlaBlock2dLoadW? st mem bti ⟨30, 8⟩ load1026 = some p1)
    (hp1 : parseTlaAddr load1026.addr = some a1)
    (h2 : tlaBlock2dLoadW? p1.1 mem bti ⟨22, 8⟩ load1027 = some p2)
    (hp2 : parseTlaAddr load1027.addr = some a2)
    (k n : Nat) (hk : k < 16) (hn : n < 8) (hc : n + k / 8 = 8) :
    readTileB (flat p2.1.regs) 22 0 k n =
      mem.loadTile (a1.effAddr st bti) (k % 8) := by
  have s1 := loadStep_regs st mem bti ⟨30, 8⟩ load1026 p1 a1 h1 hp1
  have s2 := loadStep_regs p1.1 mem bti ⟨22, 8⟩ load1027 p2 a2 h2 hp2
  unfold readTileB flat
  simp only [Nat.zero_add]
  rw [s2, s1]
  rw [show 22 + n + k / 8 = 30 by omega]
  rw [writeWindow_out_n _ 22 8 _ _ _ _ (by omega)]
  have hidx : (⟨30, 8⟩ : TlaWindow).index 30 (k % 8) = some (k % 8) := by
    unfold TlaWindow.index
    simp only [show (⟨30, 8⟩ : TlaWindow).base = 30 from rfl,
      show (⟨30, 8⟩ : TlaWindow).count = 8 from rfl]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  rw [writeWindow_active _ ⟨30, 8⟩ _ _ _ _ _ hidx]
  exact load1026_lane_active (k % 8) (by omega)

/-- The distinct register windows of the recorded QK^T reloads. -/
def qkLoadWindows : List (Nat × Nat) :=
  [(22, 4), (10, 4), (14, 4), (18, 4), (10, 8), (30, 8), (22, 8)]

set_option maxRecDepth 1000000 in
/-- The boundary register `r38` of the base-30 B tile is outside every
recorded QK load window: a coverage gap. -/
theorem qkNoCover38 :
    (qkLoadWindows.all fun w => !(w.1 ≤ 38 ∧ 38 < w.1 + w.2)) = true := by
  decide

end IntelGpu
