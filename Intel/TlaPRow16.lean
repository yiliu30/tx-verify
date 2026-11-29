-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRows2328

@[expose] public section

/-!
# The row-16 double-add chains

The eight depth-2 A-window words of `r16` come from a two-move chain:

add 1352 (`r31 <- r12`), add 1353 (`r33 <- r17`), add 1384 (`r32 <- r32`),
move 1394 (`r14 <- r30`), move 1399 (`r15 <- r12`).

The outer move takes the high half of the inner move's dword pair, so the
second source word determines the value. Lanes 8-11 read the incoming `r13`
window at `2w-15` (`row16_lo11`); lanes 12-15 read the incoming `r17` window
at `2w-23` (`row16_hi15`). Both are two half-ups, as in the other depth-2
rows.

`row16_depth` confirms the eight words are exactly the row-16 depth-2
entries.
-/

namespace IntelGpu

def row16Mid (rf : RegFile) : RegFile :=
  pAddStep (pAddStep rf 31 12) 33 17

def row16Final (rf : RegFile) : RegFile :=
  pMoveReg (pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩) ⟨15, 12⟩

theorem row16_lo11 (rf : RegFile) (w : Nat) (h8 : 8 ≤ w) (h12 : w < 12) :
    gWordAt (row16Final rf) (16 * 16 + w) =
      ((rf 13 (2 * w - 15) + 0x8000) + 0x8000) >>> 16 := by
  dsimp only [row16Final]
  -- step 1: outer move 1399
  have hm1 : gWordAt (pMoveReg (pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩) ⟨15, 12⟩)
        (16 * 16 + w) =
      gWordAt (pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩)
        (12 * 16 + 1 + 2 * (16 + w)) := by
    have h := gWordAt_pMoveReg_dst
      (pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩) ⟨15, 12⟩ (16 + w) (by omega)
    simpa [show 15 * 16 + (16 + w) = 16 * 16 + w by omega] using h
  rw [hm1]
  -- step 2: word (15, 2w-15) of the inner state
  have hw : gWordAt (pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩)
        (12 * 16 + 1 + 2 * (16 + w)) =
      pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩ 15 (w - 8) >>> 16 := by
    unfold gWordAt
    rw [show (12 * 16 + 1 + 2 * (16 + w)) / 16 = 15 by omega,
        show (12 * 16 + 1 + 2 * (16 + w)) % 16 = 2 * (w - 8) + 1 by omega]
    exact wordAt_odd _ 15 (w - 8)
  rw [hw]
  -- step 3: unpack the inner move's dword at lane w
  have hinner : pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩ 15 (w - 8) =
      (gWordAt (pAddStep (row16Mid rf) 32 32) (30 * 16 + 4 * w + 1) &&& 0xFFFF) |||
        ((gWordAt (pAddStep (row16Mid rf) 32 32) (30 * 16 + 4 * w + 3) &&& 0xFFFF) <<< 16) := by
    unfold pMoveReg
    have hcond : 14 ≤ 15 ∧ 15 < 14 + 2 ∧ w - 8 < 8 := by omega
    rw [if_pos hcond]
    dsimp only
    rw [show (15 - 14) * 8 + (w - 8) = w by omega]
  rw [hinner]
  -- step 4: high half is the second source word
  rw [or_shift_ushr16, gWordAt_land]
  -- step 5: word (32, 4w-29) is an odd word of r32
  have hw2 : gWordAt (pAddStep (row16Mid rf) 32 32) (30 * 16 + 4 * w + 3) =
      pAddStep (row16Mid rf) 32 32 32 (2 * w - 15) >>> 16 := by
    unfold gWordAt
    rw [show (30 * 16 + 4 * w + 3) / 16 = 32 by omega,
        show (30 * 16 + 4 * w + 3) % 16 = 2 * (2 * w - 15) + 1 by omega]
    exact wordAt_odd _ 32 (2 * w - 15)
  rw [hw2]
  -- step 6: add 1384 reads r32
  have hA2 : pAddStep (row16Mid rf) 32 32 32 (2 * w - 15) =
      row16Mid rf 32 (2 * w - 15) + 0x8000 := by
    have h := pAddStep_value (row16Mid rf) 32 32 (2 * w - 15) (by omega)
    rw [show 32 + (2 * w - 15) / 8 = 32 by omega,
        show (2 * w - 15) % 8 = 2 * w - 15 by omega] at h
    exact h
  rw [hA2]
  -- step 7: add 1352 writes r31..32, its lane 8+(2w-15) reads r13
  have hframe : row16Mid rf 32 (2 * w - 15) = (pAddStep rf 31 12) 32 (2 * w - 15) := rfl
  rw [hframe]
  have hA1' : (pAddStep rf 31 12) 32 (2 * w - 15) = rf 13 (2 * w - 15) + 0x8000 := by
    have h := pAddStep_value rf 31 12 (8 + (2 * w - 15)) (by omega)
    rw [show 31 + (8 + (2 * w - 15)) / 8 = 32 by omega,
        show (8 + (2 * w - 15)) % 8 = 2 * w - 15 by omega,
        show 12 + (8 + (2 * w - 15)) / 8 = 13 by omega] at h
    exact h
  rw [hA1']

theorem row16_hi15 (rf : RegFile) (w : Nat) (h12 : 12 ≤ w) (h16 : w < 16) :
    gWordAt (row16Final rf) (16 * 16 + w) =
      ((rf 17 (2 * w - 23) + 0x8000) + 0x8000) >>> 16 := by
  dsimp only [row16Final]
  have hm1 : gWordAt (pMoveReg (pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩) ⟨15, 12⟩)
        (16 * 16 + w) =
      gWordAt (pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩)
        (12 * 16 + 1 + 2 * (16 + w)) := by
    have h := gWordAt_pMoveReg_dst
      (pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩) ⟨15, 12⟩ (16 + w) (by omega)
    simpa [show 15 * 16 + (16 + w) = 16 * 16 + w by omega] using h
  rw [hm1]
  have hw : gWordAt (pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩)
        (12 * 16 + 1 + 2 * (16 + w)) =
      pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩ 15 (w - 8) >>> 16 := by
    unfold gWordAt
    rw [show (12 * 16 + 1 + 2 * (16 + w)) / 16 = 15 by omega,
        show (12 * 16 + 1 + 2 * (16 + w)) % 16 = 2 * (w - 8) + 1 by omega]
    exact wordAt_odd _ 15 (w - 8)
  rw [hw]
  have hinner : pMoveReg (pAddStep (row16Mid rf) 32 32) ⟨14, 30⟩ 15 (w - 8) =
      (gWordAt (pAddStep (row16Mid rf) 32 32) (30 * 16 + 4 * w + 1) &&& 0xFFFF) |||
        ((gWordAt (pAddStep (row16Mid rf) 32 32) (30 * 16 + 4 * w + 3) &&& 0xFFFF) <<< 16) := by
    unfold pMoveReg
    have hcond : 14 ≤ 15 ∧ 15 < 14 + 2 ∧ w - 8 < 8 := by omega
    rw [if_pos hcond]
    dsimp only
    rw [show (15 - 14) * 8 + (w - 8) = w by omega]
  rw [hinner, or_shift_ushr16, gWordAt_land]
  have hw2 : gWordAt (pAddStep (row16Mid rf) 32 32) (30 * 16 + 4 * w + 3) =
      pAddStep (row16Mid rf) 32 32 33 (2 * w - 23) >>> 16 := by
    unfold gWordAt
    rw [show (30 * 16 + 4 * w + 3) / 16 = 33 by omega,
        show (30 * 16 + 4 * w + 3) % 16 = 2 * (2 * w - 23) + 1 by omega]
    exact wordAt_odd _ 33 (2 * w - 23)
  rw [hw2]
  have hA2 : pAddStep (row16Mid rf) 32 32 33 (2 * w - 23) =
      row16Mid rf 33 (2 * w - 23) + 0x8000 := by
    have h := pAddStep_value (row16Mid rf) 32 32 (8 + (2 * w - 23)) (by omega)
    rw [show 32 + (8 + (2 * w - 23)) / 8 = 33 by omega,
        show (8 + (2 * w - 23)) % 8 = 2 * w - 23 by omega] at h
    exact h
  rw [hA2]
  have hA1' : row16Mid rf 33 (2 * w - 23) = rf 17 (2 * w - 23) + 0x8000 := by
    show pAddStep (pAddStep rf 31 12) 33 17 33 (2 * w - 23) = rf 17 (2 * w - 23) + 0x8000
    have h := pAddStep_value (pAddStep rf 31 12) 33 17 (2 * w - 23) (by omega)
    rw [show 33 + (2 * w - 23) / 8 = 33 by omega,
        show (2 * w - 23) % 8 = 2 * w - 23 by omega,
        show 17 + (2 * w - 23) / 8 = 17 by omega] at h
    rw [h]
    have hfr : (pAddStep rf 31 12) 17 (2 * w - 23) = rf 17 (2 * w - 23) := by
      unfold pAddStep
      have hnot : ¬ (31 ≤ 17 ∧ 17 < 31 + 2 ∧ 2 * w - 23 < 8) := by omega
      simp [hnot]
    rw [hfr]
  rw [hA1']
/-- The eight row-16 words, in both halves. -/
theorem row16_value (rf : RegFile) :
    (∀ w, 8 ≤ w → w < 12 →
      gWordAt (row16Final rf) (16 * 16 + w) =
        ((rf 13 (2 * w - 15) + 0x8000) + 0x8000) >>> 16) ∧
    (∀ w, 12 ≤ w → w < 16 →
      gWordAt (row16Final rf) (16 * 16 + w) =
        ((rf 17 (2 * w - 23) + 0x8000) + 0x8000) >>> 16) :=
  ⟨row16_lo11 rf, row16_hi15 rf⟩

set_option maxRecDepth 1000000 in
/-- The row-16 A-window words are exactly the depth-2 entries of that row. -/
theorem row16_depth : (List.range 8).all (fun j => addDepth (2 * 16 + 8 + j) == 2) = true := by
  decide

end IntelGpu
