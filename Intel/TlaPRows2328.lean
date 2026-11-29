-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRow19

@[expose] public section

/-!
# The row-23, row-26 and row-28 double-add chains

Twenty-four more depth-2 A-window words, all with the row-19 shape (two
half-up adds and one move):

* `r23` words 8-15: add 1345 (`r37 <- r21`), add 1386 (`r36 <- r36`),
  move 1398 (`r23 <- r36`); the value is two half-ups of the incoming `r21`
  window (`row23_hi`).
* `r26` words 0-7: add 1339 (`r41 <- r39`), add 1383 (`r42 <- r42`),
  move 1392 (`r26 <- r42`); two half-ups of the incoming `r40` window
  (`row26_lo`).
* `r28` words 0-7: the same adds, but the move 1393 reads `r40` at lane
  `16 + l`, which lands in the `r42` half; the value form is the same
  (`row28_lo`).

`rows2328_depth` confirms the twenty-four words are exactly the depth-2
entries of those rows.
-/

namespace IntelGpu

/-- Row 23 lanes 8-15: add 1345, add 1386, move 1398. -/
def row23Final (rf : RegFile) : RegFile :=
  pMoveReg (pAddStep (pAddStep rf 37 21) 36 36) ⟨23, 36⟩

theorem row23_hi (rf : RegFile) (l : Nat) (h8 : 8 ≤ l) (h16 : l < 16) :
    gWordAt (row23Final rf) (23 * 16 + l) =
      ((rf 21 (l - 8) + 0x8000) + 0x8000) >>> 16 := by
  have hmov : gWordAt (row23Final rf) (23 * 16 + l) =
      gWordAt (pAddStep (pAddStep rf 37 21) 36 36) (36 * 16 + 1 + 2 * l) :=
    gWordAt_pMoveReg_dst _ ⟨23, 36⟩ l (by omega)
  rw [hmov]
  have hw : gWordAt (pAddStep (pAddStep rf 37 21) 36 36) (36 * 16 + 1 + 2 * l) =
      wordAt (pAddStep (pAddStep rf 37 21) 36 36) 37 (1 + 2 * l - 16) := by
    unfold gWordAt
    rw [show (36 * 16 + 1 + 2 * l) / 16 = 37 by omega,
        show (36 * 16 + 1 + 2 * l) % 16 = 1 + 2 * l - 16 by omega]
  rw [hw]
  have hodd : wordAt (pAddStep (pAddStep rf 37 21) 36 36) 37 (1 + 2 * l - 16) =
      pAddStep (pAddStep rf 37 21) 36 36 37 (l - 8) >>> 16 := by
    rw [show 1 + 2 * l - 16 = 2 * (l - 8) + 1 by omega]
    exact wordAt_odd _ 37 (l - 8)
  rw [hodd]
  have hA2 : pAddStep (pAddStep rf 37 21) 36 36 37 (l - 8) =
      (pAddStep rf 37 21) 37 (l - 8) + 0x8000 := by
    have h := pAddStep_value (pAddStep rf 37 21) 36 36 (8 + (l - 8)) (by omega)
    rw [show 36 + (8 + (l - 8)) / 8 = 37 by omega,
        show (8 + (l - 8)) % 8 = l - 8 by omega] at h
    exact h
  rw [hA2]
  have hA1' : (pAddStep rf 37 21) 37 (l - 8) = rf 21 (l - 8) + 0x8000 := by
    have h := pAddStep_value rf 37 21 (l - 8) (by omega)
    rw [show 37 + (l - 8) / 8 = 37 by omega, show (l - 8) % 8 = l - 8 by omega,
        show 21 + (l - 8) / 8 = 21 by omega] at h
    exact h
  rw [hA1']

/-- Rows 26 and 28 lanes 0-7: add 1339, add 1383 in place on r42. -/
def row2628Mid (rf : RegFile) : RegFile := pAddStep (pAddStep rf 41 39) 42 42

theorem row26_lo (rf : RegFile) (l : Nat) (hl : l < 8) :
    gWordAt (pMoveReg (row2628Mid rf) ⟨26, 42⟩) (26 * 16 + l) =
      ((rf 40 l + 0x8000) + 0x8000) >>> 16 := by
  have hmov : gWordAt (pMoveReg (row2628Mid rf) ⟨26, 42⟩) (26 * 16 + l) =
      gWordAt (row2628Mid rf) (42 * 16 + 1 + 2 * l) :=
    gWordAt_pMoveReg_dst _ ⟨26, 42⟩ l (by omega)
  rw [hmov]
  have hw : gWordAt (row2628Mid rf) (42 * 16 + 1 + 2 * l) =
      wordAt (row2628Mid rf) 42 (1 + 2 * l) := by
    unfold gWordAt
    rw [show (42 * 16 + 1 + 2 * l) / 16 = 42 by omega,
        show (42 * 16 + 1 + 2 * l) % 16 = 1 + 2 * l by omega]
  rw [hw]
  have hodd : wordAt (row2628Mid rf) 42 (1 + 2 * l) =
      row2628Mid rf 42 l >>> 16 := by
    rw [show 1 + 2 * l = 2 * l + 1 by omega]
    exact wordAt_odd _ 42 l
  rw [hodd]
  have hA2 : row2628Mid rf 42 l = (pAddStep rf 41 39) 42 l + 0x8000 := by
    have h := pAddStep_value (pAddStep rf 41 39) 42 42 l (by omega)
    rw [show 42 + l / 8 = 42 by omega, show l % 8 = l by omega] at h
    exact h
  rw [hA2]
  have hA1' : (pAddStep rf 41 39) 42 l = rf 40 l + 0x8000 := by
    have h := pAddStep_value rf 41 39 (8 + l) (by omega)
    rw [show 41 + (8 + l) / 8 = 42 by omega, show (8 + l) % 8 = l by omega,
        show 39 + (8 + l) / 8 = 40 by omega] at h
    exact h
  rw [hA1']

theorem row28_lo (rf : RegFile) (l : Nat) (hl : l < 8) :
    gWordAt (pMoveReg (row2628Mid rf) ⟨27, 40⟩) (28 * 16 + l) =
      ((rf 40 l + 0x8000) + 0x8000) >>> 16 := by
  have hmov : gWordAt (pMoveReg (row2628Mid rf) ⟨27, 40⟩) (28 * 16 + l) =
      gWordAt (row2628Mid rf) (40 * 16 + 1 + 2 * (16 + l)) := by
    have h := gWordAt_pMoveReg_dst (row2628Mid rf) ⟨27, 40⟩ (16 + l) (by omega)
    simpa [show 27 * 16 + (16 + l) = 28 * 16 + l by omega] using h
  rw [hmov]
  have hw : gWordAt (row2628Mid rf) (40 * 16 + 1 + 2 * (16 + l)) =
      wordAt (row2628Mid rf) 42 (1 + 2 * l) := by
    unfold gWordAt
    rw [show (40 * 16 + 1 + 2 * (16 + l)) / 16 = 42 by omega,
        show (40 * 16 + 1 + 2 * (16 + l)) % 16 = 1 + 2 * l by omega]
  rw [hw]
  have hodd : wordAt (row2628Mid rf) 42 (1 + 2 * l) =
      row2628Mid rf 42 l >>> 16 := by
    rw [show 1 + 2 * l = 2 * l + 1 by omega]
    exact wordAt_odd _ 42 l
  rw [hodd]
  have hA2 : row2628Mid rf 42 l = (pAddStep rf 41 39) 42 l + 0x8000 := by
    have h := pAddStep_value (pAddStep rf 41 39) 42 42 l (by omega)
    rw [show 42 + l / 8 = 42 by omega, show l % 8 = l by omega] at h
    exact h
  rw [hA2]
  have hA1' : (pAddStep rf 41 39) 42 l = rf 40 l + 0x8000 := by
    have h := pAddStep_value rf 41 39 (8 + l) (by omega)
    rw [show 41 + (8 + l) / 8 = 42 by omega, show (8 + l) % 8 = l by omega,
        show 39 + (8 + l) / 8 = 40 by omega] at h
    exact h
  rw [hA1']
set_option maxRecDepth 1000000 in
/-- The row-23, row-26 and row-28 words are exactly their depth-2 entries. -/
theorem rows2328_depth :
    ((List.range 8).all (fun j => addDepth (9 * 16 + 8 + j) == 2)) = true ∧
    ((List.range 8).all (fun j => addDepth (12 * 16 + j) == 2)) = true ∧
    ((List.range 8).all (fun j => addDepth (14 * 16 + j) == 2)) = true := by
  decide

/-- The twenty-four words of this stage. -/
theorem rows2328_value (rf : RegFile) :
    (∀ l, 8 ≤ l → l < 16 →
      gWordAt (row23Final rf) (23 * 16 + l) =
        ((rf 21 (l - 8) + 0x8000) + 0x8000) >>> 16) ∧
    (∀ l, l < 8 →
      gWordAt (pMoveReg (row2628Mid rf) ⟨26, 42⟩) (26 * 16 + l) =
        ((rf 40 l + 0x8000) + 0x8000) >>> 16) ∧
    (∀ l, l < 8 →
      gWordAt (pMoveReg (row2628Mid rf) ⟨27, 40⟩) (28 * 16 + l) =
        ((rf 40 l + 0x8000) + 0x8000) >>> 16) :=
  ⟨row23_hi rf, row26_lo rf, row28_lo rf⟩

end IntelGpu
