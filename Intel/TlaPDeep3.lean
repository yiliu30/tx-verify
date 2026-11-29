-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRow29

@[expose] public section

/-!
# The depth-3 chains

The 32 depth-3 A-window words fall into four eight-lane families, each
three nested half-ups of one incoming register window:

* `r23` words 0-7: add 1352 (`r31 <- r12`), add 1382 (`r35 <- r30`),
  add 1386 (`r36 <- r36`), move 1398 (`r23 <- r36`); the value is three
  half-ups of `rf 12 w` (`row23deep`).
* `r26` words 8-15: add 1344 (`r39 <- r34`), add 1380 (`r43 <- r40`),
  add 1383 (`r42 <- r42`), move 1392 (`r26 <- r42`); three half-ups of
  `rf 35 (w-8)` (`row26deep`).
* `r28` words 8-15: the same adds; move 1393 (`r27 <- r40`) reads at lane
  `16 + w`, which lands in the same `r43` half, so the value matches
  (`row28deep`).
* `r29` words 8-15: add 1349 (`r34 <- r33`), add 1373 (`r23 <- r35`),
  add 1374 (`r22 <- r22`), move 1391 (`r29 <- r22`); three half-ups of
  `rf 34 (w-8)` (`row29deep`).

Unlike the row-29 depth-2 case, every add here reads another add's dword,
so no packed-pair carry appears.
-/

namespace IntelGpu

set_option maxRecDepth 1000000

def row23deepMid (rf : RegFile) : RegFile :=
  pAddStep (pAddStep (pAddStep rf 31 12) 35 30) 36 36

def row23deepFinal (rf : RegFile) : RegFile := pMoveReg (row23deepMid rf) ⟨23, 36⟩

theorem row23deep (rf : RegFile) (w : Nat) (hw : w < 8) :
    gWordAt (row23deepFinal rf) (23 * 16 + w) =
      (((rf 12 w + 0x8000) + 0x8000) + 0x8000) >>> 16 := by
  dsimp only [row23deepFinal]
  have hmov : gWordAt (pMoveReg (row23deepMid rf) ⟨23, 36⟩) (23 * 16 + w) =
      gWordAt (row23deepMid rf) (36 * 16 + 1 + 2 * w) :=
    gWordAt_pMoveReg_dst _ ⟨23, 36⟩ w (by omega)
  rw [hmov]
  have hodd : gWordAt (row23deepMid rf) (36 * 16 + 1 + 2 * w) =
      row23deepMid rf 36 w >>> 16 := by
    unfold gWordAt
    rw [show (36 * 16 + 1 + 2 * w) / 16 = 36 by omega,
        show (36 * 16 + 1 + 2 * w) % 16 = 2 * w + 1 by omega]
    exact wordAt_odd _ 36 w
  rw [hodd]
  have hA3 : row23deepMid rf 36 w =
      (pAddStep (pAddStep rf 31 12) 35 30) 36 w + 0x8000 := by
    show pAddStep (pAddStep (pAddStep rf 31 12) 35 30) 36 36 36 w =
      (pAddStep (pAddStep rf 31 12) 35 30) 36 w + 0x8000
    have h := pAddStep_value (pAddStep (pAddStep rf 31 12) 35 30) 36 36 w (by omega)
    rw [show 36 + w / 8 = 36 by omega, show w % 8 = w by omega] at h
    exact h
  rw [hA3]
  have hA2 : (pAddStep (pAddStep rf 31 12) 35 30) 36 w =
      (pAddStep rf 31 12) 31 w + 0x8000 := by
    have h := pAddStep_value (pAddStep rf 31 12) 35 30 (8 + w) (by omega)
    rw [show 35 + (8 + w) / 8 = 36 by omega, show (8 + w) % 8 = w by omega,
        show 30 + (8 + w) / 8 = 31 by omega] at h
    exact h
  rw [hA2]
  have hA1 : (pAddStep rf 31 12) 31 w = rf 12 w + 0x8000 := by
    have h := pAddStep_value rf 31 12 w (by omega)
    rw [show 31 + w / 8 = 31 by omega, show w % 8 = w by omega,
        show 12 + w / 8 = 12 by omega] at h
    exact h
  rw [hA1]

def row2628deepMid (rf : RegFile) : RegFile :=
  pAddStep (pAddStep (pAddStep rf 39 34) 43 40) 42 42

theorem row26deep (rf : RegFile) (w : Nat) (h8 : 8 ≤ w) (h16 : w < 16) :
    gWordAt (pMoveReg (row2628deepMid rf) ⟨26, 42⟩) (26 * 16 + w) =
      (((rf 35 (w - 8) + 0x8000) + 0x8000) + 0x8000) >>> 16 := by
  have hmov : gWordAt (pMoveReg (row2628deepMid rf) ⟨26, 42⟩) (26 * 16 + w) =
      gWordAt (row2628deepMid rf) (42 * 16 + 1 + 2 * w) :=
    gWordAt_pMoveReg_dst _ ⟨26, 42⟩ w (by omega)
  rw [hmov]
  have hodd : gWordAt (row2628deepMid rf) (42 * 16 + 1 + 2 * w) =
      row2628deepMid rf 43 (w - 8) >>> 16 := by
    unfold gWordAt
    rw [show (42 * 16 + 1 + 2 * w) / 16 = 43 by omega,
        show (42 * 16 + 1 + 2 * w) % 16 = 2 * (w - 8) + 1 by omega]
    exact wordAt_odd _ 43 (w - 8)
  rw [hodd]
  have hA3 : row2628deepMid rf 43 (w - 8) =
      (pAddStep (pAddStep rf 39 34) 43 40) 43 (w - 8) + 0x8000 := by
    show pAddStep (pAddStep (pAddStep rf 39 34) 43 40) 42 42 43 (w - 8) =
      (pAddStep (pAddStep rf 39 34) 43 40) 43 (w - 8) + 0x8000
    have h := pAddStep_value (pAddStep (pAddStep rf 39 34) 43 40) 42 42 (8 + (w - 8)) (by omega)
    rw [show 42 + (8 + (w - 8)) / 8 = 43 by omega,
        show (8 + (w - 8)) % 8 = w - 8 by omega] at h
    exact h
  rw [hA3]
  have hA2 : (pAddStep (pAddStep rf 39 34) 43 40) 43 (w - 8) =
      (pAddStep rf 39 34) 40 (w - 8) + 0x8000 := by
    have h := pAddStep_value (pAddStep rf 39 34) 43 40 (w - 8) (by omega)
    rw [show 43 + (w - 8) / 8 = 43 by omega, show (w - 8) % 8 = w - 8 by omega,
        show 40 + (w - 8) / 8 = 40 by omega] at h
    exact h
  rw [hA2]
  have hA1 : (pAddStep rf 39 34) 40 (w - 8) = rf 35 (w - 8) + 0x8000 := by
    have h := pAddStep_value rf 39 34 (8 + (w - 8)) (by omega)
    rw [show 39 + (8 + (w - 8)) / 8 = 40 by omega,
        show (8 + (w - 8)) % 8 = w - 8 by omega,
        show 34 + (8 + (w - 8)) / 8 = 35 by omega] at h
    exact h
  rw [hA1]

theorem row28deep (rf : RegFile) (w : Nat) (h8 : 8 ≤ w) (h16 : w < 16) :
    gWordAt (pMoveReg (row2628deepMid rf) ⟨27, 40⟩) (28 * 16 + w) =
      (((rf 35 (w - 8) + 0x8000) + 0x8000) + 0x8000) >>> 16 := by
  have hmov : gWordAt (pMoveReg (row2628deepMid rf) ⟨27, 40⟩) (28 * 16 + w) =
      gWordAt (row2628deepMid rf) (40 * 16 + 1 + 2 * (16 + w)) := by
    have h := gWordAt_pMoveReg_dst (row2628deepMid rf) ⟨27, 40⟩ (16 + w) (by omega)
    simpa [show 27 * 16 + (16 + w) = 28 * 16 + w by omega] using h
  rw [hmov]
  have hodd : gWordAt (row2628deepMid rf) (40 * 16 + 1 + 2 * (16 + w)) =
      row2628deepMid rf 43 (w - 8) >>> 16 := by
    unfold gWordAt
    rw [show (40 * 16 + 1 + 2 * (16 + w)) / 16 = 43 by omega,
        show (40 * 16 + 1 + 2 * (16 + w)) % 16 = 2 * (w - 8) + 1 by omega]
    exact wordAt_odd _ 43 (w - 8)
  rw [hodd]
  have hA3 : row2628deepMid rf 43 (w - 8) =
      (pAddStep (pAddStep rf 39 34) 43 40) 43 (w - 8) + 0x8000 := by
    show pAddStep (pAddStep (pAddStep rf 39 34) 43 40) 42 42 43 (w - 8) =
      (pAddStep (pAddStep rf 39 34) 43 40) 43 (w - 8) + 0x8000
    have h := pAddStep_value (pAddStep (pAddStep rf 39 34) 43 40) 42 42 (8 + (w - 8)) (by omega)
    rw [show 42 + (8 + (w - 8)) / 8 = 43 by omega,
        show (8 + (w - 8)) % 8 = w - 8 by omega] at h
    exact h
  rw [hA3]
  have hA2 : (pAddStep (pAddStep rf 39 34) 43 40) 43 (w - 8) =
      (pAddStep rf 39 34) 40 (w - 8) + 0x8000 := by
    have h := pAddStep_value (pAddStep rf 39 34) 43 40 (w - 8) (by omega)
    rw [show 43 + (w - 8) / 8 = 43 by omega, show (w - 8) % 8 = w - 8 by omega,
        show 40 + (w - 8) / 8 = 40 by omega] at h
    exact h
  rw [hA2]
  have hA1 : (pAddStep rf 39 34) 40 (w - 8) = rf 35 (w - 8) + 0x8000 := by
    have h := pAddStep_value rf 39 34 (8 + (w - 8)) (by omega)
    rw [show 39 + (8 + (w - 8)) / 8 = 40 by omega,
        show (8 + (w - 8)) % 8 = w - 8 by omega,
        show 34 + (8 + (w - 8)) / 8 = 35 by omega] at h
    exact h
  rw [hA1]

def row29deepMid (rf : RegFile) : RegFile :=
  pAddStep (pAddStep (pAddStep rf 34 33) 23 35) 22 22

theorem row29deep (rf : RegFile) (w : Nat) (h8 : 8 ≤ w) (h16 : w < 16) :
    gWordAt (pMoveReg (row29deepMid rf) ⟨29, 22⟩) (29 * 16 + w) =
      (((rf 34 (w - 8) + 0x8000) + 0x8000) + 0x8000) >>> 16 := by
  have hmov : gWordAt (pMoveReg (row29deepMid rf) ⟨29, 22⟩) (29 * 16 + w) =
      gWordAt (row29deepMid rf) (22 * 16 + 1 + 2 * w) :=
    gWordAt_pMoveReg_dst _ ⟨29, 22⟩ w (by omega)
  rw [hmov]
  have hodd : gWordAt (row29deepMid rf) (22 * 16 + 1 + 2 * w) =
      row29deepMid rf 23 (w - 8) >>> 16 := by
    unfold gWordAt
    rw [show (22 * 16 + 1 + 2 * w) / 16 = 23 by omega,
        show (22 * 16 + 1 + 2 * w) % 16 = 2 * (w - 8) + 1 by omega]
    exact wordAt_odd _ 23 (w - 8)
  rw [hodd]
  have hA3 : row29deepMid rf 23 (w - 8) =
      (pAddStep (pAddStep rf 34 33) 23 35) 23 (w - 8) + 0x8000 := by
    show pAddStep (pAddStep (pAddStep rf 34 33) 23 35) 22 22 23 (w - 8) =
      (pAddStep (pAddStep rf 34 33) 23 35) 23 (w - 8) + 0x8000
    have h := pAddStep_value (pAddStep (pAddStep rf 34 33) 23 35) 22 22 (8 + (w - 8)) (by omega)
    rw [show 22 + (8 + (w - 8)) / 8 = 23 by omega,
        show (8 + (w - 8)) % 8 = w - 8 by omega] at h
    exact h
  rw [hA3]
  have hA2 : (pAddStep (pAddStep rf 34 33) 23 35) 23 (w - 8) =
      (pAddStep rf 34 33) 35 (w - 8) + 0x8000 := by
    have h := pAddStep_value (pAddStep rf 34 33) 23 35 (w - 8) (by omega)
    rw [show 23 + (w - 8) / 8 = 23 by omega, show (w - 8) % 8 = w - 8 by omega,
        show 35 + (w - 8) / 8 = 35 by omega] at h
    exact h
  rw [hA2]
  have hA1 : (pAddStep rf 34 33) 35 (w - 8) = rf 34 (w - 8) + 0x8000 := by
    have h := pAddStep_value rf 34 33 (8 + (w - 8)) (by omega)
    rw [show 34 + (8 + (w - 8)) / 8 = 35 by omega,
        show (8 + (w - 8)) % 8 = w - 8 by omega,
        show 33 + (8 + (w - 8)) / 8 = 34 by omega] at h
    exact h
  rw [hA1]
/-- The 32 depth-3 words. -/
theorem deep3_value (rf : RegFile) :
    (∀ w, w < 8 →
      gWordAt (row23deepFinal rf) (23 * 16 + w) =
        (((rf 12 w + 0x8000) + 0x8000) + 0x8000) >>> 16) ∧
    (∀ w, 8 ≤ w → w < 16 →
      gWordAt (pMoveReg (row2628deepMid rf) ⟨26, 42⟩) (26 * 16 + w) =
        (((rf 35 (w - 8) + 0x8000) + 0x8000) + 0x8000) >>> 16) ∧
    (∀ w, 8 ≤ w → w < 16 →
      gWordAt (pMoveReg (row2628deepMid rf) ⟨27, 40⟩) (28 * 16 + w) =
        (((rf 35 (w - 8) + 0x8000) + 0x8000) + 0x8000) >>> 16) ∧
    (∀ w, 8 ≤ w → w < 16 →
      gWordAt (pMoveReg (row29deepMid rf) ⟨29, 22⟩) (29 * 16 + w) =
        (((rf 34 (w - 8) + 0x8000) + 0x8000) + 0x8000) >>> 16) :=
  ⟨row23deep rf, row26deep rf, row28deep rf, row29deep rf⟩

set_option maxRecDepth 1000000 in
/-- The 32 depth-3 words are exactly the depth-3 census entries. -/
theorem deep3_depth :
    ((List.range 8).all (fun j => addDepth (9 * 16 + j) == 3)) = true ∧
    ((List.range 8).all (fun j => addDepth (12 * 16 + 8 + j) == 3)) = true ∧
    ((List.range 8).all (fun j => addDepth (14 * 16 + 8 + j) == 3)) = true ∧
    ((List.range 8).all (fun j => addDepth (15 * 16 + 8 + j) == 3)) = true := by
  decide

end IntelGpu
