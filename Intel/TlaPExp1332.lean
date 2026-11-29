-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpFrags

@[expose] public section

/-!
# The exp-1332 residual words

Five of the 18 residual A-window words are one half-up of the exp-1332
output, through three or four moves:

* exp 1332 (`r27 <- r15`) -> add 1363 (`r10 <- r27`) -> move 1366
  (`r16 <- r10`) -> move 1389 (`r21 <- r14`) -> move 1391 (`r29 <- r22`);
  words `r29` 0 and 1 read `rf 15 3` and `rf 15 7` (`row29e0`, `row29e1`).
* exp 1332 -> add 1370 (`r8 <- r26`) -> move 1381 (`r17 <- r7`) -> move
  1390 (`r25 <- r18`) -> move 1391; words `r14` 4, `r30` 8 and `r30` 9
  read `rf 15 7`, `rf 15 3` and `rf 15 7` (`row14e4`, `row30e8`,
  `row30e9`).

`row1332_residual` proves these are exactly the exp-1332 part of the
residual set.
-/

namespace IntelGpu

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
theorem row29e0 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21,
        14⟩) ⟨29, 22⟩)
        (29 * 16 + 0) =
      (model.expFun (rf 15 3) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16,
      10⟩) ⟨21, 14⟩) ⟨29, 22⟩) (29 * 16 + 0) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21, 14⟩)
          (22 * 16 + 1) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27)
        ⟨16, 10⟩) ⟨21, 14⟩) ⟨29, 22⟩ 0 (by omega)
    simpa [show 22 * 16 + 1 + 2 * 0 = 22 * 16 + 1 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21,
      14⟩) (22 * 16 + 1) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) (16 * 16 + 3) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩)
        ⟨21, 14⟩ 17 (by omega)
    simpa [show 21 * 16 + 17 = 22 * 16 + 1 by omega,
           show 14 * 16 + 1 + 2 * 17 = 16 * 16 + 3 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) (16 * 16 + 3) =
      gWordAt (pAddStep (pExpStep model rf 27 15) 10 27) (10 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩ 3 (by omega)
    simpa [show 10 * 16 + 1 + 2 * 3 = 10 * 16 + 7 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 27 15) 10 27) (10 * 16 + 7) =
      (pAddStep (pExpStep model rf 27 15) 10 27) 10 3 >>> 16 := by
    unfold gWordAt
    rw [show (10 * 16 + 7) / 16 = 10 by omega, show (10 * 16 + 7) % 16 = 7 by omega]
    exact wordAt_odd _ 10 3
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 27 15) 10 27) 10 3 =
      (pExpStep model rf 27 15) 27 3 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 27 15) 10 27 3 (by omega)
    rw [show 10 + 3 / 8 = 10 by omega, show 3 % 8 = 3 by omega,
        show 27 + 3 / 8 = 27 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 27 15) 27 3 = model.expFun (rf 15 3) := by
    have h := pExpStep_value model rf 27 15 3 (by omega)
    rw [show 27 + 3 / 8 = 27 by omega, show 3 % 8 = 3 by omega,
        show 15 + 3 / 8 = 15 by omega] at h
    exact h
  rw [h6]

theorem row29e1 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21,
        14⟩) ⟨29, 22⟩)
        (29 * 16 + 1) =
      (model.expFun (rf 15 7) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16,
      10⟩) ⟨21, 14⟩) ⟨29, 22⟩) (29 * 16 + 1) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21, 14⟩)
          (22 * 16 + 3) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27)
        ⟨16, 10⟩) ⟨21, 14⟩) ⟨29, 22⟩ 1 (by omega)
    simpa [show 22 * 16 + 1 + 2 * 1 = 22 * 16 + 3 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21,
      14⟩) (22 * 16 + 3) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) (16 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩)
        ⟨21, 14⟩ 19 (by omega)
    simpa [show 21 * 16 + 19 = 22 * 16 + 3 by omega,
           show 14 * 16 + 1 + 2 * 19 = 16 * 16 + 7 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) (16 * 16 + 7) =
      gWordAt (pAddStep (pExpStep model rf 27 15) 10 27) (10 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩ 7 (by omega)
    simpa [show 10 * 16 + 1 + 2 * 7 = 10 * 16 + 15 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 27 15) 10 27) (10 * 16 + 15) =
      (pAddStep (pExpStep model rf 27 15) 10 27) 10 7 >>> 16 := by
    unfold gWordAt
    rw [show (10 * 16 + 15) / 16 = 10 by omega, show (10 * 16 + 15) % 16 = 15 by omega]
    exact wordAt_odd _ 10 7
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 27 15) 10 27) 10 7 =
      (pExpStep model rf 27 15) 27 7 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 27 15) 10 27 7 (by omega)
    rw [show 10 + 7 / 8 = 10 by omega, show 7 % 8 = 7 by omega,
        show 27 + 7 / 8 = 27 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 27 15) 27 7 = model.expFun (rf 15 7) := by
    have h := pExpStep_value model rf 27 15 7 (by omega)
    rw [show 27 + 7 / 8 = 27 by omega, show 7 % 8 = 7 by omega,
        show 15 + 7 / 8 = 15 by omega] at h
    exact h
  rw [h6]

theorem row14e4 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17,
        7⟩) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩)
        (14 * 16 + 4) =
      (model.expFun (rf 15 7) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8
      26) ⟨17, 7⟩) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩) (14 * 16 + 4) =
      gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25,
          18⟩) ⟨29, 22⟩) (30 * 16 + 9) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27
        15) 8 26) ⟨17, 7⟩) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩ 4 (by omega)
    simpa [show 30 * 16 + 1 + 2 * 4 = 30 * 16 + 9 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17,
      7⟩) ⟨25, 18⟩) ⟨29, 22⟩) (30 * 16 + 9) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25, 18⟩) (25
          * 16 + 3) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26)
        ⟨17, 7⟩) ⟨25, 18⟩) ⟨29, 22⟩ 25 (by omega)
    simpa [show 29 * 16 + 25 = 30 * 16 + 9 by omega,
           show 22 * 16 + 1 + 2 * 25 = 25 * 16 + 3 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25,
      18⟩) (25 * 16 + 3) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) (18 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩)
        ⟨25, 18⟩ 3 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 3 = 18 * 16 + 7 by omega] using h
  rw [h3]
  have h4 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) (18 * 16 + 7) =
      gWordAt (pAddStep (pExpStep model rf 27 15) 8 26) (9 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩ 23 (by omega)
    simpa [show 17 * 16 + 23 = 18 * 16 + 7 by omega,
           show 7 * 16 + 1 + 2 * 23 = 9 * 16 + 15 by omega] using h
  rw [h4]
  have h5 : gWordAt (pAddStep (pExpStep model rf 27 15) 8 26) (9 * 16 + 15) =
      (pAddStep (pExpStep model rf 27 15) 8 26) 9 7 >>> 16 := by
    unfold gWordAt
    rw [show (9 * 16 + 15) / 16 = 9 by omega, show (9 * 16 + 15) % 16 = 15 by omega]
    exact wordAt_odd _ 9 7
  rw [h5]
  have h6 : (pAddStep (pExpStep model rf 27 15) 8 26) 9 7 =
      (pExpStep model rf 27 15) 27 7 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 27 15) 8 26 15 (by omega)
    rw [show 8 + 15 / 8 = 9 by omega, show 15 % 8 = 7 by omega,
        show 26 + 15 / 8 = 27 by omega] at h
    exact h
  rw [h6]
  have h7 : (pExpStep model rf 27 15) 27 7 = model.expFun (rf 15 7) := by
    have h := pExpStep_value model rf 27 15 7 (by omega)
    rw [show 27 + 7 / 8 = 27 by omega, show 7 % 8 = 7 by omega,
        show 15 + 7 / 8 = 15 by omega] at h
    exact h
  rw [h7]

theorem row30e8 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25,
        18⟩) ⟨29, 22⟩)
        (30 * 16 + 8) =
      (model.expFun (rf 15 3) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17,
      7⟩) ⟨25, 18⟩) ⟨29, 22⟩) (30 * 16 + 8) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25, 18⟩) (25
          * 16 + 1) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26)
        ⟨17, 7⟩) ⟨25, 18⟩) ⟨29, 22⟩ 24 (by omega)
    simpa [show 29 * 16 + 24 = 30 * 16 + 8 by omega,
           show 22 * 16 + 1 + 2 * 24 = 25 * 16 + 1 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25,
      18⟩) (25 * 16 + 1) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) (18 * 16 + 3) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩)
        ⟨25, 18⟩ 1 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 1 = 18 * 16 + 3 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) (18 * 16 + 3) =
      gWordAt (pAddStep (pExpStep model rf 27 15) 8 26) (9 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩ 19 (by omega)
    simpa [show 17 * 16 + 19 = 18 * 16 + 3 by omega,
           show 7 * 16 + 1 + 2 * 19 = 9 * 16 + 7 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 27 15) 8 26) (9 * 16 + 7) =
      (pAddStep (pExpStep model rf 27 15) 8 26) 9 3 >>> 16 := by
    unfold gWordAt
    rw [show (9 * 16 + 7) / 16 = 9 by omega, show (9 * 16 + 7) % 16 = 7 by omega]
    exact wordAt_odd _ 9 3
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 27 15) 8 26) 9 3 =
      (pExpStep model rf 27 15) 27 3 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 27 15) 8 26 11 (by omega)
    rw [show 8 + 11 / 8 = 9 by omega, show 11 % 8 = 3 by omega,
        show 26 + 11 / 8 = 27 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 27 15) 27 3 = model.expFun (rf 15 3) := by
    have h := pExpStep_value model rf 27 15 3 (by omega)
    rw [show 27 + 3 / 8 = 27 by omega, show 3 % 8 = 3 by omega,
        show 15 + 3 / 8 = 15 by omega] at h
    exact h
  rw [h6]

theorem row30e9 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25,
        18⟩) ⟨29, 22⟩)
        (30 * 16 + 9) =
      (model.expFun (rf 15 7) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17,
      7⟩) ⟨25, 18⟩) ⟨29, 22⟩) (30 * 16 + 9) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25, 18⟩) (25
          * 16 + 3) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26)
        ⟨17, 7⟩) ⟨25, 18⟩) ⟨29, 22⟩ 25 (by omega)
    simpa [show 29 * 16 + 25 = 30 * 16 + 9 by omega,
           show 22 * 16 + 1 + 2 * 25 = 25 * 16 + 3 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25,
      18⟩) (25 * 16 + 3) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) (18 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩)
        ⟨25, 18⟩ 3 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 3 = 18 * 16 + 7 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) (18 * 16 + 7) =
      gWordAt (pAddStep (pExpStep model rf 27 15) 8 26) (9 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩ 23 (by omega)
    simpa [show 17 * 16 + 23 = 18 * 16 + 7 by omega,
           show 7 * 16 + 1 + 2 * 23 = 9 * 16 + 15 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 27 15) 8 26) (9 * 16 + 15) =
      (pAddStep (pExpStep model rf 27 15) 8 26) 9 7 >>> 16 := by
    unfold gWordAt
    rw [show (9 * 16 + 15) / 16 = 9 by omega, show (9 * 16 + 15) % 16 = 15 by omega]
    exact wordAt_odd _ 9 7
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 27 15) 8 26) 9 7 =
      (pExpStep model rf 27 15) 27 7 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 27 15) 8 26 15 (by omega)
    rw [show 8 + 15 / 8 = 9 by omega, show 15 % 8 = 7 by omega,
        show 26 + 15 / 8 = 27 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 27 15) 27 7 = model.expFun (rf 15 7) := by
    have h := pExpStep_value model rf 27 15 7 (by omega)
    rw [show 27 + 7 / 8 = 27 by omega, show 7 % 8 = 7 by omega,
        show 15 + 7 / 8 = 15 by omega] at h
    exact h
  rw [h6]
/-- The five exp-1332 residual words. -/
theorem row1332_value (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21,
        14⟩) ⟨29, 22⟩)
        (29 * 16 + 0) = (model.expFun (rf 15 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21,
        14⟩) ⟨29, 22⟩)
        (29 * 16 + 1) = (model.expFun (rf 15 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17,
        7⟩) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩)
        (14 * 16 + 4) = (model.expFun (rf 15 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25,
        18⟩) ⟨29, 22⟩)
        (30 * 16 + 8) = (model.expFun (rf 15 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25,
        18⟩) ⟨29, 22⟩)
        (30 * 16 + 9) = (model.expFun (rf 15 7) + 0x8000) >>> 16 :=
  ⟨row29e0 model rf, row29e1 model rf, row14e4 model rf, row30e8 model rf, row30e9 model rf⟩

set_option maxRecDepth 1000000 in
/-- The exp-1332 residual words are exactly these five. -/
theorem row1332_residual :
    (awindowResidual.filter (fun i =>
      match aWordSourceProv i with
      | some (.other pc) => pc == 1332
      | _ => false)) = [4, 15 * 16 + 0, 15 * 16 + 1, 16 * 16 + 8, 16 * 16 + 9] := by
  decide

end IntelGpu
