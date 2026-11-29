-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExp1332

@[expose] public section

/-!
# The exp-1308 and exp-1327 residual words

Nine of the 18 residual A-window words are one half-up of the exp-1308 or
exp-1327 output:

* exp 1308 (`r45 <- r10`) -> add 1379 (`r18 <- r45`) -> move 1390
  (`r25 <- r18`) -> move 1391 (`r29 <- r22`) [-> move 1394 for r14/r16]:
  `r14` 6/7 and `r16` 3 read `rf 11 3`, `rf 11 7`, `rf 11 7`; `r30`
  12-15 read `rf 11 1`, `rf 11 3`, `rf 11 5`, `rf 11 7`
  (`row14e6`, `row14e7`, `row16e3`, `row30e12` ... `row30e15`).
* exp 1327 (`r36 <- r25`) -> add 1373 (`r23 <- r35`) -> move 1391 ->
  move 1394 -> move 1399: `r16` 0/1 read `rf 25 3` and `rf 25 7`
  (`row16x0`, `row16x1`).

`row1308_residual` and `row1327_residual` confirm these are exactly the
exp-1308 and exp-1327 parts of the residual.
-/

namespace IntelGpu

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem row14e6 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
        22⟩) ⟨14, 30⟩)
        (14 * 16 + 6) =
      (model.expFun (rf 11 3) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25,
      18⟩) ⟨29, 22⟩) ⟨14, 30⟩) (14 * 16 + 6) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
          (30 * 16 + 13) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45)
        ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩ 6 (by omega)
    simpa [show 30 * 16 + 1 + 2 * 6 = 30 * 16 + 13 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
      22⟩) (30 * 16 + 13) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 11) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩)
        ⟨29, 22⟩ 29 (by omega)
    simpa [show 29 * 16 + 29 = 30 * 16 + 13 by omega,
           show 22 * 16 + 1 + 2 * 29 = 25 * 16 + 11 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 11) =
      gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩ 11 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 11 = 19 * 16 + 7 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 7) =
      (pAddStep (pExpStep model rf 45 10) 18 45) 19 3 >>> 16 := by
    unfold gWordAt
    rw [show (19 * 16 + 7) / 16 = 19 by omega, show (19 * 16 + 7) % 16 = 7 by omega]
    exact wordAt_odd _ 19 3
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 45 10) 18 45) 19 3 =
      (pExpStep model rf 45 10) 46 3 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 45 10) 18 45 11 (by omega)
    rw [show 18 + 11 / 8 = 19 by omega, show 11 % 8 = 3 by omega,
        show 45 + 11 / 8 = 46 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 45 10) 46 3 = model.expFun (rf 11 3) := by
    have h := pExpStep_value model rf 45 10 11 (by omega)
    rw [show 45 + 11 / 8 = 46 by omega, show 11 % 8 = 3 by omega,
        show 10 + 11 / 8 = 11 by omega] at h
    exact h
  rw [h6]

theorem row14e7 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
        22⟩) ⟨14, 30⟩)
        (14 * 16 + 7) =
      (model.expFun (rf 11 7) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25,
      18⟩) ⟨29, 22⟩) ⟨14, 30⟩) (14 * 16 + 7) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
          (30 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45)
        ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩ 7 (by omega)
    simpa [show 30 * 16 + 1 + 2 * 7 = 30 * 16 + 15 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
      22⟩) (30 * 16 + 15) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩)
        ⟨29, 22⟩ 31 (by omega)
    simpa [show 29 * 16 + 31 = 30 * 16 + 15 by omega,
           show 22 * 16 + 1 + 2 * 31 = 25 * 16 + 15 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 15) =
      gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩ 15 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 15 = 19 * 16 + 15 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 15) =
      (pAddStep (pExpStep model rf 45 10) 18 45) 19 7 >>> 16 := by
    unfold gWordAt
    rw [show (19 * 16 + 15) / 16 = 19 by omega, show (19 * 16 + 15) % 16 = 15 by omega]
    exact wordAt_odd _ 19 7
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 45 10) 18 45) 19 7 =
      (pExpStep model rf 45 10) 46 7 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 45 10) 18 45 15 (by omega)
    rw [show 18 + 15 / 8 = 19 by omega, show 15 % 8 = 7 by omega,
        show 45 + 15 / 8 = 46 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 45 10) 46 7 = model.expFun (rf 11 7) := by
    have h := pExpStep_value model rf 45 10 15 (by omega)
    rw [show 45 + 15 / 8 = 46 by omega, show 15 % 8 = 7 by omega,
        show 10 + 15 / 8 = 11 by omega] at h
    exact h
  rw [h6]

theorem row16e3 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25,
        18⟩) ⟨29, 22⟩) ⟨14, 30⟩) ⟨15, 12⟩)
        (16 * 16 + 3) =
      (model.expFun (rf 11 7) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18
      45) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩) ⟨15, 12⟩) (16 * 16 + 3) =
      gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩)
          ⟨29, 22⟩) ⟨14, 30⟩) (12 * 16 + 39) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45
        10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩) ⟨15, 12⟩ 19 (by omega)
    simpa [show 15 * 16 + 19 = 16 * 16 + 3 by omega,
           show 12 * 16 + 1 + 2 * 19 = 12 * 16 + 39 by omega,
           show 12 * 16 + 39 = 14 * 16 + 7 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25,
      18⟩) ⟨29, 22⟩) ⟨14, 30⟩) (14 * 16 + 7) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
          (30 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45)
        ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩ 7 (by omega)
    simpa [show 30 * 16 + 1 + 2 * 7 = 30 * 16 + 15 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
      22⟩) (30 * 16 + 15) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩)
        ⟨29, 22⟩ 31 (by omega)
    simpa [show 29 * 16 + 31 = 30 * 16 + 15 by omega,
           show 22 * 16 + 1 + 2 * 31 = 25 * 16 + 15 by omega] using h
  rw [h3]
  have h4 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 15) =
      gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩ 15 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 15 = 19 * 16 + 15 by omega] using h
  rw [h4]
  have h5 : gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 15) =
      (pAddStep (pExpStep model rf 45 10) 18 45) 19 7 >>> 16 := by
    unfold gWordAt
    rw [show (19 * 16 + 15) / 16 = 19 by omega, show (19 * 16 + 15) % 16 = 15 by omega]
    exact wordAt_odd _ 19 7
  rw [h5]
  have h6 : (pAddStep (pExpStep model rf 45 10) 18 45) 19 7 =
      (pExpStep model rf 45 10) 46 7 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 45 10) 18 45 15 (by omega)
    rw [show 18 + 15 / 8 = 19 by omega, show 15 % 8 = 7 by omega,
        show 45 + 15 / 8 = 46 by omega] at h
    exact h
  rw [h6]
  have h7 : (pExpStep model rf 45 10) 46 7 = model.expFun (rf 11 7) := by
    have h := pExpStep_value model rf 45 10 15 (by omega)
    rw [show 45 + 15 / 8 = 46 by omega, show 15 % 8 = 7 by omega,
        show 10 + 15 / 8 = 11 by omega] at h
    exact h
  rw [h7]

theorem row30e12 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 12) =
      (model.expFun (rf 11 1) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
      22⟩) (30 * 16 + 12) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 9) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩)
        ⟨29, 22⟩ 28 (by omega)
    simpa [show 29 * 16 + 28 = 30 * 16 + 12 by omega,
           show 22 * 16 + 1 + 2 * 28 = 25 * 16 + 9 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 9) =
      gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 3) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩ 9 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 9 = 19 * 16 + 3 by omega] using h
  rw [h2]
  have h3 : gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 3) =
      (pAddStep (pExpStep model rf 45 10) 18 45) 19 1 >>> 16 := by
    unfold gWordAt
    rw [show (19 * 16 + 3) / 16 = 19 by omega, show (19 * 16 + 3) % 16 = 3 by omega]
    exact wordAt_odd _ 19 1
  rw [h3]
  have h4 : (pAddStep (pExpStep model rf 45 10) 18 45) 19 1 =
      (pExpStep model rf 45 10) 46 1 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 45 10) 18 45 9 (by omega)
    rw [show 18 + 9 / 8 = 19 by omega, show 9 % 8 = 1 by omega,
        show 45 + 9 / 8 = 46 by omega] at h
    exact h
  rw [h4]
  have h5 : (pExpStep model rf 45 10) 46 1 = model.expFun (rf 11 1) := by
    have h := pExpStep_value model rf 45 10 9 (by omega)
    rw [show 45 + 9 / 8 = 46 by omega, show 9 % 8 = 1 by omega,
        show 10 + 9 / 8 = 11 by omega] at h
    exact h
  rw [h5]

theorem row30e13 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 13) =
      (model.expFun (rf 11 3) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
      22⟩) (30 * 16 + 13) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 11) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩)
        ⟨29, 22⟩ 29 (by omega)
    simpa [show 29 * 16 + 29 = 30 * 16 + 13 by omega,
           show 22 * 16 + 1 + 2 * 29 = 25 * 16 + 11 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 11) =
      gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩ 11 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 11 = 19 * 16 + 7 by omega] using h
  rw [h2]
  have h3 : gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 7) =
      (pAddStep (pExpStep model rf 45 10) 18 45) 19 3 >>> 16 := by
    unfold gWordAt
    rw [show (19 * 16 + 7) / 16 = 19 by omega, show (19 * 16 + 7) % 16 = 7 by omega]
    exact wordAt_odd _ 19 3
  rw [h3]
  have h4 : (pAddStep (pExpStep model rf 45 10) 18 45) 19 3 =
      (pExpStep model rf 45 10) 46 3 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 45 10) 18 45 11 (by omega)
    rw [show 18 + 11 / 8 = 19 by omega, show 11 % 8 = 3 by omega,
        show 45 + 11 / 8 = 46 by omega] at h
    exact h
  rw [h4]
  have h5 : (pExpStep model rf 45 10) 46 3 = model.expFun (rf 11 3) := by
    have h := pExpStep_value model rf 45 10 11 (by omega)
    rw [show 45 + 11 / 8 = 46 by omega, show 11 % 8 = 3 by omega,
        show 10 + 11 / 8 = 11 by omega] at h
    exact h
  rw [h5]

theorem row30e14 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 14) =
      (model.expFun (rf 11 5) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
      22⟩) (30 * 16 + 14) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 13) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩)
        ⟨29, 22⟩ 30 (by omega)
    simpa [show 29 * 16 + 30 = 30 * 16 + 14 by omega,
           show 22 * 16 + 1 + 2 * 30 = 25 * 16 + 13 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 13) =
      gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 11) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩ 13 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 13 = 19 * 16 + 11 by omega] using h
  rw [h2]
  have h3 : gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 11) =
      (pAddStep (pExpStep model rf 45 10) 18 45) 19 5 >>> 16 := by
    unfold gWordAt
    rw [show (19 * 16 + 11) / 16 = 19 by omega, show (19 * 16 + 11) % 16 = 11 by omega]
    exact wordAt_odd _ 19 5
  rw [h3]
  have h4 : (pAddStep (pExpStep model rf 45 10) 18 45) 19 5 =
      (pExpStep model rf 45 10) 46 5 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 45 10) 18 45 13 (by omega)
    rw [show 18 + 13 / 8 = 19 by omega, show 13 % 8 = 5 by omega,
        show 45 + 13 / 8 = 46 by omega] at h
    exact h
  rw [h4]
  have h5 : (pExpStep model rf 45 10) 46 5 = model.expFun (rf 11 5) := by
    have h := pExpStep_value model rf 45 10 13 (by omega)
    rw [show 45 + 13 / 8 = 46 by omega, show 13 % 8 = 5 by omega,
        show 10 + 13 / 8 = 11 by omega] at h
    exact h
  rw [h5]

theorem row30e15 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 15) =
      (model.expFun (rf 11 7) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
      22⟩) (30 * 16 + 15) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩)
        ⟨29, 22⟩ 31 (by omega)
    simpa [show 29 * 16 + 31 = 30 * 16 + 15 by omega,
           show 22 * 16 + 1 + 2 * 31 = 25 * 16 + 15 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + 15) =
      gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩ 15 (by omega)
    simpa [show 18 * 16 + 1 + 2 * 15 = 19 * 16 + 15 by omega] using h
  rw [h2]
  have h3 : gWordAt (pAddStep (pExpStep model rf 45 10) 18 45) (19 * 16 + 15) =
      (pAddStep (pExpStep model rf 45 10) 18 45) 19 7 >>> 16 := by
    unfold gWordAt
    rw [show (19 * 16 + 15) / 16 = 19 by omega, show (19 * 16 + 15) % 16 = 15 by omega]
    exact wordAt_odd _ 19 7
  rw [h3]
  have h4 : (pAddStep (pExpStep model rf 45 10) 18 45) 19 7 =
      (pExpStep model rf 45 10) 46 7 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 45 10) 18 45 15 (by omega)
    rw [show 18 + 15 / 8 = 19 by omega, show 15 % 8 = 7 by omega,
        show 45 + 15 / 8 = 46 by omega] at h
    exact h
  rw [h4]
  have h5 : (pExpStep model rf 45 10) 46 7 = model.expFun (rf 11 7) := by
    have h := pExpStep_value model rf 45 10 15 (by omega)
    rw [show 45 + 15 / 8 = 46 by omega, show 15 % 8 = 7 by omega,
        show 10 + 15 / 8 = 11 by omega] at h
    exact h
  rw [h5]

theorem row16x0 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14,
        30⟩) ⟨15, 12⟩)
        (16 * 16 + 0) =
      (model.expFun (rf 25 3) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29,
      22⟩) ⟨14, 30⟩) ⟨15, 12⟩) (16 * 16 + 0) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14, 30⟩)
          (12 * 16 + 33) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35)
        ⟨29, 22⟩) ⟨14, 30⟩) ⟨15, 12⟩ 16 (by omega)
    simpa [show 15 * 16 + 16 = 16 * 16 + 0 by omega,
           show 12 * 16 + 1 + 2 * 16 = 12 * 16 + 33 by omega,
           show 12 * 16 + 33 = 14 * 16 + 1 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14,
      30⟩) (14 * 16 + 1) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) (30 * 16 + 3) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩)
        ⟨14, 30⟩ 1 (by omega)
    simpa [show 30 * 16 + 1 + 2 * 1 = 30 * 16 + 3 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) (30 * 16 + 3) =
      gWordAt (pAddStep (pExpStep model rf 36 25) 23 35) (24 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩ 19 (by omega)
    simpa [show 29 * 16 + 19 = 30 * 16 + 3 by omega,
           show 22 * 16 + 1 + 2 * 19 = 24 * 16 + 7 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 36 25) 23 35) (24 * 16 + 7) =
      (pAddStep (pExpStep model rf 36 25) 23 35) 24 3 >>> 16 := by
    unfold gWordAt
    rw [show (24 * 16 + 7) / 16 = 24 by omega, show (24 * 16 + 7) % 16 = 7 by omega]
    exact wordAt_odd _ 24 3
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 36 25) 23 35) 24 3 =
      (pExpStep model rf 36 25) 36 3 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 36 25) 23 35 11 (by omega)
    rw [show 23 + 11 / 8 = 24 by omega, show 11 % 8 = 3 by omega,
        show 35 + 11 / 8 = 36 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 36 25) 36 3 = model.expFun (rf 25 3) := by
    have h := pExpStep_value model rf 36 25 3 (by omega)
    rw [show 36 + 3 / 8 = 36 by omega, show 3 % 8 = 3 by omega,
        show 25 + 3 / 8 = 25 by omega] at h
    exact h
  rw [h6]

theorem row16x1 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14,
        30⟩) ⟨15, 12⟩)
        (16 * 16 + 1) =
      (model.expFun (rf 25 7) + 0x8000) >>> 16 := by
  have h1 : gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29,
      22⟩) ⟨14, 30⟩) ⟨15, 12⟩) (16 * 16 + 1) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14, 30⟩)
          (12 * 16 + 35) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35)
        ⟨29, 22⟩) ⟨14, 30⟩) ⟨15, 12⟩ 17 (by omega)
    simpa [show 15 * 16 + 17 = 16 * 16 + 1 by omega,
           show 12 * 16 + 1 + 2 * 17 = 12 * 16 + 35 by omega,
           show 12 * 16 + 35 = 14 * 16 + 3 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14,
      30⟩) (14 * 16 + 3) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) (30 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩)
        ⟨14, 30⟩ 3 (by omega)
    simpa [show 30 * 16 + 1 + 2 * 3 = 30 * 16 + 7 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) (30 * 16 + 7) =
      gWordAt (pAddStep (pExpStep model rf 36 25) 23 35) (24 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩ 23 (by omega)
    simpa [show 29 * 16 + 23 = 30 * 16 + 7 by omega,
           show 22 * 16 + 1 + 2 * 23 = 24 * 16 + 15 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 36 25) 23 35) (24 * 16 + 15) =
      (pAddStep (pExpStep model rf 36 25) 23 35) 24 7 >>> 16 := by
    unfold gWordAt
    rw [show (24 * 16 + 15) / 16 = 24 by omega, show (24 * 16 + 15) % 16 = 15 by omega]
    exact wordAt_odd _ 24 7
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 36 25) 23 35) 24 7 =
      (pExpStep model rf 36 25) 36 7 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 36 25) 23 35 15 (by omega)
    rw [show 23 + 15 / 8 = 24 by omega, show 15 % 8 = 7 by omega,
        show 35 + 15 / 8 = 36 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 36 25) 36 7 = model.expFun (rf 25 7) := by
    have h := pExpStep_value model rf 36 25 7 (by omega)
    rw [show 36 + 7 / 8 = 36 by omega, show 7 % 8 = 7 by omega,
        show 25 + 7 / 8 = 25 by omega] at h
    exact h
  rw [h6]
/-- The nine exp-1308/1327 residual words. -/
theorem row1308_value (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
        22⟩) ⟨14, 30⟩)
        (14 * 16 + 6) = (model.expFun (rf 11 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29,
        22⟩) ⟨14, 30⟩)
        (14 * 16 + 7) = (model.expFun (rf 11 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25,
        18⟩) ⟨29, 22⟩) ⟨14, 30⟩) ⟨15, 12⟩)
        (16 * 16 + 3) = (model.expFun (rf 11 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 12) = (model.expFun (rf 11 1) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 13) = (model.expFun (rf 11 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 14) = (model.expFun (rf 11 5) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 15) = (model.expFun (rf 11 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14,
        30⟩) ⟨15, 12⟩)
        (16 * 16 + 0) = (model.expFun (rf 25 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14,
        30⟩) ⟨15, 12⟩)
        (16 * 16 + 1) = (model.expFun (rf 25 7) + 0x8000) >>> 16 :=
  ⟨row14e6 model rf, row14e7 model rf, row16e3 model rf, row30e12 model rf,
   row30e13 model rf, row30e14 model rf, row30e15 model rf, row16x0 model rf,
   row16x1 model rf⟩

set_option maxRecDepth 1000000 in
/-- The exp-1308 residual words are exactly these seven. -/
theorem row1308_residual :
    (awindowResidual.filter (fun i =>
      match aWordSourceProv i with
      | some (.other pc) => pc == 1308
      | _ => false)) = [6, 7, 2 * 16 + 3, 16 * 16 + 12, 16 * 16 + 13, 16 * 16 + 14, 16 * 16 + 15]
          := by
  decide

set_option maxRecDepth 1000000 in
/-- The exp-1327 residual words are exactly these two. -/
theorem row1327_residual :
    (awindowResidual.filter (fun i =>
      match aWordSourceProv i with
      | some (.other pc) => pc == 1327
      | _ => false)) = [2 * 16 + 0, 2 * 16 + 1] := by
  decide

end IntelGpu
