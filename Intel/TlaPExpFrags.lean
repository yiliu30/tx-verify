-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPAWindowCensus
public import Intel.TlaPExpChain

@[expose] public section

/-!
# The exp-1375 residual words

Four of the 18 residual A-window words are one half-up of the exp-1375
output, carried through three moves:

exp 1375 (`r7 <- r7`) -> add 1378 (`r7 <- r7`) -> move 1366? no: the chain
is move 1381 (`r17 <- r7`), move 1389 (`r21 <- r14`), move 1391
(`r29 <- r22`).

The values are `(expFun (rf 7 3) + 0x8000) >>> 16` for word 4,
`(expFun (rf 7 7) + 0x8000) >>> 16` for word 5,
`(expFun (rf 8 3) + 0x8000) >>> 16` for word 6 and
`(expFun (rf 8 7) + 0x8000) >>> 16` for word 7.

These are the four residual words sourced from exp 1375; the census
(`awindowResidual_exp`) confirms the rest come from 1308, 1327 and 1332.
-/

namespace IntelGpu

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
theorem row29exp4 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩)
        (29 * 16 + 4) =
      (model.expFun (rf 7 3) + 0x8000) >>> 16 := by
  have h1 : gWordAt
        (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩)
          ⟨21, 14⟩) ⟨29, 22⟩) (29 * 16 + 4) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩) (22 *
          16 + 9) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17,
        7⟩) ⟨21, 14⟩) ⟨29, 22⟩ 4 (by omega)
    simpa [show 22 * 16 + 1 + 2 * 4 = 22 * 16 + 9 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
      (22 * 16 + 9) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + 3) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21,
        14⟩ 25 (by omega)
    simpa [show 21 * 16 + 25 = 22 * 16 + 9 by omega,
           show 14 * 16 + 1 + 2 * 25 = 17 * 16 + 3 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + 3) =
      gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (7 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩ 3 (by omega)
    simpa [show 7 * 16 + 1 + 2 * 3 = 7 * 16 + 7 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (7 * 16 + 7) =
      (pAddStep (pExpStep model rf 7 7) 7 7) 7 3 >>> 16 := by
    unfold gWordAt
    rw [show (7 * 16 + 7) / 16 = 7 by omega, show (7 * 16 + 7) % 16 = 7 by omega]
    exact wordAt_odd _ 7 3
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 7 7) 7 7) 7 3 =
      (pExpStep model rf 7 7) 7 3 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 7 7) 7 7 3 (by omega)
    rw [show 7 + 3 / 8 = 7 by omega, show 3 % 8 = 3 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 7 7) 7 3 = model.expFun (rf 7 3) := by
    have h := pExpStep_value model rf 7 7 3 (by omega)
    rw [show 7 + 3 / 8 = 7 by omega, show 3 % 8 = 3 by omega] at h
    exact h
  rw [h6]

theorem row29exp5 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩)
        (29 * 16 + 5) =
      (model.expFun (rf 7 7) + 0x8000) >>> 16 := by
  have h1 : gWordAt
        (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩)
          ⟨21, 14⟩) ⟨29, 22⟩) (29 * 16 + 5) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩) (22 *
          16 + 11) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17,
        7⟩) ⟨21, 14⟩) ⟨29, 22⟩ 5 (by omega)
    simpa [show 22 * 16 + 1 + 2 * 5 = 22 * 16 + 11 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
      (22 * 16 + 11) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21,
        14⟩ 27 (by omega)
    simpa [show 21 * 16 + 27 = 22 * 16 + 11 by omega,
           show 14 * 16 + 1 + 2 * 27 = 17 * 16 + 7 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + 7) =
      gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (7 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩ 7 (by omega)
    simpa [show 7 * 16 + 1 + 2 * 7 = 7 * 16 + 15 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (7 * 16 + 15) =
      (pAddStep (pExpStep model rf 7 7) 7 7) 7 7 >>> 16 := by
    unfold gWordAt
    rw [show (7 * 16 + 15) / 16 = 7 by omega, show (7 * 16 + 15) % 16 = 15 by omega]
    exact wordAt_odd _ 7 7
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 7 7) 7 7) 7 7 =
      (pExpStep model rf 7 7) 7 7 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 7 7) 7 7 7 (by omega)
    rw [show 7 + 7 / 8 = 7 by omega, show 7 % 8 = 7 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 7 7) 7 7 = model.expFun (rf 7 7) := by
    have h := pExpStep_value model rf 7 7 7 (by omega)
    rw [show 7 + 7 / 8 = 7 by omega, show 7 % 8 = 7 by omega] at h
    exact h
  rw [h6]

theorem row29exp6 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩)
        (29 * 16 + 6) =
      (model.expFun (rf 8 3) + 0x8000) >>> 16 := by
  have h1 : gWordAt
        (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩)
          ⟨21, 14⟩) ⟨29, 22⟩) (29 * 16 + 6) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩) (22 *
          16 + 13) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17,
        7⟩) ⟨21, 14⟩) ⟨29, 22⟩ 6 (by omega)
    simpa [show 22 * 16 + 1 + 2 * 6 = 22 * 16 + 13 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
      (22 * 16 + 13) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + 11) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21,
        14⟩ 29 (by omega)
    simpa [show 21 * 16 + 29 = 22 * 16 + 13 by omega,
           show 14 * 16 + 1 + 2 * 29 = 17 * 16 + 11 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + 11) =
      gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (8 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩ 11 (by omega)
    simpa [show 7 * 16 + 1 + 2 * 11 = 8 * 16 + 7 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (8 * 16 + 7) =
      (pAddStep (pExpStep model rf 7 7) 7 7) 8 3 >>> 16 := by
    unfold gWordAt
    rw [show (8 * 16 + 7) / 16 = 8 by omega, show (8 * 16 + 7) % 16 = 7 by omega]
    exact wordAt_odd _ 8 3
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 7 7) 7 7) 8 3 =
      (pExpStep model rf 7 7) 8 3 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 7 7) 7 7 11 (by omega)
    rw [show 7 + 11 / 8 = 8 by omega, show 11 % 8 = 3 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 7 7) 8 3 = model.expFun (rf 8 3) := by
    have h := pExpStep_value model rf 7 7 11 (by omega)
    rw [show 7 + 11 / 8 = 8 by omega, show 11 % 8 = 3 by omega] at h
    exact h
  rw [h6]

theorem row29exp7 (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩)
        (29 * 16 + 7) =
      (model.expFun (rf 8 7) + 0x8000) >>> 16 := by
  have h1 : gWordAt
        (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩)
          ⟨21, 14⟩) ⟨29, 22⟩) (29 * 16 + 7) =
      gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩) (22 *
          16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17,
        7⟩) ⟨21, 14⟩) ⟨29, 22⟩ 7 (by omega)
    simpa [show 22 * 16 + 1 + 2 * 7 = 22 * 16 + 15 by omega] using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
      (22 * 16 + 15) =
      gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21,
        14⟩ 31 (by omega)
    simpa [show 21 * 16 + 31 = 22 * 16 + 15 by omega,
           show 14 * 16 + 1 + 2 * 31 = 17 * 16 + 15 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + 15) =
      gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (8 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩ 15 (by omega)
    simpa [show 7 * 16 + 1 + 2 * 15 = 8 * 16 + 15 by omega] using h
  rw [h3]
  have h4 : gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (8 * 16 + 15) =
      (pAddStep (pExpStep model rf 7 7) 7 7) 8 7 >>> 16 := by
    unfold gWordAt
    rw [show (8 * 16 + 15) / 16 = 8 by omega, show (8 * 16 + 15) % 16 = 15 by omega]
    exact wordAt_odd _ 8 7
  rw [h4]
  have h5 : (pAddStep (pExpStep model rf 7 7) 7 7) 8 7 =
      (pExpStep model rf 7 7) 8 7 + 0x8000 := by
    have h := pAddStep_value (pExpStep model rf 7 7) 7 7 15 (by omega)
    rw [show 7 + 15 / 8 = 8 by omega, show 15 % 8 = 7 by omega] at h
    exact h
  rw [h5]
  have h6 : (pExpStep model rf 7 7) 8 7 = model.expFun (rf 8 7) := by
    have h := pExpStep_value model rf 7 7 15 (by omega)
    rw [show 7 + 15 / 8 = 8 by omega, show 15 % 8 = 7 by omega] at h
    exact h
  rw [h6]

/-- The four exp-1375 residual words. -/
theorem row29exp_value (model : MufuModel) (rf : RegFile) :
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩)
        (29 * 16 + 4) = (model.expFun (rf 7 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩)
        (29 * 16 + 5) = (model.expFun (rf 7 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩)
        (29 * 16 + 6) = (model.expFun (rf 8 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩)
        (29 * 16 + 7) = (model.expFun (rf 8 7) + 0x8000) >>> 16 :=
  ⟨row29exp4 model rf, row29exp5 model rf, row29exp6 model rf, row29exp7 model rf⟩

set_option maxRecDepth 1000000 in
/-- The exp-1375 residual words are exactly these four. -/
theorem row29exp_residual :
    (awindowResidual.filter (fun i =>
      match aWordSourceProv i with
      | some (.other pc) => pc == 1375
      | _ => false)) = [15 * 16 + 4, 15 * 16 + 5, 15 * 16 + 6, 15 * 16 + 7] := by
  decide

end IntelGpu
