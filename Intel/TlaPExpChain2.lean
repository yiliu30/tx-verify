-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpChainAll
public import Intel.TlaPRepackDepth

@[expose] public section

/-!
# A double-add value chain

The A word at `(r16, word 8)` comes from:

`math.exp` 1330 (`r13`) -> add 1352 (`r31 <- r12`) -> add 1384
(`r32 <- r32`) -> repack 1394 (`r14 <- r30`) -> repack 1399 (`r15 <- r12`).

With the lane offsets resolved, the final word is
`((expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16`.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
/-- The depth-2 chain exp 1330 -> add 1352 -> add 1384 -> moves 1394/1399. -/
theorem exp1330_add1352_add1384_mov1394_mov1399 (model : MufuModel) (rf : RegFile) :
    let rf1 := pExpStep model rf 13 10
    let rf2 := pAddStep rf1 31 12
    let rf3 := pAddStep rf2 32 32
    let rf4 := pMoveReg rf3 ⟨14, 30⟩
    let rf5 := pMoveReg rf4 ⟨15, 12⟩
    gWordAt rf5 (16 * 16 + 8) =
      ((model.expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16 := by
  dsimp only
  let rf1 := pExpStep model rf 13 10
  let rf2 := pAddStep rf1 31 12
  let rf3 := pAddStep rf2 32 32
  let rf4 := pMoveReg rf3 ⟨14, 30⟩
  let rf5 := pMoveReg rf4 ⟨15, 12⟩
  change gWordAt rf5 (16 * 16 + 8) =
    ((model.expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16
  have h1 : gWordAt rf5 (16 * 16 + 8) = gWordAt rf5 (15 * 16 + 24) := by
    congr 1
  rw [h1]
  have h2 : gWordAt rf5 (15 * 16 + 24) = gWordAt rf4 (12 * 16 + 49) := by
    have h := gWordAt_pMoveReg_dst rf4 ⟨15, 12⟩ 24 (by omega)
    simpa [show 12 * 16 + 1 + 2 * 24 = 12 * 16 + 49 by omega] using h
  rw [h2]
  have h3 : gWordAt rf4 (12 * 16 + 49) = rf4 15 0 >>> 16 := by
    unfold gWordAt
    rw [show (12 * 16 + 49) / 16 = 15 by omega,
        show (12 * 16 + 49) % 16 = 1 by omega]
    exact wordAt_odd rf4 15 0
  rw [h3]
  have h4 : rf4 15 0 >>> 16 = rf3 32 1 >>> 16 := by
    have hm : gWordAt rf4 (15 * 16 + 1) = gWordAt rf3 (30 * 16 + 35) := by
      have h := gWordAt_pMoveReg_dst rf3 ⟨14, 30⟩ 17 (by omega)
      simpa [show 30 * 16 + 1 + 2 * 17 = 30 * 16 + 35 by omega] using h
    have hw : gWordAt rf4 (15 * 16 + 1) = rf4 15 0 >>> 16 := by
      unfold gWordAt
      rw [show (15 * 16 + 1) / 16 = 15 by omega,
          show (15 * 16 + 1) % 16 = 1 by omega]
      exact wordAt_odd rf4 15 0
    have hw3 : gWordAt rf3 (30 * 16 + 35) = rf3 32 1 >>> 16 := by
      unfold gWordAt
      rw [show (30 * 16 + 35) / 16 = 32 by omega,
          show (30 * 16 + 35) % 16 = 3 by omega]
      exact wordAt_odd rf3 32 1
    rw [← hw, hm, hw3]
  rw [h4]
  have hA2 : pAddStep rf2 32 32 32 1 = rf2 32 1 + 0x8000 := by
    have h := pAddStep_value rf2 32 32 1 (by omega)
    simpa [show 32 + 1 / 8 = 32 by omega, show 1 % 8 = 1 by omega] using h
  have hA1 : pAddStep rf1 31 12 32 1 = rf1 13 1 + 0x8000 := by
    have h := pAddStep_value rf1 31 12 9 (by omega)
    simpa [show 31 + 9 / 8 = 32 by omega, show 9 % 8 = 1 by omega] using h
  have hE : pExpStep model rf 13 10 13 1 = model.expFun (rf 10 1) := by
    have h := pExpStep_value model rf 13 10 1 (by omega)
    simpa [show 13 + 1 / 8 = 13 by omega, show 1 % 8 = 1 by omega] using h
  change pAddStep rf2 32 32 32 1 >>> 16 =
    ((model.expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16
  rw [hA2]
  change (rf2 32 1 + 0x8000) >>> 16 =
    ((model.expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16
  change (pAddStep rf1 31 12 32 1 + 0x8000) >>> 16 =
    ((model.expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16
  rw [hA1]
  change ((rf1 13 1 + 0x8000) + 0x8000) >>> 16 =
    ((model.expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16
  change ((pExpStep model rf 13 10 13 1 + 0x8000) + 0x8000) >>> 16 =
    ((model.expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16
  rw [hE]

end IntelGpu
