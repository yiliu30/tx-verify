-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpChain

@[expose] public section

/-!
# Generic exp -> add -> move chain and instantiations

`exp_add_move_chain` parameterizes the stage-309 value chain by the exp
destination/source, the add destination, and the move destination. The add
reads the exp destination and the move reads the add destination, so each
instance yields `(expFun source + 0x8000) >>> 16` at the MUFU source lane.

Four instances are recorded (PCs 1375/1378/1381, 1318/1388/1394,
1323/1376/1389, 1308/1379/1390), with census checks against the parsed exp,
add and move lists.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
/-- Generic exp -> add 0x8000 -> repack chain for lane `l < 16`. -/
theorem exp_add_move_chain (model : MufuModel) (rf : RegFile)
    (eDst eSrc aDst mDst l : Nat) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep (pExpStep model rf eDst eSrc) aDst eDst) ⟨mDst, aDst⟩)
        (mDst * 16 + l) =
      (model.expFun (rf (eSrc + l / 8) (l % 8)) + 0x8000) >>> 16 := by
  have hmov : gWordAt (pMoveReg (pAddStep (pExpStep model rf eDst eSrc) aDst eDst) ⟨mDst, aDst⟩)
        (mDst * 16 + l) =
      gWordAt (pAddStep (pExpStep model rf eDst eSrc) aDst eDst) (aDst * 16 + (1 + 2 * l)) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf eDst eSrc) aDst eDst)
      ⟨mDst, aDst⟩ l (by omega)
    simpa [show aDst * 16 + (1 + 2 * l) = aDst * 16 + 1 + 2 * l by omega] using h
  rw [hmov]
  have hodd : gWordAt (pAddStep (pExpStep model rf eDst eSrc) aDst eDst)
        (aDst * 16 + (1 + 2 * l)) =
      wordAt (pAddStep (pExpStep model rf eDst eSrc) aDst eDst)
        (aDst + l / 8) (2 * (l % 8) + 1) := by
    unfold gWordAt
    rw [show (aDst * 16 + (1 + 2 * l)) / 16 = aDst + l / 8 by omega,
        show (aDst * 16 + (1 + 2 * l)) % 16 = 2 * (l % 8) + 1 by omega]
  rw [hodd, wordAt_odd]
  rw [pAddStep_value (pExpStep model rf eDst eSrc) aDst eDst l hl]
  rw [pExpStep_value model rf eDst eSrc l hl]

/-- PC 1318 exp -> 1388 add -> 1394 repack. -/
theorem exp1318_add1388_mov1394 (model : MufuModel) (rf : RegFile) (l : Nat) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 29 41) 30 29) ⟨14, 30⟩) (14 * 16 + l) =
      (model.expFun (rf (41 + l / 8) (l % 8)) + 0x8000) >>> 16 :=
  exp_add_move_chain model rf 29 41 30 14 l hl

/-- PC 1323 exp -> 1376 add -> 1389 repack. -/
theorem exp1323_add1376_mov1389 (model : MufuModel) (rf : RegFile) (l : Nat) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 44 8) 14 44) ⟨21, 14⟩) (21 * 16 + l) =
      (model.expFun (rf (8 + l / 8) (l % 8)) + 0x8000) >>> 16 :=
  exp_add_move_chain model rf 44 8 14 21 l hl

/-- PC 1308 exp -> 1379 add -> 1390 repack. -/
theorem exp1308_add1379_mov1390 (model : MufuModel) (rf : RegFile) (l : Nat) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + l) =
      (model.expFun (rf (10 + l / 8) (l % 8)) + 0x8000) >>> 16 :=
  exp_add_move_chain model rf 45 10 18 25 l hl

/-- The four recorded chains. -/
def prefillSimpleChains : List (Nat × Nat × Nat × Nat) :=
  [(7, 7, 7, 17), (29, 41, 30, 14), (44, 8, 14, 21), (45, 10, 18, 25)]

set_option maxRecDepth 1000000 in
/-- The producers of the four chains are in the parsed exp spec list. -/
theorem prefillSimpleChains_specs :
    [(1375, 7, 7), (1318, 29, 41), (1323, 44, 8), (1308, 45, 10)].all
      (fun p => prefillAExpSpecs.contains ⟨p.1, p.2.1, p.2.2⟩) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- The add and move PCs of the four chains are in the parsed dump lists. -/
theorem prefillSimpleChains_pcs :
    ([1378, 1388, 1376, 1379].all (fun pc => prefillHalfUpAddPcs.contains pc) &&
     [1381, 1394, 1389, 1390].all (fun pc => prefillPWordMovePcs.contains pc)) = true := by
  decide

end IntelGpu
