-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaPvVState

@[expose] public section

/-!
# The PV phase at the word level

`pvPhaseV_all` states each accumulator as the initial block plus two slabs
whose A functions read the repacked window. This module rewrites both A
functions into the 272-word table: each A element is a BF16 half of a
`pRepackDword`, i.e. a pair of consecutive words of `prefillPvATrace`.
This is the form in which the P value chains plug into the DPAS operands.
-/

namespace IntelGpu

/-- The A function of a slab over the repacked window, in word form. -/
theorem dpasSlab_readA16_pRepack (rf : RegFile) (base : Nat) (B : Nat → Nat → Word)
    (hl : 14 ≤ base) (hh : base + 3 ≤ 30) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    dpasSlab 16 (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) base m' k) B m n =
      dpasSlab 16
        (fun k m' => bf16Half (pRepackDword rf (8 * (base + m' - 14) + k / 2)) k) B m n := by
  refine dpasSlab_congr 16 _ _ _ _ m n ?_ ?_
  · intro k hk
    exact readA16_pRunReg rf base m k (by omega) (by omega) hk
  · intro k hk
    rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv74_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 74 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 74 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv74_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 26 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 18 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv82_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 82 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 82 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv82_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 22 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 14 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv90_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 90 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 90 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv90_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 26 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 18 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv98_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 98 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 98 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv98_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 22 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 14 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv106_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 106 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 106 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv106_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 26 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 18 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv114_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 114 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 114 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv114_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 22 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 14 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv122_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 122 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 122 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv122_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 26 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 18 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv130_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 130 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 130 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv130_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 22 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 14 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv138_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 138 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 138 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv138_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 26 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 18 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv146_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 146 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 146 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv146_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 22 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 14 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv154_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 154 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 154 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv154_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 26 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 18 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv162_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 162 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 162 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv162_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 22 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 14 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv170_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 170 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 170 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv170_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 26 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 18 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv178_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 178 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 178 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv178_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 22 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 14 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv186_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 186 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 186 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv186_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 26 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 18 _ (by omega) (by omega) m n hm hn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv194_phaseV_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 194 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 194 m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' =>
            bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pv194_phaseV rf m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 22 _ (by omega) (by omega) m n hm hn]
  rw [dpasSlab_readA16_pRepack rf 14 _ (by omega) (by omega) m n hm hn]

/-- The whole PV phase at the word level. -/
def PvPhaseWordAll : Prop :=
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 74 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 74 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 46 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 82 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 82 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 46 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 90 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 90 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 54 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 98 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 98 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 54 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 106 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 106 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 46 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 114 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 114 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 46 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 122 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 122 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 54 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 130 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 130 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 54 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 138 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 138 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 46 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 146 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 146 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 46 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 154 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 154 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 54 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 162 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 162 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 54 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 170 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 170 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 46 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 178 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 178 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 46 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 186 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 186 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (26 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 54 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (18 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 194 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 194 m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf 54 k n') m n +
          dpasSlab 16
            (fun k m' =>
              bf16Half (pRepackDword rf (8 * (14 + m' - 14) + k / 2)) k)
            (fun _ _ => 128) m n)

theorem pvPhaseWord_all : PvPhaseWordAll :=
  ⟨pv74_phaseV_repacked, pv82_phaseV_repacked, pv90_phaseV_repacked, pv98_phaseV_repacked,
   pv106_phaseV_repacked, pv114_phaseV_repacked, pv122_phaseV_repacked, pv130_phaseV_repacked,
   pv138_phaseV_repacked, pv146_phaseV_repacked, pv154_phaseV_repacked, pv162_phaseV_repacked,
   pv170_phaseV_repacked, pv178_phaseV_repacked, pv186_phaseV_repacked, pv194_phaseV_repacked⟩

end IntelGpu
