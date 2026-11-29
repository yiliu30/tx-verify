-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPMoveAdd

@[expose] public section

/-!
# Move-plus-add chains: rows 18, 20, 22, 24

Four more full rows (64 words), each a half-up of a pre-block window:

* `r18` lanes 0-7: move 1395 (`r18 <- r34`), add 1353 (`r33 <- r17`) ->
  `rf 18 l` (`row18lo`); lanes 8-15: add 1382 (`r35 <- r30`) ->
  `rf 30 (l-8)` (`row18hi`).
* `r20` lanes 0-7: move 1396 (`r19 <- r32`), add 1353 -> `rf 18 l`
  (`row20lo`); lanes 8-15: add 1382 -> `rf 30 (l-8)` (`row20hi`).
* `r22` lanes 0-7: move 1397 (`r22 <- r38`), add 1345 (`r37 <- r21`) ->
  `rf 22 l` (`row22lo`); lanes 8-15: add 1344 (`r39 <- r34`) ->
  `rf 34 (l-8)` (`row22hi`).
* `r24` lanes 0-7: move 1398 (`r23 <- r36`), add 1345 -> `rf 22 l`
  (`row24lo`); lanes 8-15: add 1344 -> `rf 34 (l-8)` (`row24hi`).

The relative lane index is `l` when the move writes the row itself and
`16 + l` when it writes the row below (rows 20 and 24), which is why the
generic lemma allows `l < 32`.

The 64 words are disjoint from the simple-chain census.
-/

namespace IntelGpu

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem row18lo (rf : RegFile) (l : Nat) (hl : l < 8) :
    gWordAt (pMoveReg (pAddStep rf 33 17) ⟨18, 34⟩) (18 * 16 + l) =
      (rf 18 (l) + 0x8000) >>> 16 := by

  have h := move_pAddStep_word rf 18 34 33 17 l (by omega) (by omega) (by omega)
  rw [show (34 + l / 8 - 33) * 8 + l % 8 = 8 + l by omega,
      show 17 + (8 + l) / 8 = 18 by omega,
      show (8 + l) % 8 = l by omega] at h
  exact h

theorem row18hi (rf : RegFile) (l : Nat) (h8 : 8 ≤ l) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep rf 35 30) ⟨18, 34⟩) (18 * 16 + l) =
      (rf 30 (l - 8) + 0x8000) >>> 16 := by

  have h := move_pAddStep_word rf 18 34 35 30 l (by omega) (by omega) (by omega)
  rw [show (34 + l / 8 - 35) * 8 + l % 8 = l - 8 by omega,
      show 30 + (l - 8) / 8 = 30 by omega,
      show (l - 8) % 8 = l - 8 by omega] at h
  exact h

theorem row20lo (rf : RegFile) (l : Nat) (hl : l < 8) :
    gWordAt (pMoveReg (pAddStep rf 33 17) ⟨19, 32⟩) (20 * 16 + l) =
      (rf 18 (l) + 0x8000) >>> 16 := by
  have hd : (16 + l) / 8 = 2 := by omega
  have hm : (16 + l) % 8 = l := by omega
  have h := move_pAddStep_word rf 19 32 33 17 (16 + l) (by omega)
    (by rw [hd]; omega) (by rw [hd]; omega)
  rw [hd, hm, show 19 * 16 + (16 + l) = 20 * 16 + l by omega] at h
  rw [show (32 + 2 - 33) * 8 + l = 8 + l by omega,
      show 17 + (8 + l) / 8 = 18 by omega,
      show (8 + l) % 8 = l by omega] at h
  exact h

theorem row20hi (rf : RegFile) (l : Nat) (h8 : 8 ≤ l) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep rf 35 30) ⟨19, 32⟩) (20 * 16 + l) =
      (rf 30 (l - 8) + 0x8000) >>> 16 := by
  have hd : (16 + l) / 8 = 3 := by omega
  have hm : (16 + l) % 8 = l - 8 := by omega
  have h := move_pAddStep_word rf 19 32 35 30 (16 + l) (by omega)
    (by rw [hd]; omega) (by rw [hd]; omega)
  rw [hd, hm, show 19 * 16 + (16 + l) = 20 * 16 + l by omega] at h
  rw [show (32 + 3 - 35) * 8 + (l - 8) = l - 8 by omega,
      show 30 + (l - 8) / 8 = 30 by omega,
      show (l - 8) % 8 = l - 8 by omega] at h
  exact h

theorem row22lo (rf : RegFile) (l : Nat) (hl : l < 8) :
    gWordAt (pMoveReg (pAddStep rf 37 21) ⟨22, 38⟩) (22 * 16 + l) =
      (rf 22 (l) + 0x8000) >>> 16 := by

  have h := move_pAddStep_word rf 22 38 37 21 l (by omega) (by omega) (by omega)
  rw [show (38 + l / 8 - 37) * 8 + l % 8 = 8 + l by omega,
      show 21 + (8 + l) / 8 = 22 by omega,
      show (8 + l) % 8 = l by omega] at h
  exact h

theorem row22hi (rf : RegFile) (l : Nat) (h8 : 8 ≤ l) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep rf 39 34) ⟨22, 38⟩) (22 * 16 + l) =
      (rf 34 (l - 8) + 0x8000) >>> 16 := by

  have h := move_pAddStep_word rf 22 38 39 34 l (by omega) (by omega) (by omega)
  rw [show (38 + l / 8 - 39) * 8 + l % 8 = l - 8 by omega,
      show 34 + (l - 8) / 8 = 34 by omega,
      show (l - 8) % 8 = l - 8 by omega] at h
  exact h

theorem row24lo (rf : RegFile) (l : Nat) (hl : l < 8) :
    gWordAt (pMoveReg (pAddStep rf 37 21) ⟨23, 36⟩) (24 * 16 + l) =
      (rf 22 (l) + 0x8000) >>> 16 := by
  have hd : (16 + l) / 8 = 2 := by omega
  have hm : (16 + l) % 8 = l := by omega
  have h := move_pAddStep_word rf 23 36 37 21 (16 + l) (by omega)
    (by rw [hd]; omega) (by rw [hd]; omega)
  rw [hd, hm, show 23 * 16 + (16 + l) = 24 * 16 + l by omega] at h
  rw [show (36 + 2 - 37) * 8 + l = 8 + l by omega,
      show 21 + (8 + l) / 8 = 22 by omega,
      show (8 + l) % 8 = l by omega] at h
  exact h

theorem row24hi (rf : RegFile) (l : Nat) (h8 : 8 ≤ l) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep rf 39 34) ⟨23, 36⟩) (24 * 16 + l) =
      (rf 34 (l - 8) + 0x8000) >>> 16 := by
  have hd : (16 + l) / 8 = 3 := by omega
  have hm : (16 + l) % 8 = l - 8 := by omega
  have h := move_pAddStep_word rf 23 36 39 34 (16 + l) (by omega)
    (by rw [hd]; omega) (by rw [hd]; omega)
  rw [hd, hm, show 23 * 16 + (16 + l) = 24 * 16 + l by omega] at h
  rw [show (36 + 3 - 39) * 8 + (l - 8) = l - 8 by omega,
      show 34 + (l - 8) / 8 = 34 by omega,
      show (l - 8) % 8 = l - 8 by omega] at h
  exact h
/-- The 64 words of this stage. -/
theorem rows1824_value (rf : RegFile) :
    (∀ l, l < 8 →
      gWordAt (pMoveReg (pAddStep rf 33 17) ⟨18, 34⟩) (18 * 16 + l) =
        (rf 18 l + 0x8000) >>> 16) ∧
    (∀ l, 8 ≤ l → l < 16 →
      gWordAt (pMoveReg (pAddStep rf 35 30) ⟨18, 34⟩) (18 * 16 + l) =
        (rf 30 (l - 8) + 0x8000) >>> 16) ∧
    (∀ l, l < 8 →
      gWordAt (pMoveReg (pAddStep rf 33 17) ⟨19, 32⟩) (20 * 16 + l) =
        (rf 18 l + 0x8000) >>> 16) ∧
    (∀ l, 8 ≤ l → l < 16 →
      gWordAt (pMoveReg (pAddStep rf 35 30) ⟨19, 32⟩) (20 * 16 + l) =
        (rf 30 (l - 8) + 0x8000) >>> 16) ∧
    (∀ l, l < 8 →
      gWordAt (pMoveReg (pAddStep rf 37 21) ⟨22, 38⟩) (22 * 16 + l) =
        (rf 22 l + 0x8000) >>> 16) ∧
    (∀ l, 8 ≤ l → l < 16 →
      gWordAt (pMoveReg (pAddStep rf 39 34) ⟨22, 38⟩) (22 * 16 + l) =
        (rf 34 (l - 8) + 0x8000) >>> 16) ∧
    (∀ l, l < 8 →
      gWordAt (pMoveReg (pAddStep rf 37 21) ⟨23, 36⟩) (24 * 16 + l) =
        (rf 22 l + 0x8000) >>> 16) ∧
    (∀ l, 8 ≤ l → l < 16 →
      gWordAt (pMoveReg (pAddStep rf 39 34) ⟨23, 36⟩) (24 * 16 + l) =
        (rf 34 (l - 8) + 0x8000) >>> 16) :=
  ⟨row18lo rf, row18hi rf, row20lo rf, row20hi rf,
   row22lo rf, row22hi rf, row24lo rf, row24hi rf⟩

set_option maxRecDepth 1000000 in
/-- The 64 words are exactly depth-1 census entries. -/
theorem rows1824_depth :
    ((List.range 16).all (fun l => addDepth (4 * 16 + l) == 1)) = true ∧
    ((List.range 16).all (fun l => addDepth (6 * 16 + l) == 1)) = true ∧
    ((List.range 16).all (fun l => addDepth (8 * 16 + l) == 1)) = true ∧
    ((List.range 16).all (fun l => addDepth (10 * 16 + l) == 1)) = true := by
  decide

end IntelGpu
