-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPDeep3

@[expose] public section

/-!
# Move-plus-add chains: the first depth-1 clusters

Most of the remaining depth-1 A-window words are one half-up applied to the
high half of a dword that a single move reads. `move_pAddStep_word` proves
the generic shape: for a move `⟨md, ms⟩` over `pAddStep rf ad as`, lane `l`
reads dword `(ms + l/8, l%8)` of the add and takes its high half.

Five clusters follow directly:

* `r21` all 16 lanes: move 1389 (`r21 <- r14`), add 1376 (`r14 <- r44`);
  half-up of `rf (44 + l/8) (l%8)` (`row21deep`).
* `r27` all 16 lanes: move 1393 (`r27 <- r40`), add 1387 (`r40 <- r48`);
  half-up of `rf (48 + l/8) (l%8)` (`row27deep`).
* `r14` lanes 8-15: move 1394 (`r14 <- r30`), add 1388 (`r30 <- r29`);
  half-up of `rf 30 (l-8)` (`row14high`).
* `r15` lanes 0-7: move 1399 (`r15 <- r12`), add 1362 (`r11 <- r8`);
  half-up of `rf 9 l` (`row15low`).
* `r15` lanes 8-15: move 1399 (`r15 <- r12`), add 1360 (`r13 <- r10`);
  half-up of `rf 10 (l-8)` (`row15high`).

`moveAdd_depth` pins the 56 words to the depth-1 census.
-/

namespace IntelGpu

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem move_pAddStep_word (rf : RegFile) (md ms ad as l : Nat) (hl : l < 32)
    (hlo : ad ≤ ms + l / 8) (hhi : ms + l / 8 < ad + 2) :
    gWordAt (pMoveReg (pAddStep rf ad as) ⟨md, ms⟩) (md * 16 + l) =
      (rf (as + ((ms + l / 8 - ad) * 8 + l % 8) / 8)
          (((ms + l / 8 - ad) * 8 + l % 8) % 8) + 0x8000) >>> 16 := by
  have hmov : gWordAt (pMoveReg (pAddStep rf ad as) ⟨md, ms⟩) (md * 16 + l) =
      gWordAt (pAddStep rf ad as) (ms * 16 + (1 + 2 * l)) := by
    have h := gWordAt_pMoveReg_dst (pAddStep rf ad as) ⟨md, ms⟩ l (by omega)
    simpa [Nat.add_assoc] using h
  rw [hmov]
  have hw : gWordAt (pAddStep rf ad as) (ms * 16 + (1 + 2 * l)) =
      wordAt (pAddStep rf ad as) (ms + l / 8) (2 * (l % 8) + 1) := by
    unfold gWordAt
    rw [show (ms * 16 + (1 + 2 * l)) / 16 = ms + l / 8 by omega,
        show (ms * 16 + (1 + 2 * l)) % 16 = 2 * (l % 8) + 1 by omega]
  rw [hw, wordAt_odd]
  have hval := pAddStep_value rf ad as ((ms + l / 8 - ad) * 8 + l % 8) (by omega)
  rw [show ad + ((ms + l / 8 - ad) * 8 + l % 8) / 8 = ms + l / 8 by omega,
      show ((ms + l / 8 - ad) * 8 + l % 8) % 8 = l % 8 by omega] at hval
  rw [show ((ms + l / 8 - ad) * 8 + l % 8) % 8 = l % 8 by omega]
  exact congrArg (fun x : Word => x >>> 16) hval

theorem row21deep (rf : RegFile) (l : Nat) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep rf 14 44) ⟨21, 14⟩) (21 * 16 + l) =
      (rf (44 + l / 8) (l % 8) + 0x8000) >>> 16 := by
  have h := move_pAddStep_word rf 21 14 14 44 l (by omega) (by omega) (by omega)
  rw [show (14 + l / 8 - 14) * 8 + l % 8 = l by omega] at h
  exact h

theorem row27deep (rf : RegFile) (l : Nat) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep rf 40 48) ⟨27, 40⟩) (27 * 16 + l) =
      (rf (48 + l / 8) (l % 8) + 0x8000) >>> 16 := by
  have h := move_pAddStep_word rf 27 40 40 48 l (by omega) (by omega) (by omega)
  rw [show (40 + l / 8 - 40) * 8 + l % 8 = l by omega] at h
  exact h

theorem row14high (rf : RegFile) (l : Nat) (h8 : 8 ≤ l) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩) (14 * 16 + l) =
      (rf 30 (l - 8) + 0x8000) >>> 16 := by
  have h := move_pAddStep_word rf 14 30 30 29 l (by omega) (by omega) (by omega)
  rw [show (30 + l / 8 - 30) * 8 + l % 8 = l by omega,
      show 29 + l / 8 = 30 by omega, show l % 8 = l - 8 by omega] at h
  exact h

theorem row15low (rf : RegFile) (l : Nat) (hl : l < 8) :
    gWordAt (pMoveReg (pAddStep rf 11 8) ⟨15, 12⟩) (15 * 16 + l) =
      (rf 9 l + 0x8000) >>> 16 := by
  have h := move_pAddStep_word rf 15 12 11 8 l (by omega) (by omega) (by omega)
  rw [show (12 + l / 8 - 11) * 8 + l % 8 = 8 + l by omega,
      show 8 + (8 + l) / 8 = 9 by omega, show (8 + l) % 8 = l by omega] at h
  exact h

theorem row15high (rf : RegFile) (l : Nat) (h8 : 8 ≤ l) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep rf 13 10) ⟨15, 12⟩) (15 * 16 + l) =
      (rf 10 (l - 8) + 0x8000) >>> 16 := by
  have h := move_pAddStep_word rf 15 12 13 10 l (by omega) (by omega) (by omega)
  rw [show (12 + l / 8 - 13) * 8 + l % 8 = l - 8 by omega,
      show 10 + (l - 8) / 8 = 10 by omega, show (l - 8) % 8 = l - 8 by omega] at h
  exact h
/-- The 56 words of this stage. -/
theorem moveAdd_value (rf : RegFile) :
    (∀ l, l < 16 →
      gWordAt (pMoveReg (pAddStep rf 14 44) ⟨21, 14⟩) (21 * 16 + l) =
        (rf (44 + l / 8) (l % 8) + 0x8000) >>> 16) ∧
    (∀ l, l < 16 →
      gWordAt (pMoveReg (pAddStep rf 40 48) ⟨27, 40⟩) (27 * 16 + l) =
        (rf (48 + l / 8) (l % 8) + 0x8000) >>> 16) ∧
    (∀ l, 8 ≤ l → l < 16 →
      gWordAt (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩) (14 * 16 + l) =
        (rf 30 (l - 8) + 0x8000) >>> 16) ∧
    (∀ l, l < 8 →
      gWordAt (pMoveReg (pAddStep rf 11 8) ⟨15, 12⟩) (15 * 16 + l) =
        (rf 9 l + 0x8000) >>> 16) ∧
    (∀ l, 8 ≤ l → l < 16 →
      gWordAt (pMoveReg (pAddStep rf 13 10) ⟨15, 12⟩) (15 * 16 + l) =
        (rf 10 (l - 8) + 0x8000) >>> 16) :=
  ⟨row21deep rf, row27deep rf, row14high rf, row15low rf, row15high rf⟩

set_option maxRecDepth 1000000 in
/-- The 56 words are exactly depth-1 census entries. -/
theorem moveAdd_depth :
    ((List.range 16).all (fun l => addDepth (7 * 16 + l) == 1)) = true ∧
    ((List.range 16).all (fun l => addDepth (13 * 16 + l) == 1)) = true ∧
    ((List.range 8).all (fun l => addDepth (8 + l) == 1)) = true ∧
    ((List.range 8).all (fun l => addDepth (16 + l) == 1)) = true ∧
    ((List.range 8).all (fun l => addDepth (24 + l) == 1)) = true := by
  decide

end IntelGpu
