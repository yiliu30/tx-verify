-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRows2530

@[expose] public section

/-!
# Two-move fragments at r14 and r16

Two of the remaining depth-1 fragments need two moves before their add:

* `r14` lanes 0-3: move 1394 (`r14 <- r30`), move 1391 (`r29 <- r22`),
  add 1373 (`r23 <- r35`); lane `l` lands on dword `(24, 1+2l)` and reads
  `rf 36 (1+2l)` (`row14frag`).
* `r16` lanes 4-7: move 1399 (`r15 <- r12`), move 1394 (`r14 <- r30`),
  add 1388 (`r30 <- r29`); lane `l` lands on dword `(31, 2l-7)` and reads
  `rf 30 (2l-7)` (`row16frag`).

The remaining depth-1 fragments (r14 lanes 4/6/7, r16 lanes 0/1/3, r29
lanes 4-7, r30 lanes 8/9/12-15) need three-move chains or packed reads, and
the eight load words (r25 lanes 4-7 and four more) are the PC 1367 spill
reloads rather than half-up results.
-/

namespace IntelGpu

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem row14frag (rf : RegFile) (l : Nat) (hl : l < 4) :
    gWordAt (pMoveReg (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) ⟨14, 30⟩) (14 * 16 + l) =
      (rf 36 (1 + 2 * l) + 0x8000) >>> 16 := by
  have hm1 : gWordAt (pMoveReg (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) ⟨14, 30⟩) (14 * 16 + l) =
      gWordAt (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) (30 * 16 + (1 + 2 * l)) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) ⟨14, 30⟩ l (by omega)
    simpa [Nat.add_assoc, show 30 * 16 + (1 + 2 * l) = 481 + 2 * l by omega] using h
  rw [hm1]
  have hm2 : gWordAt (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) (30 * 16 + (1 + 2 * l)) =
      gWordAt (pAddStep rf 23 35) (22 * 16 + (1 + 2 * (17 + 2 * l))) := by
    have h := gWordAt_pMoveReg_dst (pAddStep rf 23 35) ⟨29, 22⟩ (17 + 2 * l) (by omega)
    have hi : 29 * 16 + (17 + 2 * l) = 30 * 16 + (1 + 2 * l) := by omega
    rw [hi] at h
    simpa [show 352 + (1 + 2 * (17 + 2 * l)) = 353 + 2 * (17 + 2 * l) by omega] using h
  rw [hm2]
  have hodd : gWordAt (pAddStep rf 23 35) (22 * 16 + (1 + 2 * (17 + 2 * l))) =
      (pAddStep rf 23 35) 24 (1 + 2 * l) >>> 16 := by
    unfold gWordAt
    rw [show (22 * 16 + (1 + 2 * (17 + 2 * l))) / 16 = 24 by omega,
        show (22 * 16 + (1 + 2 * (17 + 2 * l))) % 16 = 2 * (1 + 2 * l) + 1 by omega]
    exact wordAt_odd _ 24 (1 + 2 * l)
  rw [hodd]
  have hA : (pAddStep rf 23 35) 24 (1 + 2 * l) = rf 36 (1 + 2 * l) + 0x8000 := by
    have h := pAddStep_value rf 23 35 (9 + 2 * l) (by omega)
    rw [show 23 + (9 + 2 * l) / 8 = 24 by omega,
        show (9 + 2 * l) % 8 = 1 + 2 * l by omega,
        show 35 + (9 + 2 * l) / 8 = 36 by omega] at h
    exact h
  rw [hA]

theorem row16frag (rf : RegFile) (l : Nat) (h4 : 4 ≤ l) (hl : l < 8) :
    gWordAt (pMoveReg (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩) ⟨15, 12⟩) (16 * 16 + l) =
      (rf 30 (2 * l - 7) + 0x8000) >>> 16 := by
  have hm1 : gWordAt (pMoveReg (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩) ⟨15, 12⟩)
        (16 * 16 + l) =
      gWordAt (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩) (12 * 16 + (1 + 2 * (16 + l))) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩)
      ⟨15, 12⟩ (16 + l) (by omega)
    simpa [show 15 * 16 + (16 + l) = 16 * 16 + l by omega,
      show 192 + (1 + 2 * (16 + l)) = 193 + 2 * (16 + l) by omega] using h
  rw [hm1]
  have hm2 : gWordAt (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩) (12 * 16 + (1 + 2 * (16 + l))) =
      gWordAt (pAddStep rf 30 29) (30 * 16 + (1 + 2 * (2 * l + 1))) := by
    have h := gWordAt_pMoveReg_dst (pAddStep rf 30 29) ⟨14, 30⟩ (2 * l + 1) (by omega)
    have hi : 14 * 16 + (2 * l + 1) = 12 * 16 + (1 + 2 * (16 + l)) := by omega
    rw [hi] at h
    simpa [show 480 + (1 + 2 * (2 * l + 1)) = 481 + 2 * (2 * l + 1) by omega] using h
  rw [hm2]
  have hodd : gWordAt (pAddStep rf 30 29) (30 * 16 + (1 + 2 * (2 * l + 1))) =
      (pAddStep rf 30 29) 31 (2 * l - 7) >>> 16 := by
    unfold gWordAt
    rw [show (30 * 16 + (1 + 2 * (2 * l + 1))) / 16 = 31 by omega,
        show (30 * 16 + (1 + 2 * (2 * l + 1))) % 16 = 2 * (2 * l - 7) + 1 by omega]
    exact wordAt_odd _ 31 (2 * l - 7)
  rw [hodd]
  have hA : (pAddStep rf 30 29) 31 (2 * l - 7) = rf 30 (2 * l - 7) + 0x8000 := by
    have h := pAddStep_value rf 30 29 (8 + (2 * l - 7)) (by omega)
    rw [show 30 + (8 + (2 * l - 7)) / 8 = 31 by omega,
        show (8 + (2 * l - 7)) % 8 = 2 * l - 7 by omega,
        show 29 + (8 + (2 * l - 7)) / 8 = 30 by omega] at h
    exact h
  rw [hA]
/-- The two fragments of this stage. -/
theorem frags_value (rf : RegFile) :
    (∀ l, l < 4 →
      gWordAt (pMoveReg (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) ⟨14, 30⟩) (14 * 16 + l) =
        (rf 36 (1 + 2 * l) + 0x8000) >>> 16) ∧
    (∀ l, 4 ≤ l → l < 8 →
      gWordAt (pMoveReg (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩) ⟨15, 12⟩) (16 * 16 + l) =
        (rf 30 (2 * l - 7) + 0x8000) >>> 16) :=
  ⟨row14frag rf, row16frag rf⟩

set_option maxRecDepth 1000000 in
/-- The two fragments are depth-1 census entries. -/
theorem frags_depth :
    ((List.range 4).all (fun l => addDepth l == 1)) = true ∧
    ((List.range 4).all (fun l => addDepth (2 * 16 + 4 + l) == 1)) = true := by
  decide

end IntelGpu
