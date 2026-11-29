-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRows1824

@[expose] public section

/-!
# Move-plus-add chains: rows 25 and 30

Two more clusters (16 words):

* `r25` lanes 0-3: move 1390 (`r25 <- r18`), add 1379 (`r18 <- r45`);
  half-up of `rf 45 l` (`row25deep`).
* `r30` lanes 0-7: move 1391 (`r29 <- r22`), add 1373 (`r23 <- r35`);
  the relative lane is `16 + l`, so lane `l` reads dword `(24, l)` of the
  add's window, i.e. `rf 36 l` (`row30deep`).

A verified census (exp chains 56, mad chains 8, stage 337 56 with 40 of
them already in those sets, stage 338 64, this stage 16) gives 160 of the
182 depth-1 words covered; the 22 remaining are fragments at r14/r16/r25/
r29/r30.
-/

namespace IntelGpu

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem row25deep (rf : RegFile) (l : Nat) (hl : l < 4) :
    gWordAt (pMoveReg (pAddStep rf 18 45) ⟨25, 18⟩) (25 * 16 + l) =
      (rf 45 l + 0x8000) >>> 16 := by
  have h := move_pAddStep_word rf 25 18 18 45 l (by omega) (by omega) (by omega)
  rw [show (18 + l / 8 - 18) * 8 + l % 8 = l by omega,
      show 45 + l / 8 = 45 by omega, show l % 8 = l by omega] at h
  exact h

theorem row30deep (rf : RegFile) (l : Nat) (hl : l < 8) :
    gWordAt (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) (30 * 16 + l) =
      (rf 36 l + 0x8000) >>> 16 := by
  have hd : (16 + l) / 8 = 2 := by omega
  have hm : (16 + l) % 8 = l := by omega
  have h := move_pAddStep_word rf 29 22 23 35 (16 + l) (by omega)
    (by rw [hd]; omega) (by rw [hd]; omega)
  rw [hd, hm, show 29 * 16 + (16 + l) = 30 * 16 + l by omega] at h
  rw [show (22 + 2 - 23) * 8 + l = 8 + l by omega,
      show 35 + (8 + l) / 8 = 36 by omega, show (8 + l) % 8 = l by omega] at h
  exact h
/-- The 16 words of this stage. -/
theorem rows2530_value (rf : RegFile) :
    (∀ l, l < 4 →
      gWordAt (pMoveReg (pAddStep rf 18 45) ⟨25, 18⟩) (25 * 16 + l) =
        (rf 45 l + 0x8000) >>> 16) ∧
    (∀ l, l < 8 →
      gWordAt (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) (30 * 16 + l) =
        (rf 36 l + 0x8000) >>> 16) :=
  ⟨row25deep rf, row30deep rf⟩

set_option maxRecDepth 1000000 in
/-- The 16 words are exactly depth-1 census entries. -/
theorem rows2530_depth :
    ((List.range 4).all (fun l => addDepth (11 * 16 + l) == 1)) = true ∧
    ((List.range 8).all (fun l => addDepth (16 * 16 + l) == 1)) = true := by
  decide

end IntelGpu
