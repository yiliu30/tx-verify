-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpChain2

@[expose] public section

/-!
# The row-19 double-add chains

Sixteen A-window words in `r19` come from one chain:

add 1352 (`r31 <- r12`), add 1353 (`r33 <- r17`), add 1384 (`r32 <- r32`),
move 1396 (`r19 <- r32`).

Lanes 0-7 read the incoming `r13` window through add 1352; lanes 8-15 read
the incoming `r17` window through add 1353. In both halves the final word is
two half-ups away from the pre-block register value:

* `gWordAt row19Final (19*16 + l) = ((rf 13 l + 0x8000) + 0x8000) >>> 16`
  for `l < 8`;
* `... = ((rf 17 (l-8) + 0x8000) + 0x8000) >>> 16` for `8 ≤ l < 16`.

`row19_depth` confirms these sixteen words are exactly the row-19 entries of
the depth-2 census.
-/

namespace IntelGpu

/-- The two producer adds of the row-19 chain, in program order. -/
def row19Mid (rf : RegFile) : RegFile :=
  pAddStep (pAddStep rf 31 12) 33 17

/-- The double add, the in-place add 1384 and the move 1396 into `r19`. -/
def row19Final (rf : RegFile) : RegFile :=
  pMoveReg (pAddStep (row19Mid rf) 32 32) ⟨19, 32⟩

theorem row19_lo (rf : RegFile) (l : Nat) (hl : l < 8) :
    gWordAt (row19Final rf) (19 * 16 + l) =
      ((rf 13 l + 0x8000) + 0x8000) >>> 16 := by
  have hmov : gWordAt (row19Final rf) (19 * 16 + l) =
      gWordAt (pAddStep (row19Mid rf) 32 32) (32 * 16 + 1 + 2 * l) :=
    gWordAt_pMoveReg_dst _ ⟨19, 32⟩ l (by omega)
  rw [hmov]
  have hw : gWordAt (pAddStep (row19Mid rf) 32 32) (32 * 16 + 1 + 2 * l) =
      wordAt (pAddStep (row19Mid rf) 32 32) 32 (1 + 2 * l) := by
    unfold gWordAt
    rw [show (32 * 16 + 1 + 2 * l) / 16 = 32 by omega,
        show (32 * 16 + 1 + 2 * l) % 16 = 1 + 2 * l by omega]
  rw [hw]
  have hodd : wordAt (pAddStep (row19Mid rf) 32 32) 32 (1 + 2 * l) =
      pAddStep (row19Mid rf) 32 32 32 l >>> 16 := by
    rw [show 1 + 2 * l = 2 * l + 1 by omega]
    exact wordAt_odd _ 32 l
  rw [hodd]
  have hA2 : pAddStep (row19Mid rf) 32 32 32 l =
      row19Mid rf 32 l + 0x8000 := by
    have h := pAddStep_value (row19Mid rf) 32 32 l (by omega)
    rw [show 32 + l / 8 = 32 by omega, show l % 8 = l by omega] at h
    exact h
  rw [hA2]
  have hA1 : row19Mid rf 32 l = pAddStep rf 31 12 32 l := rfl
  rw [hA1]
  have hA1' : pAddStep rf 31 12 32 l = rf 13 l + 0x8000 := by
    have h := pAddStep_value rf 31 12 (8 + l) (by omega)
    rw [show 31 + (8 + l) / 8 = 32 by omega,
        show (8 + l) % 8 = l by omega,
        show 12 + (8 + l) / 8 = 13 by omega] at h
    exact h
  rw [hA1']

theorem row19_hi (rf : RegFile) (l : Nat) (h8 : 8 ≤ l) (h16 : l < 16) :
    gWordAt (row19Final rf) (19 * 16 + l) =
      ((rf 17 (l - 8) + 0x8000) + 0x8000) >>> 16 := by
  have hmov : gWordAt (row19Final rf) (19 * 16 + l) =
      gWordAt (pAddStep (row19Mid rf) 32 32) (32 * 16 + 1 + 2 * l) :=
    gWordAt_pMoveReg_dst _ ⟨19, 32⟩ l (by omega)
  rw [hmov]
  have hw : gWordAt (pAddStep (row19Mid rf) 32 32) (32 * 16 + 1 + 2 * l) =
      wordAt (pAddStep (row19Mid rf) 32 32) 33 (1 + 2 * l - 16) := by
    unfold gWordAt
    rw [show (32 * 16 + 1 + 2 * l) / 16 = 33 by omega,
        show (32 * 16 + 1 + 2 * l) % 16 = 1 + 2 * l - 16 by omega]
  rw [hw]
  have hodd : wordAt (pAddStep (row19Mid rf) 32 32) 33 (1 + 2 * l - 16) =
      pAddStep (row19Mid rf) 32 32 33 (l - 8) >>> 16 := by
    rw [show 1 + 2 * l - 16 = 2 * (l - 8) + 1 by omega]
    exact wordAt_odd _ 33 (l - 8)
  rw [hodd]
  have hA2 : pAddStep (row19Mid rf) 32 32 33 (l - 8) =
      row19Mid rf 33 (l - 8) + 0x8000 := by
    have h := pAddStep_value (row19Mid rf) 32 32 (8 + (l - 8)) (by omega)
    rw [show 32 + (8 + (l - 8)) / 8 = 33 by omega,
        show (8 + (l - 8)) % 8 = l - 8 by omega] at h
    exact h
  rw [hA2]
  have hA1' : row19Mid rf 33 (l - 8) = (pAddStep rf 31 12) 17 (l - 8) + 0x8000 := by
    have h := pAddStep_value (pAddStep rf 31 12) 33 17 (l - 8) (by omega)
    rw [show 33 + (l - 8) / 8 = 33 by omega, show (l - 8) % 8 = l - 8 by omega,
        show 17 + (l - 8) / 8 = 17 by omega] at h
    exact h
  rw [hA1']
  have hframe : pAddStep rf 31 12 17 (l - 8) = rf 17 (l - 8) := by
    unfold pAddStep
    have hnot : ¬ (31 ≤ 17 ∧ 17 < 31 + 2 ∧ l - 8 < 8) := by omega
    simp [hnot]
  rw [hframe]

/-- The sixteen row-19 words, in both halves. -/
theorem row19_value (rf : RegFile) :
    (∀ l, l < 8 →
      gWordAt (row19Final rf) (19 * 16 + l) =
        ((rf 13 l + 0x8000) + 0x8000) >>> 16) ∧
    (∀ l, 8 ≤ l → l < 16 →
      gWordAt (row19Final rf) (19 * 16 + l) =
        ((rf 17 (l - 8) + 0x8000) + 0x8000) >>> 16) :=
  ⟨row19_lo rf, row19_hi rf⟩

set_option maxRecDepth 1000000 in
/-- The row-19 A-window words are exactly the depth-2 entries of that row. -/
theorem row19_depth : (List.range 16).all (fun l => addDepth (5 * 16 + l) == 2) = true := by
  decide

end IntelGpu
