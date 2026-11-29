-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRow16

@[expose] public section

/-!
# The row-29 words: the packed-dword carry case

The last two depth-2 A-window words (`r29` words 2 and 3) come from a
six-event chain:

add 1338 (`r24 <- r47`), move 1361 (`r28 <- r24`), add 1363
(`r10 <- r27`), move 1366 (`r16 <- r10`), move 1389 (`r21 <- r14`), move
1391 (`r29 <- r22`).

Unlike the other rows, the second add reads a **packed dword**: the value
of the pair written by move 1361, not a single 16-bit word. Adding
`0x8000` to that packed pair can therefore carry from the low half into the
high half. The value forms keep the packed pair explicit:

`(((lo &&& M) ||| ((hi &&& M) <<< 16)) + 0x8000) >>> 16`

with `lo = (rf 47 6 + 0x8000) >>> 16`, `hi = (rf 47 7 + 0x8000) >>> 16`
for word 2 and `rf 48 6`/`rf 48 7` for word 3. This is the one place in
the depth-2 set where a plain two-half-up form is not correct.
-/

namespace IntelGpu

def row29Mid (rf : RegFile) : RegFile :=
  pAddStep (pMoveReg (pAddStep rf 24 47) ⟨28, 24⟩) 10 27

def row29Final (rf : RegFile) : RegFile :=
  pMoveReg (pMoveReg (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩) ⟨29, 22⟩

theorem row29_w2 (rf : RegFile) :
    gWordAt (row29Final rf) (29 * 16 + 2) =
      ((((((rf 47 6 + 0x8000) >>> 16) &&& 0xFFFF) |||
            ((((rf 47 7 + 0x8000) >>> 16) &&& 0xFFFF) <<< 16))
          + 0x8000) >>> 16) := by
  dsimp only [row29Final]
  have h1 : gWordAt
        (pMoveReg (pMoveReg (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩) ⟨29, 22⟩)
        (29 * 16 + 2) =
      gWordAt (pMoveReg (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩) (22 * 16 + 5) := by
    have h := gWordAt_pMoveReg_dst
      (pMoveReg (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩) ⟨29, 22⟩ 2 (by omega)
    simpa using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩) (22 * 16 + 5) =
      gWordAt (pMoveReg (row29Mid rf) ⟨16, 10⟩) (16 * 16 + 11) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩ 21 (by omega)
    simpa [show 21 * 16 + 21 = 22 * 16 + 5 by omega,
           show 14 * 16 + 1 + 2 * 21 = 16 * 16 + 11 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (row29Mid rf) ⟨16, 10⟩) (16 * 16 + 11) =
      gWordAt (row29Mid rf) (11 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst (row29Mid rf) ⟨16, 10⟩ 11 (by omega)
    simpa [show 10 * 16 + 1 + 2 * 11 = 11 * 16 + 7 by omega] using h
  rw [h3]
  have h4 : gWordAt (row29Mid rf) (11 * 16 + 7) =
      (pMoveReg (pAddStep rf 24 47) ⟨28, 24⟩ 28 3 + 0x8000) >>> 16 := by
    unfold row29Mid gWordAt
    rw [show (11 * 16 + 7) / 16 = 11 by omega, show (11 * 16 + 7) % 16 = 7 by omega]
    have h := congrArg (fun x : Word => x >>> 16)
      (pAddStep_value (pMoveReg (pAddStep rf 24 47) ⟨28, 24⟩) 10 27 11 (by omega))
    rw [show 10 + 11 / 8 = 11 by omega, show 11 % 8 = 3 by omega,
        show 27 + 11 / 8 = 28 by omega] at h
    exact (wordAt_odd _ 11 3).trans h
  rw [h4]
  have h5 : pMoveReg (pAddStep rf 24 47) ⟨28, 24⟩ 28 3 =
      (gWordAt (pAddStep rf 24 47) (24 * 16 + 13) &&& 0xFFFF) |||
        ((gWordAt (pAddStep rf 24 47) (24 * 16 + 15) &&& 0xFFFF) <<< 16) := by
    unfold pMoveReg
    have hcond : 28 ≤ 28 ∧ 28 < 28 + 2 ∧ 3 < 8 := by omega
    rw [if_pos hcond]
    rfl
  rw [h5]
  have h6 : gWordAt (pAddStep rf 24 47) (24 * 16 + 13) = (rf 47 6 + 0x8000) >>> 16 := by
    unfold gWordAt
    rw [show (24 * 16 + 13) / 16 = 24 by omega, show (24 * 16 + 13) % 16 = 13 by omega]
    have h := congrArg (fun x : Word => x >>> 16) (pAddStep_value rf 24 47 6 (by omega))
    rw [show 24 + 6 / 8 = 24 by omega, show 6 % 8 = 6 by omega,
        show 47 + 6 / 8 = 47 by omega] at h
    exact (wordAt_odd _ 24 6).trans h
  rw [h6]
  have h7 : gWordAt (pAddStep rf 24 47) (24 * 16 + 15) = (rf 47 7 + 0x8000) >>> 16 := by
    unfold gWordAt
    rw [show (24 * 16 + 15) / 16 = 24 by omega, show (24 * 16 + 15) % 16 = 15 by omega]
    have h := congrArg (fun x : Word => x >>> 16) (pAddStep_value rf 24 47 7 (by omega))
    rw [show 24 + 7 / 8 = 24 by omega, show 7 % 8 = 7 by omega,
        show 47 + 7 / 8 = 47 by omega] at h
    exact (wordAt_odd _ 24 7).trans h
  rw [h7]

theorem row29_w3 (rf : RegFile) :
    gWordAt (row29Final rf) (29 * 16 + 3) =
      ((((((rf 48 6 + 0x8000) >>> 16) &&& 0xFFFF) |||
            ((((rf 48 7 + 0x8000) >>> 16) &&& 0xFFFF) <<< 16))
          + 0x8000) >>> 16) := by
  dsimp only [row29Final]
  have h1 : gWordAt
        (pMoveReg (pMoveReg (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩) ⟨29, 22⟩)
        (29 * 16 + 3) =
      gWordAt (pMoveReg (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩) (22 * 16 + 7) := by
    have h := gWordAt_pMoveReg_dst
      (pMoveReg (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩) ⟨29, 22⟩ 3 (by omega)
    simpa using h
  rw [h1]
  have h2 : gWordAt (pMoveReg (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩) (22 * 16 + 7) =
      gWordAt (pMoveReg (row29Mid rf) ⟨16, 10⟩) (16 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (pMoveReg (row29Mid rf) ⟨16, 10⟩) ⟨21, 14⟩ 23 (by omega)
    simpa [show 21 * 16 + 23 = 22 * 16 + 7 by omega,
           show 14 * 16 + 1 + 2 * 23 = 16 * 16 + 15 by omega] using h
  rw [h2]
  have h3 : gWordAt (pMoveReg (row29Mid rf) ⟨16, 10⟩) (16 * 16 + 15) =
      gWordAt (row29Mid rf) (11 * 16 + 15) := by
    have h := gWordAt_pMoveReg_dst (row29Mid rf) ⟨16, 10⟩ 15 (by omega)
    simpa [show 10 * 16 + 1 + 2 * 15 = 11 * 16 + 15 by omega] using h
  rw [h3]
  have h4 : gWordAt (row29Mid rf) (11 * 16 + 15) =
      (pMoveReg (pAddStep rf 24 47) ⟨28, 24⟩ 28 7 + 0x8000) >>> 16 := by
    unfold row29Mid gWordAt
    rw [show (11 * 16 + 15) / 16 = 11 by omega, show (11 * 16 + 15) % 16 = 15 by omega]
    have h := congrArg (fun x : Word => x >>> 16)
      (pAddStep_value (pMoveReg (pAddStep rf 24 47) ⟨28, 24⟩) 10 27 15 (by omega))
    rw [show 10 + 15 / 8 = 11 by omega, show 15 % 8 = 7 by omega,
        show 27 + 15 / 8 = 28 by omega] at h
    exact (wordAt_odd _ 11 7).trans h
  rw [h4]
  have h5 : pMoveReg (pAddStep rf 24 47) ⟨28, 24⟩ 28 7 =
      (gWordAt (pAddStep rf 24 47) (24 * 16 + 29) &&& 0xFFFF) |||
        ((gWordAt (pAddStep rf 24 47) (24 * 16 + 31) &&& 0xFFFF) <<< 16) := by
    unfold pMoveReg
    have hcond : 28 ≤ 28 ∧ 28 < 28 + 2 ∧ 7 < 8 := by omega
    rw [if_pos hcond]
    rfl
  rw [h5]
  have h6 : gWordAt (pAddStep rf 24 47) (24 * 16 + 29) = (rf 48 6 + 0x8000) >>> 16 := by
    unfold gWordAt
    rw [show (24 * 16 + 29) / 16 = 25 by omega, show (24 * 16 + 29) % 16 = 13 by omega]
    have h := congrArg (fun x : Word => x >>> 16) (pAddStep_value rf 24 47 14 (by omega))
    rw [show 24 + 14 / 8 = 25 by omega, show 14 % 8 = 6 by omega,
        show 47 + 14 / 8 = 48 by omega] at h
    exact (wordAt_odd _ 25 6).trans h
  rw [h6]
  have h7 : gWordAt (pAddStep rf 24 47) (24 * 16 + 31) = (rf 48 7 + 0x8000) >>> 16 := by
    unfold gWordAt
    rw [show (24 * 16 + 31) / 16 = 25 by omega, show (24 * 16 + 31) % 16 = 15 by omega]
    have h := congrArg (fun x : Word => x >>> 16) (pAddStep_value rf 24 47 15 (by omega))
    rw [show 24 + 15 / 8 = 25 by omega, show 15 % 8 = 7 by omega,
        show 47 + 15 / 8 = 48 by omega] at h
    exact (wordAt_odd _ 25 7).trans h
  rw [h7]
/-- The two row-29 words, in packed-dword form. -/
theorem row29_value (rf : RegFile) :
    gWordAt (row29Final rf) (29 * 16 + 2) =
      ((((((rf 47 6 + 0x8000) >>> 16) &&& 0xFFFF) |||
            ((((rf 47 7 + 0x8000) >>> 16) &&& 0xFFFF) <<< 16))
          + 0x8000) >>> 16) ∧
    gWordAt (row29Final rf) (29 * 16 + 3) =
      ((((((rf 48 6 + 0x8000) >>> 16) &&& 0xFFFF) |||
            ((((rf 48 7 + 0x8000) >>> 16) &&& 0xFFFF) <<< 16))
          + 0x8000) >>> 16) :=
  ⟨row29_w2 rf, row29_w3 rf⟩

set_option maxRecDepth 1000000 in
/-- The two row-29 A-window words are the depth-2 entries of that row. -/
theorem row29_depth :
    ((List.range 2).all (fun j => addDepth (5 * 16 + 2 + j) == 2)) = true := by
  decide

end IntelGpu
