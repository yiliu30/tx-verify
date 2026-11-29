-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaMovExec
public import Intel.TlaWordView
public import Intel.TlaWordBits

@[expose] public section

/-!
# Word-level `(32|M0)` moves

Both FMHA dumps repack the half-up BF16 results with sixteen

```
(W) mov (32|M0) rD.0<1>:uw rS.1<2;1,0>:uw
```

instructions. A 32-byte GRF holds eight dwords (sixteen 16-bit words), so one
move reads the high halves of 32 dwords, i.e. four registers, and writes 32
consecutive words, i.e. two registers.

This module gives the decoder, an abstract word-indexed state, and the
register-file step. The word index is `reg * 16 + word`; `gWordAt` bridges the
two views and `pMoveReg` writes the two destination registers in place.
-/

namespace IntelGpu

/-- A word-level repack move: destination base register and source base
register. -/
structure PWordMove where
  dst : Nat
  src : Nat
  deriving Repr, DecidableEq

/-- The operand ends in `:uw`. -/
def isUwSuffix (s : String) : Bool :=
  afterColon s.toList == some ['u', 'w']

/-- Decode the `(32|M0)` word repack form. The destination is
`rD.0<1>:uw` and the source is `rS.1<2;1,0>:uw`. -/
def parsePWordMove : TlaInstr → Option PWordMove
  | .predicated "(W) mov" (e :: d :: s :: _) =>
      if e == "(32|M0)" && isUwSuffix d && isUwSuffix s then
        match parseTlaDst d, parseTlaSrc s with
        | some (.reg g), some (.reg gs) =>
            if g.col = 0 ∧ g.vstride = 1 ∧ g.width = 1 ∧ g.hstride = 1 ∧
               gs.col = 1 ∧ gs.vstride = 2 ∧ gs.width = 1 ∧ gs.hstride = 0 then
              some ⟨g.num, gs.num⟩
            else none
        | _, _ => none
      else none
  | _ => none

/-- Worked example: the first prefill move, PC 1361. -/
theorem parsePWordMove_first :
    parsePWordMove (.predicated "(W) mov"
      ["(32|M0)", "r28.0<1>:uw", "r24.1<2;1,0>:uw"]) = some ⟨28, 24⟩ := by
  decide

/-- A word-indexed register file: `reg * 16 + word`, sixteen words per
32-byte GRF. -/
abbrev WordState := Nat → Word

/-- The source word index of destination word `g` under one move, or `g`
itself when the move does not write it. -/
def PWordMove.stepIndex (m : PWordMove) (g : Nat) : Nat :=
  if m.dst * 16 ≤ g ∧ g < m.dst * 16 + 32 then
    m.src * 16 + 1 + 2 * (g - m.dst * 16)
  else g

/-- Execute one move on a word-indexed register file. -/
def PWordMove.step (st : WordState) (m : PWordMove) : WordState :=
  fun g => st (m.stepIndex g)

/-- Execute a block of moves in program order. -/
def pRun (st : WordState) : List PWordMove → WordState
  | [] => st
  | m :: ms => pRun (m.step st) ms

/-- The inverse index map of a block: where a final word came from. -/
def pTrace : List PWordMove → Nat → Nat
  | [], g => g
  | m :: ms, g => m.stepIndex (pTrace ms g)

/-- Reading a final word equals reading its traced source word. -/
theorem pRun_read (st : WordState) (ms : List PWordMove) (g : Nat) :
    pRun st ms g = st (pTrace ms g) := by
  induction ms generalizing st g with
  | nil => rfl
  | cons m ms ih =>
      simp [pRun, pTrace, PWordMove.step, ih]

/-- A single move writes destination word `l` from source word `2*l+1`. -/
theorem pRun_one_read (st : WordState) (m : PWordMove) (l : Nat) (hl : l < 32) :
    pRun st [m] (m.dst * 16 + l) = st (m.src * 16 + 1 + 2 * l) := by
  have h1 : m.dst * 16 ≤ m.dst * 16 + l := Nat.le_add_right _ _
  have h2 : m.dst * 16 + l < m.dst * 16 + 32 := by omega
  show st (m.stepIndex (m.dst * 16 + l)) = st (m.src * 16 + 1 + 2 * l)
  unfold PWordMove.stepIndex
  rw [if_pos ⟨h1, h2⟩, Nat.add_sub_cancel_left]

/-- A single move leaves every other word untouched. -/
theorem pRun_one_frame (st : WordState) (m : PWordMove) (g : Nat)
    (h : g < m.dst * 16 ∨ m.dst * 16 + 32 ≤ g) :
    pRun st [m] g = st g := by
  have hnot : ¬ (m.dst * 16 ≤ g ∧ g < m.dst * 16 + 32) := by omega
  show st (m.stepIndex g) = st g
  unfold PWordMove.stepIndex
  rw [if_neg hnot]

/-- The global word at index `g` of a register file (`g / 16` is the
register, `g % 16` the word). -/
def gWordAt (rf : RegFile) (g : Nat) : Word :=
  wordAt rf (g / 16) (g % 16)

/-- A global word is sixteen bits wide, so masking is a no-op. -/
theorem gWordAt_land (rf : RegFile) (g : Nat) :
    gWordAt rf g &&& 0xFFFF = gWordAt rf g := by
  unfold gWordAt wordAt
  split
  · rw [BitVec.and_assoc, BitVec.and_self]
  · exact ushr16_land _

/-- Execute one word move on the register file: destination dwords `0..15`
of the window starting at `m.dst` are the packed pairs of source words. -/
def pMoveReg (rf : RegFile) (m : PWordMove) : RegFile :=
  fun r e =>
    if m.dst ≤ r ∧ r < m.dst + 2 ∧ e < 8 then
      let i := (r - m.dst) * 8 + e
      (gWordAt rf (m.src * 16 + 4 * i + 1) &&& 0xFFFF) |||
        ((gWordAt rf (m.src * 16 + 4 * i + 3) &&& 0xFFFF) <<< 16)
    else rf r e

/-- A destination word of the window receives source word `2*l+1`. -/
theorem gWordAt_pMoveReg_dst (rf : RegFile) (m : PWordMove) (l : Nat)
    (hl : l < 32) :
    gWordAt (pMoveReg rf m) (m.dst * 16 + l) = gWordAt rf (m.src * 16 + 1 + 2 * l) := by
  conv =>
    lhs
    unfold gWordAt wordAt
  rw [show (m.dst * 16 + l) / 16 = m.dst + l / 16 by omega,
      show (m.dst * 16 + l) % 16 = l % 16 by omega]
  simp only [pMoveReg]
  have hcond : m.dst ≤ m.dst + l / 16 ∧ m.dst + l / 16 < m.dst + 2 ∧
      (l % 16) / 2 < 8 := by omega
  rw [if_pos hcond]
  rw [show (m.dst + l / 16 - m.dst) * 8 + (l % 16) / 2 = l / 2 by omega]
  conv =>
    lhs
    unfold wordAt
  by_cases hpar : l % 2 = 0
  · have hl2 : l % 16 % 2 = 0 := by omega
    simp [hl2]
    rw [show m.src * 16 + 4 * (l / 2) + 1 = m.src * 16 + (2 * l + 1) by omega]
    rw [show m.src * 16 + 1 + 2 * l = m.src * 16 + (2 * l + 1) by omega]
    have hA : gWordAt rf (m.src * 16 + (2 * l + 1)) &&& 0xFFFF =
        gWordAt rf (m.src * 16 + (2 * l + 1)) := gWordAt_land _ _
    have hA' : gWordAt rf (m.src * 16 + (2 * l + 1)) &&& (BitVec.allOnes 32 >>> 16)
        = gWordAt rf (m.src * 16 + (2 * l + 1)) := by
      simpa only [mask16_ofNat, mask16_natCast, mask16_ofNatLit] using hA
    simp only [mask16_ofNat, mask16_natCast, mask16_ofNatLit]
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_self,
      shift16_and16_ones, BitVec.or_zero, hA']
  · have hl2 : l % 16 % 2 = 1 := by omega
    simp [hl2]
    rw [show m.src * 16 + 4 * (l / 2) + 3 = m.src * 16 + (2 * l + 1) by omega]
    rw [show m.src * 16 + 1 + 2 * l = m.src * 16 + (2 * l + 1) by omega]
    have hA : gWordAt rf (m.src * 16 + (2 * l + 1)) &&& 0xFFFF =
        gWordAt rf (m.src * 16 + (2 * l + 1)) := gWordAt_land _ _
    have hA' : gWordAt rf (m.src * 16 + (2 * l + 1)) &&& (BitVec.allOnes 32 >>> 16)
        = gWordAt rf (m.src * 16 + (2 * l + 1)) := by
      simpa only [mask16_ofNat, mask16_natCast, mask16_ofNatLit] using hA
    simp only [mask16_ofNat, mask16_natCast, mask16_ofNatLit]
    rw [or_shift_ushr16_ones, hA']

/-- Every word outside the destination window is unchanged. -/
theorem gWordAt_pMoveReg_frame (rf : RegFile) (m : PWordMove) (g : Nat)
    (h : g < m.dst * 16 ∨ m.dst * 16 + 32 ≤ g) :
    gWordAt (pMoveReg rf m) g = gWordAt rf g := by
  unfold gWordAt wordAt
  have hreg : (g / 16) < m.dst ∨ m.dst + 2 ≤ g / 16 := by omega
  have hnot : ¬ (m.dst ≤ g / 16 ∧ g / 16 < m.dst + 2 ∧ (g % 16) / 2 < 8) := by omega
  simp only [pMoveReg]
  rw [if_neg hnot]

/-- One move on the register file matches the word-state step. -/
theorem gWordAt_pMoveReg (rf : RegFile) (m : PWordMove) (g : Nat) :
    gWordAt (pMoveReg rf m) g = gWordAt rf (m.stepIndex g) := by
  by_cases h : m.dst * 16 ≤ g ∧ g < m.dst * 16 + 32
  · obtain ⟨h1, h2⟩ := h
    have hdst := gWordAt_pMoveReg_dst rf m (g - m.dst * 16) (by omega)
    have hg : m.dst * 16 + (g - m.dst * 16) = g := Nat.add_sub_cancel' h1
    rw [hg] at hdst
    rw [hdst]
    simp [PWordMove.stepIndex, h1, h2]
  · have hout : g < m.dst * 16 ∨ m.dst * 16 + 32 ≤ g := by omega
    rw [gWordAt_pMoveReg_frame rf m g hout]
    simp [PWordMove.stepIndex, h]

/-- Execute a block of word moves on the register file. -/
def pRunReg (rf : RegFile) : List PWordMove → RegFile
  | [] => rf
  | m :: ms => pRunReg (pMoveReg rf m) ms

/-- Reading the register file after a block equals reading the traced word. -/
theorem gWordAt_pRunReg (rf : RegFile) (ms : List PWordMove) (g : Nat) :
    gWordAt (pRunReg rf ms) g = gWordAt rf (pTrace ms g) := by
  induction ms generalizing rf g with
  | nil => rfl
  | cons m ms ih =>
      simp [pRunReg, ih, gWordAt_pMoveReg, pTrace]

end IntelGpu
