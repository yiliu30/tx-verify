-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPrefillCoverage
public import Intel.FmhaLseCoverage
public import Intel.TlaFmhaPv

@[expose] public section

/-!
# The P `:uw` repack window

Between the half-up `add 0x8000` instructions and the PV DPAS phase, both
FMHA dumps execute sixteen

```
(W) mov (32|M0) rD.0<1>:uw rS.1<2;1,0>:uw
```

instructions. A 32-byte GRF holds sixteen 16-bit words, so one move reads
four registers (32 words at stride two, i.e. the high halves of 32 dwords)
and writes two registers (32 consecutive words). The high half of each dword
is the BF16 result of the half-up addition.

This module fixes the word-level reading of that family, proves the generic
read/write laws of one move, and computes the exact window mapping of the
sixteen-move block: the final contents of `r14..r29`, the four DPAS A
operands of the PV phase, are a machine-checked table of source words. Every
entry of that table is an odd word (a high half) of a rounded register.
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

/-- The repack moves of the prefill dump. -/
def prefillPWordMoves : List PWordMove :=
  fmhaPrefillPc.filterMap (fun p => parsePWordMove p.2)

/-- The repack moves of the LSE dump. -/
def lsePWordMoves : List PWordMove :=
  lsePc.filterMap (fun p => parsePWordMove p.2)

/-- The prefill moves in program order. -/
def prefillPWordMoveList : List PWordMove :=
  [⟨28, 24⟩, ⟨24, 20⟩, ⟨20, 16⟩, ⟨16, 10⟩, ⟨17, 7⟩, ⟨21, 14⟩,
   ⟨25, 18⟩, ⟨29, 22⟩, ⟨26, 42⟩, ⟨27, 40⟩, ⟨14, 30⟩, ⟨18, 34⟩,
   ⟨19, 32⟩, ⟨22, 38⟩, ⟨23, 36⟩, ⟨15, 12⟩]

/-- The LSE moves in program order. -/
def lsePWordMoveList : List PWordMove :=
  [⟨29, 21⟩, ⟨21, 17⟩, ⟨17, 13⟩, ⟨14, 23⟩, ⟨13, 25⟩, ⟨22, 15⟩,
   ⟨18, 11⟩, ⟨30, 19⟩, ⟨27, 45⟩, ⟨28, 43⟩, ⟨15, 37⟩, ⟨16, 35⟩,
   ⟨11, 33⟩, ⟨12, 31⟩, ⟨19, 41⟩, ⟨20, 39⟩]

set_option maxRecDepth 1000000 in
theorem prefillPWordMoves_eq : prefillPWordMoves = prefillPWordMoveList := by
  decide

set_option maxRecDepth 1000000 in
theorem lsePWordMoves_eq : lsePWordMoves = lsePWordMoveList := by
  decide

theorem prefillPWordMoveList_length : prefillPWordMoveList.length = 16 := by
  decide

theorem lsePWordMoveList_length : lsePWordMoveList.length = 16 := by
  decide

theorem prefillPWordMoves_length : prefillPWordMoves.length = 16 := by
  rw [prefillPWordMoves_eq, prefillPWordMoveList_length]

theorem lsePWordMoves_length : lsePWordMoves.length = 16 := by
  rw [lsePWordMoves_eq, lsePWordMoveList_length]

/-- Program counters of the prefill repack moves. -/
def prefillPWordMovePcs : List Nat :=
  (fmhaPrefillPc.filter (fun p => (parsePWordMove p.2).isSome)).map (fun p => p.1)

/-- Program counters of the LSE repack moves. -/
def lsePWordMovePcs : List Nat :=
  (lsePc.filter (fun p => (parsePWordMove p.2).isSome)).map (fun p => p.1)

set_option maxRecDepth 1000000 in
theorem prefillPWordMovePcs_eq :
    prefillPWordMovePcs =
      [1361, 1364, 1365, 1366, 1381, 1389, 1390, 1391, 1392, 1393, 1394, 1395,
       1396, 1397, 1398, 1399] := by
  decide

set_option maxRecDepth 1000000 in
theorem lsePWordMovePcs_eq :
    lsePWordMovePcs =
      [1323, 1326, 1327, 1328, 1336, 1341, 1342, 1343, 1344, 1345, 1346, 1347,
       1348, 1349, 1350, 1351] := by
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

/-- The exact source word of every word of the final A window `r14..r29`
after the sixteen prefill moves. -/
def prefillPvATrace : List Nat := [
  0x0147, 0x014f, 0x0157, 0x015f, 0x009f, 0x00af, 0x0137, 0x013f,
  0x01f1, 0x01f3, 0x01f5, 0x01f7, 0x01f9, 0x01fb, 0x01fd, 0x01ff,
  0x00c1, 0x00c3, 0x00c5, 0x00c7, 0x00c9, 0x00cb, 0x00cd, 0x00cf,
  0x00d1, 0x00d3, 0x00d5, 0x00d7, 0x00d9, 0x00db, 0x00dd, 0x00df,
  0x014f, 0x015f, 0x00af, 0x013f, 0x01f3, 0x01f7, 0x01fb, 0x01ff,
  0x0203, 0x0207, 0x020b, 0x020f, 0x0213, 0x0217, 0x021b, 0x021f,
  0x0071, 0x0073, 0x0075, 0x0077, 0x0079, 0x007b, 0x007d, 0x007f,
  0x0081, 0x0083, 0x0085, 0x0087, 0x0089, 0x008b, 0x008d, 0x008f,
  0x0221, 0x0223, 0x0225, 0x0227, 0x0229, 0x022b, 0x022d, 0x022f,
  0x0231, 0x0233, 0x0235, 0x0237, 0x0239, 0x023b, 0x023d, 0x023f,
  0x0201, 0x0203, 0x0205, 0x0207, 0x0209, 0x020b, 0x020d, 0x020f,
  0x0211, 0x0213, 0x0215, 0x0217, 0x0219, 0x021b, 0x021d, 0x021f,
  0x0221, 0x0223, 0x0225, 0x0227, 0x0229, 0x022b, 0x022d, 0x022f,
  0x0231, 0x0233, 0x0235, 0x0237, 0x0239, 0x023b, 0x023d, 0x023f,
  0x00e1, 0x00e3, 0x00e5, 0x00e7, 0x00e9, 0x00eb, 0x00ed, 0x00ef,
  0x00f1, 0x00f3, 0x00f5, 0x00f7, 0x00f9, 0x00fb, 0x00fd, 0x00ff,
  0x0261, 0x0263, 0x0265, 0x0267, 0x0269, 0x026b, 0x026d, 0x026f,
  0x0271, 0x0273, 0x0275, 0x0277, 0x0279, 0x027b, 0x027d, 0x027f,
  0x0241, 0x0243, 0x0245, 0x0247, 0x0249, 0x024b, 0x024d, 0x024f,
  0x0251, 0x0253, 0x0255, 0x0257, 0x0259, 0x025b, 0x025d, 0x025f,
  0x0261, 0x0263, 0x0265, 0x0267, 0x0269, 0x026b, 0x026d, 0x026f,
  0x0271, 0x0273, 0x0275, 0x0277, 0x0279, 0x027b, 0x027d, 0x027f,
  0x0093, 0x0097, 0x009b, 0x009f, 0x00a3, 0x00a7, 0x00ab, 0x00af,
  0x0131, 0x0133, 0x0135, 0x0137, 0x0139, 0x013b, 0x013d, 0x013f,
  0x02a1, 0x02a3, 0x02a5, 0x02a7, 0x02a9, 0x02ab, 0x02ad, 0x02af,
  0x02b1, 0x02b3, 0x02b5, 0x02b7, 0x02b9, 0x02bb, 0x02bd, 0x02bf,
  0x0281, 0x0283, 0x0285, 0x0287, 0x0289, 0x028b, 0x028d, 0x028f,
  0x0291, 0x0293, 0x0295, 0x0297, 0x0299, 0x029b, 0x029d, 0x029f,
  0x02a1, 0x02a3, 0x02a5, 0x02a7, 0x02a9, 0x02ab, 0x02ad, 0x02af,
  0x02b1, 0x02b3, 0x02b5, 0x02b7, 0x02b9, 0x02bb, 0x02bd, 0x02bf,
  0x00a7, 0x00af, 0x00b7, 0x00bf, 0x0077, 0x007f, 0x0087, 0x008f,
  0x0171, 0x0173, 0x0175, 0x0177, 0x0179, 0x017b, 0x017d, 0x017f]

set_option maxRecDepth 1000000 in
theorem prefillPvATrace_length : prefillPvATrace.length = 256 := by
  decide

set_option maxRecDepth 1000000 in
/-- The sixteen prefill moves map the final A window exactly to the table. -/
theorem prefillPvATrace_eq :
    (List.range 256).map (fun i => pTrace prefillPWordMoveList (14 * 16 + i)) =
      prefillPvATrace := by
  decide

/-- Every word of the final A window comes from the traced source word. -/
theorem pRun_prefillPvA (st : WordState) (i : Nat) (hi : i < 256) :
    pRun st prefillPWordMoveList (14 * 16 + i) = st (prefillPvATrace.getD i 0) := by
  have h := congrArg (fun xs => xs.getD i 0) prefillPvATrace_eq
  have h' : pTrace prefillPWordMoveList (14 * 16 + i) = prefillPvATrace.getD i 0 := by
    simpa [List.getD, hi] using h
  rw [pRun_read, h']

/-- A source word is a high half of a register written by the half-up adds. -/
def pvASourceOK (g : Nat) : Bool :=
  decide (g % 2 = 1) && decide (7 ≤ g / 16) && decide (g / 16 ≤ 26) ||
  decide (g % 2 = 1) && decide (30 ≤ g / 16) && decide (g / 16 ≤ 44)

set_option maxRecDepth 1000000 in
/-- All 256 A-window words are high halves of rounded registers. -/
theorem prefillPvATrace_rounded :
    prefillPvATrace.all pvASourceOK = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Every register of the A window is written by some move of the block. -/
theorem prefillPvA_covered :
    (List.range 16).all (fun k =>
      prefillPWordMoveList.any (fun m => m.dst ≤ 14 + k && 14 + k ≤ m.dst + 1)) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- The PV DPAS A operands are based at 14, 18, 22 and 26. -/
theorem pvDpas_srcA_repx :
    pvDpas.all (fun d => d.srcA = 14 || d.srcA = 18 || d.srcA = 22 || d.srcA = 26) = true := by
  decide

end IntelGpu
