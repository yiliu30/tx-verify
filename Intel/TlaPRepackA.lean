-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackExec
public import Intel.TlaFmhaPhys
public import Intel.TlaWordBits

@[expose] public section

/-!
# The repacked window through the physical A reader

`Intel/TlaPRepackExec.lean` proves that the dispatcher run over the sixteen
repack instructions produces the `pRunReg` block. This module reads that
block back through the physical A layout of `Intel/TlaFmhaPhys.lean`:
`readA16 rf base m k = half k%2 of rf (base+m) (k/2)`.

For every destination dword of the block, `pRepackDword_eq` gives the packed
pair of traced source words, and `readA16_pRunReg` specializes the physical
read to that dword whenever the row register lies in the written window
`r14..r30`.
-/

namespace IntelGpu

/-- Pack two 16-bit words into one dword, low half first. -/
def packBf16Words (lo hi : Word) : Word :=
  (lo &&& 0xFFFF) ||| ((hi &&& 0xFFFF) <<< 16)

theorem packBf16Words_lo (lo hi : Word) :
    packBf16Words lo hi &&& 0xFFFF = lo &&& 0xFFFF := by
  unfold packBf16Words
  exact and_or_shift_land16 lo hi

theorem packBf16Words_hi (lo hi : Word) :
    packBf16Words lo hi >>> 16 = hi &&& 0xFFFF := by
  unfold packBf16Words
  exact or_shift_ushr16 lo hi

/-- A dword is determined by its two 16-bit halves. -/
theorem dword_ext (x y : Word) (h0 : x &&& 0xFFFF = y &&& 0xFFFF)
    (h1 : x >>> 16 = y >>> 16) : x = y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  by_cases h : i < 16
  · have hx := congrArg (fun w => w.getLsbD i) h0
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, mask16_getLsbD i,
        show decide (i < 16) = true by simp [h]] at hx
    simpa using hx
  · have hx := congrArg (fun w => w.getLsbD (i - 16)) h1
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
        show 16 + (i - 16) = i by omega] at hx
    exact hx

theorem wordAt_even (rf : RegFile) (r e : Nat) :
    wordAt rf r (2 * e) = rf r e &&& 0xFFFF := by
  unfold wordAt
  simp [Nat.mul_div_cancel_left]

theorem wordAt_odd (rf : RegFile) (r e : Nat) :
    wordAt rf r (2 * e + 1) = rf r e >>> 16 := by
  unfold wordAt
  have hd : (2 * e + 1) / 2 = e := by omega
  have hm : (2 * e + 1) % 2 = 1 := by omega
  simp [hd, hm]

/-- Destination dword `d` of the repack block (`d / 8` selects a register of
`r14..r30`, `d % 8` an element). -/
def pRepackDword (rf : RegFile) (d : Nat) : Word :=
  (pRunReg rf prefillPWordMoveList) (14 + d / 8) (d % 8)

theorem pRepackDword_words (rf : RegFile) (d : Nat) (hd : d < 136) :
    wordAt (pRunReg rf prefillPWordMoveList) (14 + d / 8) (2 * (d % 8)) =
        gWordAt rf (prefillPvATrace.getD (2 * d) 0) ∧
    wordAt (pRunReg rf prefillPWordMoveList) (14 + d / 8) (2 * (d % 8) + 1) =
        gWordAt rf (prefillPvATrace.getD (2 * d + 1) 0) := by
  constructor
  · have h := gWordAt_pRunReg rf prefillPWordMoveList (14 * 16 + 2 * d)
    rw [prefillPvATrace_getD (2 * d) (by omega)] at h
    unfold gWordAt at h
    rw [show (14 * 16 + 2 * d) / 16 = 14 + d / 8 by omega,
        show (14 * 16 + 2 * d) % 16 = 2 * (d % 8) by omega] at h
    exact h
  · have h := gWordAt_pRunReg rf prefillPWordMoveList (14 * 16 + (2 * d + 1))
    rw [prefillPvATrace_getD (2 * d + 1) (by omega)] at h
    unfold gWordAt at h
    rw [show (14 * 16 + (2 * d + 1)) / 16 = 14 + d / 8 by omega,
        show (14 * 16 + (2 * d + 1)) % 16 = 2 * (d % 8) + 1 by omega] at h
    exact h

/-- Every destination dword of the block is the packed pair of its two
traced source words. -/
theorem pRepackDword_eq (rf : RegFile) (d : Nat) (hd : d < 136) :
    pRepackDword rf d =
      packBf16Words (gWordAt rf (prefillPvATrace.getD (2 * d) 0))
        (gWordAt rf (prefillPvATrace.getD (2 * d + 1) 0)) := by
  unfold pRepackDword
  apply dword_ext
  · rw [packBf16Words_lo, ← wordAt_even, (pRepackDword_words rf d hd).1, gWordAt_land]
  · rw [packBf16Words_hi, ← wordAt_odd, (pRepackDword_words rf d hd).2, gWordAt_land]

/-- A physical A read whose row register lies in `r14..r30` reads the
corresponding repacked dword. -/
theorem readA16_pRunReg (rf : RegFile) (b m k : Nat) (hlo : 14 ≤ b + m)
    (hhi : b + m ≤ 30) (hk : k < 16) :
    readA16 (pRunReg rf prefillPWordMoveList) b m k =
      bf16Half (pRepackDword rf (8 * (b + m - 14) + k / 2)) k := by
  unfold readA16
  let d := 8 * (b + m - 14) + k / 2
  have hd : 14 + d / 8 = b + m := by omega
  have he : d % 8 = k / 2 := by omega
  change bf16Half ((pRunReg rf prefillPWordMoveList) (b + m) (k / 2)) k =
    bf16Half (pRepackDword rf d) k
  unfold pRepackDword
  rw [hd, he]

/-- The table form of the physical A read. -/
theorem readA16_pRunReg_table (rf : RegFile) (b m k : Nat) (hlo : 14 ≤ b + m)
    (hhi : b + m ≤ 30) (hk : k < 16) :
    readA16 (pRunReg rf prefillPWordMoveList) b m k =
      bf16Half (packBf16Words
        (gWordAt rf (prefillPvATrace.getD (2 * (8 * (b + m - 14) + k / 2)) 0))
        (gWordAt rf (prefillPvATrace.getD (2 * (8 * (b + m - 14) + k / 2) + 1) 0))) k := by
  rw [readA16_pRunReg rf b m k hlo hhi hk]
  have hd : 8 * (b + m - 14) + k / 2 < 136 := by omega
  rw [pRepackDword_eq rf _ hd]

/-- The four PV A bases cover `r14..r29` fully (bases 14, 18, 22) and
`r26..r30` for base 26; rows 31..33 of base 26 lie outside the written
window. -/
theorem pvA_rows_in_window :
    ([14, 18, 22].all (fun b => (List.range 8).all (fun m => b + m ≤ 30)) &&
      (List.range 5).all (fun m => 26 + m ≤ 30)) = true := by
  decide

end IntelGpu
