-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaDpasBase
public import Intel.TlaWordBits

@[expose] public section

/-!
# A 16-bit word view of the register file

The P packing moves (`mov r14.0<1>:uw r30.1<2;1,0>:uw`) operate on 16-bit
words, while `RegFile` is dword-addressed. `wordAt` and `setWord` provide the
word-granular view needed to model those moves: two 16-bit words per dword,
the low half at even word indices and the high half at odd ones.

This is the foundation for the P repack; the exact window mapping of the
`:uw` moves still needs hardware validation.
-/

namespace IntelGpu

/-- Read the 16-bit word at index `w` of register `r` (zero-extended). -/
def wordAt (rf : RegFile) (r w : Nat) : Word :=
  let dw := rf r (w / 2)
  if w % 2 = 0 then dw &&& 0xFFFF else dw >>> 16

/-- Write the low 16 bits of `v` at word index `w` of register `r`. -/
def setWord (rf : RegFile) (r w : Nat) (v : Word) : RegFile :=
  fun r' d =>
    if r' = r ∧ d = w / 2 then
      if w % 2 = 0 then (rf r d &&& 0xFFFF0000) ||| (v &&& 0xFFFF)
      else (rf r d &&& 0x0000FFFF) ||| ((v &&& 0xFFFF) <<< 16)
    else rf r' d

theorem wordAt_setWord_same (rf : RegFile) (r w : Nat) (v : Word)
    (hv : v &&& 0xFFFF = v) :
    wordAt (setWord rf r w v) r w = v := by
  unfold wordAt setWord
  simp
  by_cases h : w % 2 = 0
  · simp [h]
    simp [BitVec.and_or_distrib_right, BitVec.and_assoc]
    exact hv
  · simp [h]
    have hnum : ((65535 : Word)) = BitVec.ofNat 32 65535 := by decide
    have hv' : v &&& BitVec.ofNat 32 65535 = v := by
      simpa only [hnum] using hv
    have h := or_shift_ushr16_ones (rf r (w / 2)) v
    simpa [mask16_ofNatLit, hv'] using h

theorem wordAt_setWord_frame (rf : RegFile) (r w r' w' : Nat) (v : Word)
    (h : r' ≠ r ∨ w' / 2 ≠ w / 2) :
    wordAt (setWord rf r w v) r' w' = wordAt rf r' w' := by
  unfold wordAt setWord
  simp
  by_cases hr : r' = r
  · subst hr
    have hw : w' / 2 ≠ w / 2 := by
      rcases h with h | h
      · exact absurd rfl h
      · exact h
    simp [hw]
  · simp [hr]

end IntelGpu
