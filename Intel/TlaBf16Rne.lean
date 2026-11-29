-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Bf16Pack
public meta import Std.Tactic.BVDecide.Reflect

@[expose] public section

/-!
# RNE FP32 -> BF16

The softmax block is converted to BF16 before the PV DPAS. `bf16Round`
implements round-to-nearest-even on the high 16 bits of an FP32 word:

* below half an ulp: keep the high half;
* above half: increment;
* exactly half: increment iff the high half is odd (ties to even).

`bf16RoundWord` packs the result back into the high half of a 32-bit word,
which is the layout the DPAS sources use. The module proves that the packed
result has zero low bits, is idempotent, and the three RNE boundary cases.
-/

namespace IntelGpu

/-- Round an FP32 word to BF16, ties to even. -/
def bf16Round (w : Word) : Bf16 :=
  let hi := (w >>> 16).truncate 16
  let lo := (w &&& 0xFFFF).truncate 16
  if BitVec.ult 0x8000 lo then hi + 1
  else if lo = 0x8000 then (if hi &&& 1 = 1 then hi + 1 else hi)
  else hi

/-- The rounded value in the packed high-half layout. -/
def bf16RoundWord (w : Word) : Word := (bf16Round w).zeroExtend 32 <<< 16

/-- Shifting a packed BF16 word back down recovers the BF16 value. -/
theorem bf16ToWord_hi (b : Bf16) : (bf16ToWord b >>> 16).truncate 16 = b := by
  unfold bf16ToWord
  bv_omega

/-- Incrementing a BF16 value adds one BF16 ulp in the packed layout. -/
theorem bf16ToWord_succ (b : Bf16) :
    bf16ToWord (b + 1) = bf16ToWord b + 0x10000 := by
  unfold bf16ToWord
  bv_omega

/-- The high-half layout of a word's upper BF16 is its high-half mask. -/
theorem bf16ToWord_high (w : Word) :
    bf16ToWord ((w >>> 16).truncate 16) = w &&& 0xFFFF0000 := by
  unfold bf16ToWord
  rw [show ((w >>> 16).truncate 16).zeroExtend 32 = w >>> 16 from by
    apply zeroExtend_truncate16
    rw [BitVec.toNat_ushiftRight]
    have h16 : (2 : Nat) ^ 16 = 65536 := by decide
    rw [Nat.shiftRight_eq_div_pow]
    omega]
  rw [BitVec.shiftLeft_ushiftRight]
  rw [show (BitVec.allOnes 32 <<< 16 : Word) = 0xFFFF0000 by decide]

/-- The packed BF16 layout is injective. -/
theorem bf16ToWord_inj {a b : Bf16} (h : bf16ToWord a = bf16ToWord b) : a = b := by
  have h' := congrArg (fun x : Word => (x >>> 16).truncate 16) h
  simpa [bf16ToWord_hi] using h'

/-- Truncating the low-half mask commutes with `setWidth`. -/
theorem setWidth_mask16 (w : Word) :
    (w &&& (0xFFFF : Word)).setWidth 16 = w.setWidth 16 &&& (0xFFFF : Bf16) := by
  rw [BitVec.setWidth_and]
  rfl

/-- Rounding to the next BF16 is exactly `bf16Round` choosing the successor. -/
theorem bf16RoundWord_succ_iff (w : Word) :
    bf16RoundWord w = (w &&& 0xFFFF0000) + 0x10000 ↔
      bf16Round w = (w >>> 16).truncate 16 + 1 := by
  constructor
  · intro h
    change bf16ToWord (bf16Round w) = (w &&& 0xFFFF0000) + 0x10000 at h
    apply bf16ToWord_inj
    rw [bf16ToWord_succ, bf16ToWord_high]
    exact h
  · intro h
    change bf16ToWord (bf16Round w) = (w &&& 0xFFFF0000) + 0x10000
    rw [h, bf16ToWord_succ, bf16ToWord_high]

/-- The `ult` threshold on the truncated low half is the 32-bit threshold. -/
theorem bf16Low_ult_iff (w : Word) :
    (BitVec.ult (0x8000 : Bf16) ((w &&& 0xFFFF).truncate 16) = true) ↔
      (BitVec.ult (0x8000 : Word) (w &&& 0xFFFF) = true) := by
  have hMval : (w &&& (0xFFFF : Word)).toNat = w.toNat &&& 65535 := by
    rw [BitVec.toNat_and]
    have hMlit : BitVec.toNat (0xFFFF : Word) = 65535 := by decide
    rw [hMlit]
  simp only [BitVec.ult, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hMval]
  have h65535 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h65535, Nat.and_two_pow_sub_one_eq_mod]
  simp

/-- The exact-tie test on the truncated low half is the 32-bit tie test. -/
theorem bf16Low_eq_iff (w : Word) :
    ((w &&& 0xFFFF).truncate 16 = 0x8000) ↔ ((w &&& 0xFFFF) = 0x8000) := by
  rw [BitVec.toNat_eq, BitVec.toNat_eq]
  have hMval : (w &&& (0xFFFF : Word)).toNat = w.toNat &&& 65535 := by
    rw [BitVec.toNat_and]
    have hMlit : BitVec.toNat (0xFFFF : Word) = 65535 := by decide
    rw [hMlit]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hMval]
  have h65535 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h65535, Nat.and_two_pow_sub_one_eq_mod]
  have h8000 : BitVec.toNat (0x8000 : Word) = 32768 := by decide
  rw [h8000]
  simp

/-- The odd-high-half tie test is the same in 16 and 32 bits. -/
theorem bf16High_odd_iff (w : Word) :
    (((w >>> 16).truncate 16) &&& 1 = 1) ↔ (((w >>> 16) &&& 1) = 1) := by
  rw [BitVec.toNat_eq, BitVec.toNat_eq]
  simp only [BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have h1w : BitVec.toNat (1 : Word) = 1 := by decide
  have h1b : BitVec.toNat (1 : Bf16) = 1 := by decide
  rw [h1w, h1b]
  have h1 : (1 : Nat) = 2 ^ 1 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 16)]

/-- The packed result has no low-half bits. -/
theorem bf16RoundWord_low_zero (w : Word) : bf16RoundWord w &&& 0xFFFF = 0 := by
  unfold bf16RoundWord
  rw [← zeroExtend_and_mask (bf16Round w)]
  exact shift16_and16 _

/-- Rounding is idempotent. -/
theorem bf16RoundWord_idempotent (w : Word) :
    bf16RoundWord (bf16RoundWord w) = bf16RoundWord w := by
  unfold bf16RoundWord bf16Round
  bv_decide

/-- An already-packed BF16 word is unchanged. -/
theorem bf16RoundWord_packed (b : Bf16) :
    bf16RoundWord (bf16ToWord b) = bf16ToWord b := by
  unfold bf16RoundWord bf16Round bf16ToWord
  bv_decide

/-- Rounding only truncates or adds one BF16 ulp. -/
theorem bf16RoundWord_trunc_or_succ (w : Word) :
    bf16RoundWord w = (w &&& 0xFFFF0000) ∨
      bf16RoundWord w = (w &&& 0xFFFF0000) + 0x10000 := by
  rw [show bf16RoundWord w = bf16ToWord (bf16Round w) from rfl]
  simp only [bf16Round]
  split
  · right
    rw [bf16ToWord_succ, bf16ToWord_high]
  · split
    · split
      · right
        rw [bf16ToWord_succ, bf16ToWord_high]
      · left
        rw [bf16ToWord_high]
    · left
      rw [bf16ToWord_high]

/-- The round-up decision: above half, or a tie with an odd high half. -/
theorem bf16RoundWord_rounds_up (w : Word) :
    (bf16RoundWord w = (w &&& 0xFFFF0000) + 0x10000) ↔
      (BitVec.ult 0x8000 (w &&& 0xFFFF) ∨
       ((w &&& 0xFFFF) = 0x8000 ∧ ((w >>> 16) &&& 1) = 1)) := by
  rw [bf16RoundWord_succ_iff, ← bf16Low_ult_iff, ← bf16Low_eq_iff,
    ← bf16High_odd_iff]
  simp only [bf16Round, BitVec.truncate_eq_setWidth, setWidth_mask16]
  split
  · simp_all
  · split
    · split <;> simp_all
    · simp_all

/-- Tie with an even high half rounds down. -/
theorem bf16Round_tie_even_down : bf16Round 0x3F808000 = 0x3F80 := by decide

/-- Tie with an odd high half rounds up. -/
theorem bf16Round_tie_even_up : bf16Round 0x3F818000 = 0x3F82 := by decide

/-- Above half an ulp rounds up. -/
theorem bf16Round_above_half : bf16Round 0x3F80C000 = 0x3F81 := by decide

end IntelGpu
