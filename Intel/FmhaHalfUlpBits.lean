-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaHalfUlpBinade

@[expose] public section

/-!
# The FP32 word behind the half-ulp bound

`Intel/FmhaHalfUlpBinade.lean` proves the half-ulp bound for a 24-bit
significand and a biased exponent. This module extracts those fields from the
FP32 word and connects them to the half-up result:

* `fpSigBV` is `2^23 | mantissa`;
* `fpExp` is the biased exponent of the input;
* `fpRSigBV`/`fpRExp` are the significand and exponent of
  `((x + 0x8000) >>> 16)`, the BF16 high half;
* `halfUpRoundBits_bits_bv` proves the rounded significand equals
  `fpRSigBV`, or twice it on a carry to the next binade;
* `fp32Scaled_roundBits_eq` turns that into the scaled-value equality;
* `bf16RoundHalfUp_word_halfUlp` is the word-level two-sided bound.

Normalized inputs are assumed (`exponent <= 254`); subnormals are separate.
-/

namespace IntelGpu

/-- The 24-bit significand `2^23 | mantissa` of an FP32 word. -/
def fpSigBV (x : Word) : BitVec 24 :=
  (0x800000 : BitVec 24) ||| (x &&& 0x7FFFFF).setWidth 24

/-- The significand of the rounded high half, in a 25-bit accumulator. -/
def fpRSigBV (x : Word) : BitVec 25 :=
  (0x800000 : BitVec 25) + ((((x + 0x8000) >>> 16) &&& 0x7F).setWidth 25 <<< 16)

/-- The biased exponent of the input. -/
def fpExp (x : Word) : Nat := ((x >>> 23) &&& 0xFF).toNat

/-- The biased exponent of the rounded high half. -/
def fpRExp (x : Word) : Nat := (((x + 0x8000) >>> 23) &&& 0xFF).toNat

/-- The input significand as a `Nat`. -/
def fpSig (x : Word) : Nat := (fpSigBV x).toNat

/-- The rounded significand as a `Nat`. -/
def fpRSig (x : Word) : Nat := (fpRSigBV x).toNat

/-- The sign bit as a `Bool`. -/
def fpNeg (x : Word) : Bool := ((x >>> 31) &&& 1) == 1

set_option maxRecDepth 1000000 in
/-- The input significand as a `Nat` is `2^23 + mantissa`. -/
theorem fpSigBV_toNat (x : Word) :
    (fpSigBV x).toNat = 2 ^ 23 + x.toNat % 2 ^ 23 := by
  unfold fpSigBV
  rw [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_and]
  have h23 : BitVec.toNat (0x800000 : BitVec 24) = 2 ^ 23 := by decide
  have hmask : BitVec.toNat (0x7FFFFF : Word) = 2 ^ 23 - 1 := by decide
  rw [h23, hmask]
  have hmod : (x.toNat &&& (2 ^ 23 - 1)) % 2 ^ 24 = x.toNat % 2 ^ 23 := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by
      have := Nat.mod_lt x.toNat (show 0 < 2 ^ 23 by decide)
      omega)
  rw [hmod, Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by decide)),
    Nat.add_comm]

set_option maxRecDepth 1000000 in
/-- The rounded significand as a `Nat` is the leading bit plus the high
seven mantissa bits. -/
theorem fpRSigBV_toNat (x : Word) :
    (fpRSigBV x).toNat =
      2 ^ 23 + (((x.toNat + 32768) % 2 ^ 32) / 65536 % 128) * 65536 := by
  unfold fpRSigBV
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_and]
  rw [BitVec.toNat_ushiftRight, add8000_toNat]
  have hbase : BitVec.toNat (0x800000 : BitVec 25) = 2 ^ 23 := by decide
  have h127 : BitVec.toNat (0x7F : Word) = 127 := by decide
  rw [hbase, h127, Nat.shiftRight_eq_div_pow]
  have h127' : (127 : Nat) = 2 ^ 7 - 1 := by decide
  rw [h127', Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 1000000 in
/-- The biased exponent as a `Nat`. -/
theorem fpExp_toNat (x : Word) :
    (((x >>> 23) &&& 0xFF)).toNat = x.toNat / 2 ^ 23 % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have h255 : BitVec.toNat (0xFF : Word) = 255 := by decide
  rw [h255, Nat.shiftRight_eq_div_pow]
  have h255' : (255 : Nat) = 2 ^ 8 - 1 := by decide
  rw [h255', Nat.and_two_pow_sub_one_eq_mod]

set_option maxRecDepth 1000000 in
/-- The rounded exponent as a `Nat`. -/
theorem fpRExp_toNat (x : Word) :
    ((((x + 0x8000) >>> 23) &&& 0xFF)).toNat =
      ((x.toNat + 32768) % 2 ^ 32) / 2 ^ 23 % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, add8000_toNat]
  have h255 : BitVec.toNat (0xFF : Word) = 255 := by decide
  rw [h255, Nat.shiftRight_eq_div_pow]
  have h255' : (255 : Nat) = 2 ^ 8 - 1 := by decide
  rw [h255', Nat.and_two_pow_sub_one_eq_mod]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- Kernel-checked: the rounded significand fits in 24 bits. -/
theorem fpRSigBV_lt (x : Word) : fpRSigBV x < (0x1000000 : BitVec 25) := by
  rw [BitVec.lt_def]
  unfold fpRSigBV
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_and]
  have hbase : BitVec.toNat (0x800000 : BitVec 25) = 8388608 := by decide
  have h127 : BitVec.toNat (0x7F : BitVec 32) = 127 := by decide
  have hlim : BitVec.toNat (0x1000000 : BitVec 25) = 16777216 := by decide
  rw [hbase, h127, hlim]
  have hm : (((x + 0x8000) >>> 16).toNat &&& 127) < 128 :=
    Nat.and_lt_two_pow _ (y := 127) (n := 7) (by decide)
  have hmod : (((x + 0x8000) >>> 16).toNat &&& 127) % 2 ^ 25 =
      ((x + 0x8000) >>> 16).toNat &&& 127 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod, Nat.shiftLeft_eq]
  have hsmall : (((x + 0x8000) >>> 16).toNat &&& 127) * 2 ^ 16 < 2 ^ 25 := by
    have h16 : (2:Nat) ^ 16 = 65536 := by decide
    have h25 : (2:Nat) ^ 25 = 33554432 := by decide
    omega
  rw [Nat.mod_eq_of_lt hsmall]
  have hsum : 8388608 + ((((x + 0x8000) >>> 16).toNat &&& 127) * 2 ^ 16) < 2 ^ 25 := by
    have h16 : (2:Nat) ^ 16 = 65536 := by decide
    have h25 : (2:Nat) ^ 25 = 33554432 := by decide
    omega
  rw [Nat.mod_eq_of_lt hsum]
  omega

theorem fpRSigBV_toNat_lt (x : Word) : (fpRSigBV x).toNat < 2 ^ 24 := by
  have h := fpRSigBV_lt x
  rw [BitVec.lt_def] at h
  simpa using h

theorem fpRSigBV_toNat_mul_two (x : Word) :
    (fpRSigBV x * 2).toNat = 2 * (fpRSigBV x).toNat := by
  rw [BitVec.toNat_mul]
  have h2v : BitVec.toNat (2 : BitVec 25) = 2 := by decide
  rw [h2v]
  have h := fpRSigBV_toNat_lt x
  have h2 : 2 * (fpRSigBV x).toNat < 2 ^ 25 := by omega
  rw [Nat.mul_comm (fpRSigBV x).toNat 2, Nat.mod_eq_of_lt h2]

set_option maxRecDepth 1000000 in
/-- The rounded significand is `fpRSigBV`, or twice it on a carry. -/
theorem halfUpRoundBits_bits_bv (x : Word) :
    halfUpRoundBits (fpSigBV x) =
      if (((x + 0x8000) >>> 23) &&& 0xFF) == ((x >>> 23) &&& 0xFF) then
        fpRSigBV x
      else
        fpRSigBV x * 2 := by
  have hL : (halfUpRoundBits (fpSigBV x)).toNat =
      ((2 ^ 23 + x.toNat % 2 ^ 23 + 32768) / 65536) * 65536 := by
    rw [halfUpRoundBits_toNat', BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := (fpSigBV x).isLt; omega), fpSigBV_toNat]
  have hR := fpRSigBV_toNat x
  let A : Word := ((x + 0x8000) >>> 23) &&& 0xFF
  let B : Word := (x >>> 23) &&& 0xFF
  change halfUpRoundBits (fpSigBV x) =
    if A == B then fpRSigBV x else fpRSigBV x * 2
  have hA : A.toNat = ((x.toNat + 32768) % 2 ^ 32) / 2 ^ 23 % 256 :=
    fpRExp_toNat x
  have hB : B.toNat = x.toNat / 2 ^ 23 % 256 :=
    fpExp_toNat x
  by_cases hc : A == B
  · rw [if_pos hc]
    apply BitVec.eq_of_toNat_eq
    rw [hL, hR]
    have h : ((x.toNat + 32768) % 2 ^ 32) / 2 ^ 23 % 256 =
        x.toNat / 2 ^ 23 % 256 := by
      have h2 : A.toNat = B.toNat := BitVec.toNat_eq.mp (beq_iff_eq.mp hc)
      rwa [hA, hB] at h2
    omega
  · rw [if_neg hc]
    apply BitVec.eq_of_toNat_eq
    rw [hL, fpRSigBV_toNat_mul_two, hR]
    have h : ¬ (((x.toNat + 32768) % 2 ^ 32) / 2 ^ 23 % 256 =
        x.toNat / 2 ^ 23 % 256) := by
      intro heq
      apply hc
      apply beq_iff_eq.mpr
      apply BitVec.toNat_eq.mpr
      rw [hA, hB]
      exact heq
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- The exponent field either stays or increments by one (kernel-checked). -/
theorem fpRExp_bv_cases (x : Word) (hE : ((x >>> 23) &&& 0xFF) ≤ (254 : Word)) :
    (((x + 0x8000) >>> 23) &&& 0xFF) = ((x >>> 23) &&& 0xFF) ∨
    (((x + 0x8000) >>> 23) &&& 0xFF) = ((x >>> 23) &&& 0xFF) + 1 := by
  have ha : ((x >>> 23) &&& 0xFF).toNat = (x.toNat / 2 ^ 23) % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have h255 : BitVec.toNat (0xFF : Word) = 255 := by decide
    rw [h255, Nat.shiftRight_eq_div_pow]
    have h255' : (255 : Nat) = 2 ^ 8 - 1 := by decide
    rw [h255', Nat.and_two_pow_sub_one_eq_mod]
  have hb : (((x + 0x8000) >>> 23) &&& 0xFF).toNat = ((x.toNat + 32768) / 2 ^ 23) % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_add]
    have h255 : BitVec.toNat (0xFF : Word) = 255 := by decide
    have h8000 : BitVec.toNat (0x8000 : Word) = 32768 := by decide
    rw [h255, h8000, Nat.shiftRight_eq_div_pow]
    have h255' : (255 : Nat) = 2 ^ 8 - 1 := by decide
    rw [h255', Nat.and_two_pow_sub_one_eq_mod]
    have h32 : 2 ^ 32 = 2 ^ 23 * 512 := by decide
    rw [h32, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 512)
  have hle : (x.toNat / 2 ^ 23) % 256 ≤ 254 := by
    rw [← ha]
    exact BitVec.le_def.mp hE
  have hdiv := Nat.add_div (a := x.toNat) (b := 32768) (c := 2 ^ 23) (by decide)
  have key : (((x + 0x8000) >>> 23) &&& 0xFF).toNat = ((x >>> 23) &&& 0xFF).toNat ∨
      (((x + 0x8000) >>> 23) &&& 0xFF).toNat = ((x >>> 23) &&& 0xFF).toNat + 1 := by
    rw [hb, ha]
    rw [hdiv]
    have hsmall : (32768 : Nat) / 2 ^ 23 = 0 := by decide
    rw [hsmall, Nat.add_zero]
    by_cases hc : 2 ^ 23 ≤ x.toNat % 2 ^ 23 + 32768 % 2 ^ 23
    · rw [if_pos hc]
      right
      have hq : (x.toNat / 2 ^ 23 + 1) % 256 = (x.toNat / 2 ^ 23) % 256 + 1 := by
        omega
      rw [hq]
    · rw [if_neg hc]
      left
      rfl
  rcases key with h | h
  · left
    exact BitVec.eq_of_toNat_eq h
  · right
    refine BitVec.eq_of_toNat_eq ?_
    show ((x + 0x8000) >>> 23 &&& 0xFF).toNat = (((x >>> 23) &&& 0xFF) + 1).toNat
    rw [BitVec.toNat_add]
    have h1 : BitVec.toNat (1 : Word) = 1 := by decide
    rw [h1, h]
    omega

theorem fpExp_succ_toNat (x : Word) (hE : ((x >>> 23) &&& 0xFF) ≤ (254 : Word)) :
    (((x >>> 23) &&& 0xFF) + 1).toNat = fpExp x + 1 := by
  rw [BitVec.toNat_add]
  have h1v : BitVec.toNat (1 : BitVec 32) = 1 := by decide
  rw [h1v]
  have hle : ((x >>> 23) &&& 0xFF).toNat ≤ 254 := by
    have := (BitVec.le_def.mp hE)
    simpa using this
  have h2 : (((x >>> 23) &&& 0xFF).toNat + 1) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2]
  rfl

theorem fpRExp_carry (x : Word) (hE : ((x >>> 23) &&& 0xFF) ≤ (254 : Word))
    (hneq : (((x + 0x8000) >>> 23) &&& 0xFF) ≠ ((x >>> 23) &&& 0xFF)) :
    fpRExp x = fpExp x + 1 := by
  rcases fpRExp_bv_cases x hE with h | h
  · exact absurd h hneq
  · have h' : (((x + 0x8000) >>> 23) &&& 0xFF).toNat =
        (((x >>> 23) &&& 0xFF) + 1).toNat := congrArg BitVec.toNat h
    unfold fpRExp fpExp
    exact h'.trans (fpExp_succ_toNat x hE)

set_option maxRecDepth 1000000 in
/-- The scaled input significand and the scaled rounded high half agree. -/
theorem fp32Scaled_roundBits_eq (x : Word) (hE : ((x >>> 23) &&& 0xFF) ≤ (254 : Word)) :
    ((halfUpRoundBits (fpSigBV x)).toNat : Int) * (2 : Int) ^ (fpExp x) =
      ((fpRSigBV x).toNat : Int) * (2 : Int) ^ (fpRExp x) := by
  by_cases hc : (((x + 0x8000) >>> 23) &&& 0xFF) == ((x >>> 23) &&& 0xFF)
  · have hbeq : (((x + 0x8000) >>> 23) &&& 0xFF) = ((x >>> 23) &&& 0xFF) := by
      simpa using hc
    have hbits := halfUpRoundBits_bits_bv x
    rw [if_pos hc] at hbits
    have hR : (halfUpRoundBits (fpSigBV x)).toNat = (fpRSigBV x).toNat := by rw [hbits]
    have hEeq : fpRExp x = fpExp x := by
      unfold fpRExp fpExp
      exact congrArg BitVec.toNat hbeq
    rw [hR, hEeq]
  · have hbits := halfUpRoundBits_bits_bv x
    rw [if_neg hc] at hbits
    have hR : (halfUpRoundBits (fpSigBV x)).toNat = 2 * (fpRSigBV x).toNat := by
      rw [hbits, fpRSigBV_toNat_mul_two]
    have hE1 := fpRExp_carry x hE (by simpa using hc)
    rw [hR, hE1]
    push_cast
    rw [show (2 : Int) ^ (fpExp x + 1) = 2 * (2 : Int) ^ (fpExp x) by
      rw [Int.pow_succ, Int.mul_comm]]
    rw [Int.mul_left_comm ((fpRSigBV x).toNat) 2 ((2 : Int) ^ (fpExp x)), Int.mul_assoc]

theorem fp32Scaled_congr (s : Bool) {a b e f : Nat}
    (h : (a : Int) * (2 : Int) ^ e = (b : Int) * (2 : Int) ^ f) :
    fp32Scaled s b f = fp32Scaled s a e := by
  cases s <;> simp [fp32Scaled, h]

set_option maxRecDepth 1000000 in
/-- The word-level half-ulp bound for normalized FP32 inputs. -/
theorem bf16RoundHalfUp_word_halfUlp (x : Word)
    (hE : ((x >>> 23) &&& 0xFF) ≤ (254 : Word)) :
    fp32Scaled (fpNeg x) (fpRSig x) (fpRExp x) -
        fp32Scaled (fpNeg x) (fpSig x) (fpExp x) ≤ (2 : Int) ^ (fpExp x + 15) ∧
    fp32Scaled (fpNeg x) (fpSig x) (fpExp x) -
        fp32Scaled (fpNeg x) (fpRSig x) (fpRExp x) ≤ (2 : Int) ^ (fpExp x + 15) := by
  have hscaled := fp32Scaled_roundBits_eq x hE
  have hsub : fp32Scaled (fpNeg x) (fpRSig x) (fpRExp x) =
      fp32Scaled (fpNeg x) (halfUpRoundBits (fpSigBV x)).toNat (fpExp x) :=
    fp32Scaled_congr (fpNeg x) hscaled
  have hb := fp32Scaled_halfUlp (fpNeg x) (fpSigBV x) (fpExp x)
  rw [hsub]
  exact hb

end IntelGpu
