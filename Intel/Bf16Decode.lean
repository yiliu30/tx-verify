-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp16Shape
public import Intel.Fp16Bits
public import Intel.TlaWordBits
public meta import Std.Tactic.BVDecide.Reflect

@[expose] public section

/-!
# A bit-level BF16 decode

The SYCL-TLA GEMM's DPAS sources are `:bf` registers: each 32-bit register
holds two BF16 values (sign, 8-bit biased exponent, 7-bit mantissa). This
module grounds the source bits in the same `Fixed` value model used for FP16.

`decodeBf16` mirrors `Intel.Fp16Bits.decode`: it accepts finite normalized
values with a biased exponent at least the bias and rejects NaN, infinity,
subnormals and fractional values. The scale is `2^-7` (`Fixed.mag` is the
significand times `2^exp`), so the existing exact-grid results apply unchanged.

`bf16ToWord` embeds the 16-bit pattern in the high half of a 32-bit word, which
is the bit-level BF16-to-FP32 relationship.
-/

namespace IntelGpu

/-- The BF16 bit pattern. -/
abbrev Bf16 := BitVec 16

def bf16Sign (w : Bf16) : Bool := (w >>> 15) != 0

def bf16Exp (w : Bf16) : Nat := ((w >>> 7) &&& 0xFF).toNat

def bf16Mant (w : Bf16) : Nat := (w &&& 0x7F).toNat

/-- Decode a BF16 word into a `Fixed` value, or `none` outside the normalized
finite fragment. -/
def decodeBf16 (w : Bf16) : Option Fixed :=
  if bf16Exp w = 255 then none
  else if bf16Exp w = 0 then none
  else if bf16Exp w < 127 then none
  else
    some { sign := bf16Sign w, mant := 128 + bf16Mant w, exp := bf16Exp w - 127 }

/-- A successful decode pins down the fields. -/
theorem decodeBf16_some (w : Bf16) (v : Fixed) (h : decodeBf16 w = some v) :
    v.mant = 128 + bf16Mant w ∧ v.exp = bf16Exp w - 127 ∧ v.sign = bf16Sign w := by
  unfold decodeBf16 at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl⟩

/-- A decoded word is never NaN or infinite. -/
theorem decodeBf16_exp_ne (w : Bf16) (v : Fixed) (h : decodeBf16 w = some v) :
    bf16Exp w ≠ 255 := by
  intro hc
  simp [decodeBf16, hc] at h

/-- The BF16 bit pattern embedded in the high half of a 32-bit word. -/
def bf16ToWord (w : Bf16) : Word := (w.zeroExtend 32) <<< 16

/-- Two BF16 values packed in one 32-bit register: low half first. -/
def bf16Pair (lo hi : Bf16) : Word :=
  (lo.zeroExtend 32) ||| ((hi.zeroExtend 32) <<< 16)

theorem bf16ToWord_one : bf16ToWord 0x3F80 = 0x3F800000 := by decide

theorem bf16ToWord_neg_one : bf16ToWord 0xBF80 = 0xBF800000 := by decide

theorem bf16ToWord_two : bf16ToWord 0x4000 = 0x40000000 := by decide


/-! ## Packed-half bit algebra (kernel-checked) -/

theorem and_mask16_of_lt (x : Word) (h : x.toNat < 2 ^ 16) : x &&& 0xFFFF = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h255 : BitVec.toNat (65535 : Word) = 65535 := by decide
  rw [h255]
  have h2 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem zeroExtend16_lt (lo : Bf16) : (lo.zeroExtend 32).toNat < 2 ^ 16 := by
  rw [BitVec.toNat_setWidth]
  have := lo.isLt
  omega

theorem zeroExtend_and_mask (lo : Bf16) : lo.zeroExtend 32 &&& 0xFFFF = lo.zeroExtend 32 :=
  and_mask16_of_lt _ (zeroExtend16_lt lo)

theorem truncate_zeroExtend (lo : Bf16) : (lo.zeroExtend 32).truncate 16 = lo := by
  rw [BitVec.truncate_eq_setWidth]
  show (lo.setWidth 32).setWidth 16 = lo
  rw [BitVec.setWidth_setWidth_of_le (x := lo) (by decide : 16 ≤ 32)]
  exact BitVec.setWidth_eq lo

theorem or_shift_ushr16_zeroExtend (a b : Bf16) :
    (a.zeroExtend 32 ||| b.zeroExtend 32 <<< 16) >>> 16 = b.zeroExtend 32 := by
  have h1 : a.zeroExtend 32 &&& 0xFFFF = a.zeroExtend 32 := zeroExtend_and_mask a
  have h2 : b.zeroExtend 32 &&& 0xFFFF = b.zeroExtend 32 := zeroExtend_and_mask b
  rw [← h1, ← h2]
  exact or_shift_ushr16 _ _

theorem or_shift_land16_zeroExtend (a b : Bf16) :
    (a.zeroExtend 32 ||| b.zeroExtend 32 <<< 16) &&& 0xFFFF = a.zeroExtend 32 := by
  have h1 : a.zeroExtend 32 &&& 0xFFFF = a.zeroExtend 32 := zeroExtend_and_mask a
  have h2 : b.zeroExtend 32 &&& 0xFFFF = b.zeroExtend 32 := zeroExtend_and_mask b
  rw [← h1, ← h2]
  exact and_or_shift_land16 _ _

theorem bf16Pair_low (lo hi : Bf16) :
    bf16Pair lo hi &&& 0xFFFF = lo.zeroExtend 32 := by
  unfold bf16Pair
  exact or_shift_land16_zeroExtend lo hi

theorem bf16Pair_high (lo hi : Bf16) :
    (bf16Pair lo hi >>> 16) &&& 0xFFFF = hi.zeroExtend 32 := by
  unfold bf16Pair
  rw [or_shift_ushr16_zeroExtend, zeroExtend_and_mask]

theorem decodeBf16_one : decodeBf16 0x3F80 = some ⟨false, 128, 0⟩ := by decide

theorem decodeBf16_neg_one : decodeBf16 0xBF80 = some ⟨true, 128, 0⟩ := by decide

theorem decodeBf16_two : decodeBf16 0x4000 = some ⟨false, 128, 1⟩ := by decide

theorem decodeBf16_four : decodeBf16 0x4080 = some ⟨false, 128, 2⟩ := by decide

theorem decodeBf16_nan : decodeBf16 0x7FC0 = none := by decide

theorem decodeBf16_inf : decodeBf16 0x7F80 = none := by decide

theorem decodeBf16_subnormal : decodeBf16 0x0001 = none := by decide

theorem decodeBf16_fractional : decodeBf16 0x3F00 = none := by decide

end IntelGpu
