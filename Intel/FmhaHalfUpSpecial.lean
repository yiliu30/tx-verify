-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaHalfUlpSub
public import Intel.Bf16Fields

@[expose] public section

/-!
# Infinity and NaN edge cases

The half-up conversion keeps the high 16 bits of `x + 0x8000`.

* Infinities stay infinities (`bf16RoundHalfUp_posInf`/`_negInf`).
* A NaN whose top seven mantissa bits survive and whose low bits do not
  carry remains a NaN (`bf16RoundHalfUp_nan_high`).
* A NaN with only low payload bits loses them and becomes infinity
  (`bf16RoundHalfUp_nan_payload_lost`).
* A payload large enough to carry into the exponent can wrap; the all-ones
  case is the documented counterexample (`bf16RoundHalfUp_nan_wrap`).

The finite normal and subnormal bounds are stages 298-301.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
theorem bf16RoundHalfUp_posInf : bf16RoundHalfUp 0x7F800000 = 0x7F80 := by decide

set_option maxRecDepth 1000000 in
theorem bf16RoundHalfUp_negInf : bf16RoundHalfUp 0xFF800000 = 0xFF80 := by decide

set_option maxRecDepth 1000000 in
/-- Low-only NaN payloads are dropped and the result is infinity. -/
theorem bf16RoundHalfUp_nan_payload_lost : bf16RoundHalfUp 0x7F800001 = 0x7F80 := by
  decide

set_option maxRecDepth 1000000 in
/-- The all-ones NaN payload carries through the exponent and wraps. -/
theorem bf16RoundHalfUp_nan_wrap : bf16RoundHalfUp 0x7FFFFFFF = 0x8000 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- A NaN with a surviving high payload and no carry stays a NaN
(kernel-checked). -/
theorem bf16RoundHalfUp_nan_high (x : Word)
    (hE : ((x >>> 23) &&& 0xFF) = 0xFF)
    (hM : ((x >>> 16) &&& 0x7F) ≠ 0)
    (hNoCarry : (x &&& 0x7FFFFF) < (0x7F8000 : Word)) :
    ((bf16RoundHalfUp x >>> 7) &&& 0xFF) = 0xFF ∧
    (bf16RoundHalfUp x &&& 0x7F) ≠ 0 := by
  have hE' : (x.toNat / 2 ^ 23) % 256 = 255 := by
    rw [← word_exp_toNat]
    exact congrArg BitVec.toNat hE
  have hM' : (x.toNat / 2 ^ 16) % 128 ≠ 0 := by
    intro h
    apply hM
    apply BitVec.eq_of_toNat_eq
    rw [word_hi7_toNat]
    have h0 : BitVec.toNat (0 : Word) = 0 := by decide
    rw [h0]
    exact h
  have hNC : x.toNat % 2 ^ 23 < 8355840 := by
    have := BitVec.lt_def.mp hNoCarry
    rwa [word_mant_toNat] at this
  have hX : x.toNat = 2 ^ 23 * (x.toNat / 2 ^ 23) + x.toNat % 2 ^ 23 := (Nat.div_add_mod _ _).symm
  have h23 : (2 : Nat) ^ 23 = 8388608 := by decide
  have h16 : (2 : Nat) ^ 16 = 65536 := by decide
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h7 : (2 : Nat) ^ 7 = 128 := by decide
  have h8 : (2 : Nat) ^ 8 = 256 := by decide
  have hq : x.toNat / 2 ^ 23 ≤ 511 := by
    have := x.isLt
    omega
  -- no wrap
  have hnowrap : x.toNat + 32768 < 2 ^ 32 := by omega
  -- quotient split
  have hsplit : (x.toNat + 32768) / 2 ^ 16 =
      128 * (x.toNat / 2 ^ 23) + (x.toNat % 2 ^ 23 + 32768) / 2 ^ 16 := by
    conv =>
      lhs
      rw [hX]
    rw [show 2 ^ 23 * (x.toNat / 2 ^ 23) + x.toNat % 2 ^ 23 + 32768
          = (x.toNat % 2 ^ 23 + 32768) + (x.toNat / 2 ^ 23 * 128) * 2 ^ 16 by omega]
    rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 16)]
    omega
  have hc : (x.toNat % 2 ^ 23 + 32768) / 2 ^ 16 < 128 := by
    have : x.toNat % 2 ^ 23 + 32768 < 2 ^ 23 := by omega
    omega
  have hH : (bf16RoundHalfUp x).toNat =
      (128 * (x.toNat / 2 ^ 23) + (x.toNat % 2 ^ 23 + 32768) / 2 ^ 16) % 2 ^ 16 := by
    rw [bf16_toNat, Nat.mod_eq_of_lt hnowrap, hsplit]
  constructor
  · apply BitVec.eq_of_toNat_eq
    show ((bf16RoundHalfUp x >>> 7) &&& (0xFF : Bf16)).toNat = (0xFF : Bf16).toNat
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have h255 : BitVec.toNat (0xFF : Bf16) = 255 := by decide
    rw [h255, Nat.shiftRight_eq_div_pow]
    have h255' : (255 : Nat) = 2 ^ 8 - 1 := by decide
    rw [h255', Nat.and_two_pow_sub_one_eq_mod, hH]
    omega
  · intro h
    have hz : (bf16RoundHalfUp x &&& (0x7F : Bf16)).toNat = 0 := by
      rw [show (bf16RoundHalfUp x &&& (0x7F : Bf16)) = 0 from h]
      decide
    rw [BitVec.toNat_and, hH] at hz
    have h127 : BitVec.toNat (0x7F : Bf16) = 127 := by decide
    rw [h127] at hz
    have h7' : (127 : Nat) = 2 ^ 7 - 1 := by decide
    rw [h7', Nat.and_two_pow_sub_one_eq_mod] at hz
    -- hz : (...) % 2^16 % 128 = 0  -> c = 0
    have hc0 : (x.toNat % 2 ^ 23 + 32768) / 2 ^ 16 = 0 := by omega
    have : x.toNat % 2 ^ 23 + 32768 < 2 ^ 16 := by
      rcases (Nat.div_eq_zero_iff.mp hc0) with h | h
      · omega
      · exact h
    have hm : x.toNat % 2 ^ 23 < 65536 := by omega
    have : (x.toNat / 2 ^ 16) % 128 = 0 := by
      have := Nat.div_add_mod x.toNat (2 ^ 23)
      omega
    exact hM' this

end IntelGpu
