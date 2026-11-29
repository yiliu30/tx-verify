-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaHalfUpSpecial

@[expose] public section

/-!
# FP32 field accessors at the `Nat` level

The remaining bf16 proofs need the FP32 fields as `Nat` values so they can
be reasoned about with `omega` and the `Nat` div/mod lemmas rather than by
`bv_decide`:

* `word_exp_toNat`: the biased exponent is `(x / 2^23) % 256`;
* `word_mant_toNat`: the mantissa is `x % 2^23`;
* `word_hi7_toNat`: the top seven mantissa bits are `(x / 2^16) % 128`;
* `bf16_toNat`: the half-up high half is `((x + 2^15) % 2^32) / 2^16 % 2^16`.

All four are kernel-checked.
-/

namespace IntelGpu

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem word_exp_toNat (x : Word) : ((x >>> 23) &&& 0xFF).toNat = (x.toNat / 2 ^ 23) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have h255 : BitVec.toNat (0xFF : Word) = 255 := by decide
  rw [h255, Nat.shiftRight_eq_div_pow]
  have h255' : (255 : Nat) = 2 ^ 8 - 1 := by decide
  rw [h255', Nat.and_two_pow_sub_one_eq_mod]

theorem word_mant_toNat (x : Word) : (x &&& 0x7FFFFF).toNat = x.toNat % 2 ^ 23 := by
  rw [BitVec.toNat_and]
  have h : BitVec.toNat (0x7FFFFF : Word) = 8388607 := by decide
  rw [h]
  have h' : (8388607 : Nat) = 2 ^ 23 - 1 := by decide
  rw [h', Nat.and_two_pow_sub_one_eq_mod]

theorem word_hi7_toNat (x : Word) : ((x >>> 16) &&& 0x7F).toNat = (x.toNat / 2 ^ 16) % 128 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have h: BitVec.toNat (0x7F : Word) = 127 := by decide
  rw [h, Nat.shiftRight_eq_div_pow]
  have h' : (127 : Nat) = 2 ^ 7 - 1 := by decide
  rw [h', Nat.and_two_pow_sub_one_eq_mod]

theorem bf16_toNat (x : Word) :
    (bf16RoundHalfUp x).toNat = ((x.toNat + 32768) % 2 ^ 32) / 2 ^ 16 % 2 ^ 16 := by
  unfold bf16RoundHalfUp
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add]
  have h8000 : BitVec.toNat (0x8000 : Word) = 32768 := by decide
  rw [h8000, Nat.shiftRight_eq_div_pow]

end IntelGpu
