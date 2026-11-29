-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Asm

@[expose] public section

/-!
# Packing two 32-bit words into one 64-bit word

Both the loop vector add's size register and the dword/qword view assemble a
64-bit value from a low and a high 32-bit word. This module proves the packing
identities at the `Nat`/`BitVec` level, without `bv_decide` certificates:

* `packWords_eq_append`: packing is the high word appended to the low word;
* `packWords_truncate` and `packWords_shift_truncate`: truncation recovers the
  two halves;
* `packWords_id`: splitting and repacking a 64-bit word is the identity.
-/

namespace IntelGpu

/-- The 64-bit word formed from a low and a high 32-bit word. -/
def packWords (lo hi : Word) : Addr :=
  lo.zeroExtend 64 ||| ((hi.zeroExtend 64) <<< 32)

theorem packWords_toNat (lo hi : Word) :
    (packWords lo hi).toNat = hi.toNat <<< 32 ||| lo.toNat := by
  unfold packWords
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  have hlo : lo.toNat % 2 ^ 64 = lo.toNat := by
    rw [Nat.mod_eq_of_lt]
    omega
  have hhiMod : hi.toNat % 2 ^ 64 = hi.toNat := by
    rw [Nat.mod_eq_of_lt]
    omega
  have hhi : hi.toNat <<< 32 % 2 ^ 64 = hi.toNat <<< 32 := by
    rw [Nat.mod_eq_of_lt, Nat.shiftLeft_eq]
    omega
  rw [hlo, hhiMod, hhi]
  exact Nat.or_comm _ _

theorem packWords_eq_append (lo hi : Word) : packWords lo hi = hi ++ lo := by
  apply BitVec.eq_of_toNat_eq
  rw [packWords_toNat, BitVec.toNat_append]

theorem packWords_truncate (lo hi : Word) : (packWords lo hi).truncate 32 = lo := by
  rw [BitVec.truncate_eq_setWidth, packWords_eq_append,
    BitVec.setWidth_append_eq_right]

theorem packWords_shift_truncate (lo hi : Word) :
    ((packWords lo hi) >>> 32).truncate 32 = hi := by
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_ushiftRight_eq_extractLsb,
    packWords_eq_append, BitVec.extractLsb'_append_eq_left]

theorem packWords_id (v : Addr) :
    packWords (v.truncate 32) ((v >>> 32).truncate 32) = v := by
  rw [packWords_eq_append, BitVec.truncate_eq_setWidth,
    BitVec.truncate_eq_setWidth, BitVec.setWidth_ushiftRight_eq_extractLsb,
    BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64)]
  exact BitVec.extractLsb'_append_extractLsb'

end IntelGpu
