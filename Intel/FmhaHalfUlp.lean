-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaBf16HalfUp
public meta import Std.Tactic.BVDecide.Reflect

@[expose] public section

/-!
# Half-ulp bound for the P rounding

The P conversion adds `0x8000` to the FP32 word and keeps the high 16 bits.
On the 24-bit significand (`2^23 + mantissa`) this is a round-to-multiple of
`2^16`; the result stays within half an ulp (`0x8000`) of the input:

* `halfUpRoundBits_upper`: `r <= m + 0x8000`,
* `halfUpRoundBits_lower`: `m <= r + 0x8000`,
* `halfUpRoundBits_low_zero`: `r` has zero low 16 bits.

This is the exact-integer core of the float-valued half-ulp bound; the
exponent scaling and the carry to the next binade are separate.
-/

namespace IntelGpu

/-- The rounded 24-bit significand, in a 25-bit accumulator. -/
def halfUpRoundBits (m : BitVec 24) : BitVec 25 :=
  (((m.zeroExtend 25) + 0x8000) >>> 16) <<< 16

theorem halfUpRoundBits_upper (m : BitVec 24) :
    halfUpRoundBits m ≤ m.zeroExtend 25 + 0x8000 := by
  unfold halfUpRoundBits
  bv_decide

theorem halfUpRoundBits_lower (m : BitVec 24) :
    m.zeroExtend 25 ≤ halfUpRoundBits m + 0x8000 := by
  unfold halfUpRoundBits
  bv_decide

theorem halfUpRoundBits_low_zero (m : BitVec 24) :
    halfUpRoundBits m &&& 0xFFFF = 0 := by
  unfold halfUpRoundBits
  bv_decide

end IntelGpu
