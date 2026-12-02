-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLayoutWindows
public import Intel.FmhaEpilogueFullRun

@[expose] public section

/-!
# The flat end of the layout bridge

The epilogue error chain is stated in the flat encoding: a `(16|M0)` mul
writes lanes `k = 0..15` as elements `0..15` of one register. The hardware
(split) convention writes `d` and `d + 1`. On the stored lower half the
two agree: for `k < 8` the flat step `writeTlaMasked` and the split step
`splitMul` compute the same word.

The upper flat lanes (`k = 8..15`) read elements `8..15` of the flat
source register, while the split upper half reads `s + 1`; that seam is
recorded in the layout issue and does not affect the stored 8x8 tile.
-/

namespace IntelGpu

/-- The flat epilogue step and the split step agree on the low half. -/
theorem flat_split_low (rf : RegFile) (d s j k : Nat) (hk : k < 8) :
    writeTlaMasked rf ⟨d, 0, 0, 1, 1, 1⟩ ⟨16, 0, true⟩
        (fun i => fp32Mul (rf s i) (rf 4 j)) d k =
      splitMul rf d s j d k := by
  rw [writeTlaMasked_lane16 rf d _ (by omega), splitMul_low rf d s j k hk]

end IntelGpu
