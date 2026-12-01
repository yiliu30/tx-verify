-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32Flush
public import Intel.Fp32MulOverflow

@[expose] public section

/-!
# The FTZ-flushed subnormal multiply result

Hardware with flush-to-zero returns signed zero for a subnormal product.
`f32SubMulWordFTZ` applies the flush to the stage-475 model word; the
result is the signed zero of the product sign, decodes as `.zero`, and
has zero subnormal value.
-/

namespace IntelGpu

/-- The subnormal multiply word after the FTZ flush. -/
def f32SubMulWordFTZ (s : Bool) (a b : Word) : Word :=
  f32FlushSub (f32SubMulWord s a b)

/-- The flushed model word is the signed zero of the product sign. -/
theorem f32SubMulWordFTZ_eq (a b : Word) (s : Bool)
    (hf23 : f32SubMulFrac a b < 2 ^ 23) :
    f32SubMulWordFTZ s a b = fp32Zero s := by
  unfold f32SubMulWordFTZ
  by_cases h : f32SubMulFrac a b = 0
  · rw [f32FlushSub_f32SubMulWord_zero a b s h]
    unfold f32SubMulWord
    rw [h]
    rfl
  · rw [f32FlushSub_f32SubMulWord a b s hf23 h]
    rfl

/-- The flushed model word decodes as signed zero. -/
theorem decodeF32_f32SubMulWordFTZ (a b : Word) (s : Bool)
    (hf23 : f32SubMulFrac a b < 2 ^ 23) :
    decodeF32 (f32SubMulWordFTZ s a b) = .zero s := by
  rw [f32SubMulWordFTZ_eq a b s hf23]
  exact decodeF32_fp32Zero s

/-- The flushed model word has zero subnormal value. -/
theorem f32SubValue_f32SubMulWordFTZ (a b : Word) (s : Bool)
    (hf23 : f32SubMulFrac a b < 2 ^ 23) :
    f32SubValue (f32SubMulWordFTZ s a b) = 0 := by
  rw [f32SubMulWordFTZ_eq a b s hf23]
  show f32SubValue (encodeF32Normal s 0 0) = 0
  rw [f32SubValue_encode s 0 (by decide), Rat.div_def]
  simp


end IntelGpu
