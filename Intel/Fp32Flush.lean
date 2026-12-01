-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalMul

@[expose] public section

/-!
# The FTZ flush layer

Subnormal FP32 words can be flushed to signed zero (FTZ). `f32FlushSub`
does that; the layer is idempotent, transparent on normals and on zeros,
zero-valued on subnormals, and compatible with the subnormal multiply
word.
-/

namespace IntelGpu

/-- A subnormal word: zero biased exponent and nonzero fraction. -/
def f32IsSubnormal (x : Word) : Bool :=
  (f32Exp x == 0) && (f32Frac x != 0)

/-- Flush subnormal words to signed zero. -/
def f32FlushSub (x : Word) : Word :=
  if f32IsSubnormal x then encodeF32Normal (f32Sign x) 0 0 else x

theorem f32IsSubnormal_normal (x : Word) (h : 1 ≤ f32Exp x) :
    f32IsSubnormal x = false := by
  unfold f32IsSubnormal
  have h0 : f32Exp x ≠ 0 := by omega
  simp [h0]

theorem f32IsSubnormal_subnormal (x : Word) (he : f32Exp x = 0)
    (hf : f32Frac x ≠ 0) :
    f32IsSubnormal x = true := by
  unfold f32IsSubnormal
  simp [he, hf]

theorem f32IsSubnormal_encode_zero (s : Bool) :
    f32IsSubnormal (encodeF32Normal s 0 0) = false := by
  unfold f32IsSubnormal
  rw [f32Exp_encodeF32Normal s 0 0 (by decide) (by decide)]
  rw [f32Frac_encodeF32Normal s 0 0 (by decide) (by decide)]
  simp

/-- Flushing leaves normal words unchanged. -/
theorem f32FlushSub_normal (x : Word) (h : 1 ≤ f32Exp x) :
    f32FlushSub x = x := by
  unfold f32FlushSub
  rw [f32IsSubnormal_normal x h]
  simp

/-- Flushing a subnormal word gives signed zero. -/
theorem f32FlushSub_subnormal (x : Word) (he : f32Exp x = 0)
    (hf : f32Frac x ≠ 0) :
    f32FlushSub x = encodeF32Normal (f32Sign x) 0 0 := by
  unfold f32FlushSub
  rw [f32IsSubnormal_subnormal x he hf]
  simp

/-- Signed zero is a flush fixed point. -/
theorem f32FlushSub_encode_zero (s : Bool) :
    f32FlushSub (encodeF32Normal s 0 0) = encodeF32Normal s 0 0 := by
  unfold f32FlushSub
  rw [f32IsSubnormal_encode_zero s]
  simp

/-- The flush is idempotent. -/
theorem f32FlushSub_idem (x : Word) :
    f32FlushSub (f32FlushSub x) = f32FlushSub x := by
  unfold f32FlushSub
  by_cases h : f32IsSubnormal x
  · simp [h, f32IsSubnormal_encode_zero]
  · simp [h]

/-- A flushed subnormal word has zero subnormal value. -/
theorem f32SubValue_f32FlushSub_subnormal (x : Word) (he : f32Exp x = 0)
    (hf : f32Frac x ≠ 0) : f32SubValue (f32FlushSub x) = 0 := by
  rw [f32FlushSub_subnormal x he hf]
  rw [f32SubValue_encode (f32Sign x) 0 (by decide)]
  rw [Rat.div_def]
  simp

/-- Flushing a subnormal multiply word gives signed zero. -/
theorem f32FlushSub_f32SubMulWord (a b : Word) (s : Bool)
    (hf23 : f32SubMulFrac a b < 2 ^ 23) (hnz : f32SubMulFrac a b ≠ 0) :
    f32FlushSub (f32SubMulWord s a b) = encodeF32Normal s 0 0 := by
  unfold f32SubMulWord
  rw [f32FlushSub_subnormal]
  · rw [f32Sign_encodeF32Normal s 0 (f32SubMulFrac a b) (by decide) hf23]
  · exact f32Exp_encodeF32Normal s 0 (f32SubMulFrac a b) (by decide) hf23
  · rw [f32Frac_encodeF32Normal s 0 (f32SubMulFrac a b) (by decide) hf23]
    exact hnz

/-- A zero subnormal multiply fraction is already a flush fixed point. -/
theorem f32FlushSub_f32SubMulWord_zero (a b : Word) (s : Bool)
    (h : f32SubMulFrac a b = 0) :
    f32FlushSub (f32SubMulWord s a b) = f32SubMulWord s a b := by
  unfold f32SubMulWord
  rw [h]
  exact f32FlushSub_encode_zero s


end IntelGpu
