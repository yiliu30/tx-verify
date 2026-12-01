-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32Flush
public import Intel.Fp32MulOverflow

@[expose] public section

/-!
# DAZ operand composition

Denormals-are-zero treats subnormal operands as signed zeros. The flush is
transparent on normal operands, and a flushed subnormal operand makes the
IEEE class multiply return signed zero.
-/

namespace IntelGpu

/-- DAZ is transparent on normal operand pairs. -/
theorem fp32MulFull_flush_normal (a b : Word)
    (ha : 1 ≤ f32Exp a) (hb : 1 ≤ f32Exp b) :
    fp32MulFull (f32FlushSub a) (f32FlushSub b) = fp32MulFull a b := by
  rw [f32FlushSub_normal a ha, f32FlushSub_normal b hb]

/-- A flushed subnormal operand decodes as signed zero. -/
theorem decodeF32_flushSub_subnormal (a : Word)
    (ha : f32Exp a = 0) (hfa : f32Frac a ≠ 0) :
    decodeF32 (f32FlushSub a) = .zero (f32Sign a) := by
  rw [f32FlushSub_subnormal a ha hfa]
  exact decodeF32_fp32Zero (f32Sign a)

/-- A flushed subnormal left operand yields signed zero. -/
theorem fp32MulFull_flush_left_subnormal (a b : Word)
    (ha : f32Exp a = 0) (hfa : f32Frac a ≠ 0)
    (hb1 : 1 ≤ f32Exp b) (hb2 : f32Exp b ≤ 254) :
    fp32MulFull (f32FlushSub a) b = fp32Zero (f32Sign a != f32Sign b) := by
  have hda := decodeF32_flushSub_subnormal a ha hfa
  have hdb := decodeF32_normal b hb1 hb2
  simp [fp32MulFull, fp32MulClass, hda, hdb]

/-- A flushed subnormal right operand yields signed zero. -/
theorem fp32MulFull_flush_right_subnormal (a b : Word)
    (ha1 : 1 ≤ f32Exp a) (ha2 : f32Exp a ≤ 254)
    (hb : f32Exp b = 0) (hfb : f32Frac b ≠ 0) :
    fp32MulFull a (f32FlushSub b) = fp32Zero (f32Sign a != f32Sign b) := by
  have hda := decodeF32_normal a ha1 ha2
  have hdb := decodeF32_flushSub_subnormal b hb hfb
  simp [fp32MulFull, fp32MulClass, hda, hdb]

/-- Two flushed subnormal operands yield signed zero. -/
theorem fp32MulFull_flush_both_subnormal (a b : Word)
    (ha : f32Exp a = 0) (hfa : f32Frac a ≠ 0)
    (hb : f32Exp b = 0) (hfb : f32Frac b ≠ 0) :
    fp32MulFull (f32FlushSub a) (f32FlushSub b) =
      fp32Zero (f32Sign a != f32Sign b) := by
  have hda := decodeF32_flushSub_subnormal a ha hfa
  have hdb := decodeF32_flushSub_subnormal b hb hfb
  simp [fp32MulFull, fp32MulClass, hda, hdb]


end IntelGpu
