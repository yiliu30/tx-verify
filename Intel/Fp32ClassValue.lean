-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32DAZ
public import Intel.Fp32SignedValue

@[expose] public section

/-!
# The class-aware FP32 value

`f32Value` reads normal words only. `f32ClassValue` dispatches on the
IEEE class: normal words keep their signed value, subnormals read the
subnormal value, and zeros, infinities and NaNs read zero. Under FTZ a
flushed subnormal operand therefore contributes zero to a product.
-/

namespace IntelGpu

/-- The class-aware signed FP32 value. -/
def f32ClassValue (x : Word) : Rat :=
  match decodeF32 x with
  | .normal s _ _ => if s then -f32Value x else f32Value x
  | .subnormal s _ => if s then -f32SubValue x else f32SubValue x
  | _ => 0

/-- Normal words read as the signed value. -/
theorem f32ClassValue_normal (x : Word) (h1 : 1 ≤ f32Exp x)
    (h2 : f32Exp x ≤ 254) :
    f32ClassValue x = f32SignedValue x := by
  unfold f32ClassValue f32SignedValue
  rw [decodeF32_normal x h1 h2]

/-- Subnormal words read as the signed subnormal value. -/
theorem f32ClassValue_subnormal (x : Word) (he : f32Exp x = 0)
    (hf : f32Frac x ≠ 0) :
    f32ClassValue x = (if f32Sign x then -f32SubValue x else f32SubValue x) := by
  unfold f32ClassValue
  rw [decodeF32_subnormal x he hf]

/-- Zeros read as zero. -/
theorem f32ClassValue_zero (x : Word) (he : f32Exp x = 0)
    (hf : f32Frac x = 0) : f32ClassValue x = 0 := by
  unfold f32ClassValue
  rw [decodeF32_zero x he hf]

/-- Infinities read as zero. -/
theorem f32ClassValue_inf (x : Word) (he : f32Exp x = 255)
    (hf : f32Frac x = 0) : f32ClassValue x = 0 := by
  unfold f32ClassValue
  rw [decodeF32_inf x he hf]

/-- NaNs read as zero. -/
theorem f32ClassValue_nan (x : Word) (he : f32Exp x = 255)
    (hf : f32Frac x ≠ 0) : f32ClassValue x = 0 := by
  unfold f32ClassValue
  rw [decodeF32_nan x he hf]

/-- Signed zeros read as zero. -/
theorem f32ClassValue_fp32Zero (s : Bool) : f32ClassValue (fp32Zero s) = 0 :=
  f32ClassValue_zero (fp32Zero s) (f32Exp_fp32Zero s) (f32Frac_fp32Zero s)

/-- A flushed subnormal operand reads as zero. -/
theorem f32ClassValue_flushSub_subnormal (a : Word) (ha : f32Exp a = 0)
    (hfa : f32Frac a ≠ 0) : f32ClassValue (f32FlushSub a) = 0 := by
  rw [f32FlushSub_subnormal a ha hfa]
  exact f32ClassValue_fp32Zero (f32Sign a)

/-- Under FTZ, a subnormal left operand makes the product value zero. -/
theorem f32ClassValue_fp32MulFull_flush_left_subnormal (a b : Word)
    (ha : f32Exp a = 0) (hfa : f32Frac a ≠ 0)
    (hb1 : 1 ≤ f32Exp b) (hb2 : f32Exp b ≤ 254) :
    f32ClassValue (fp32MulFull (f32FlushSub a) b) = 0 := by
  rw [fp32MulFull_flush_left_subnormal a b ha hfa hb1 hb2]
  exact f32ClassValue_fp32Zero (f32Sign a != f32Sign b)

/-- Under FTZ, a subnormal right operand makes the product value zero. -/
theorem f32ClassValue_fp32MulFull_flush_right_subnormal (a b : Word)
    (ha1 : 1 ≤ f32Exp a) (ha2 : f32Exp a ≤ 254)
    (hb : f32Exp b = 0) (hfb : f32Frac b ≠ 0) :
    f32ClassValue (fp32MulFull a (f32FlushSub b)) = 0 := by
  rw [fp32MulFull_flush_right_subnormal a b ha1 ha2 hb hfb]
  exact f32ClassValue_fp32Zero (f32Sign a != f32Sign b)

/-- Under FTZ, two subnormal operands make the product value zero. -/
theorem f32ClassValue_fp32MulFull_flush_both_subnormal (a b : Word)
    (ha : f32Exp a = 0) (hfa : f32Frac a ≠ 0)
    (hb : f32Exp b = 0) (hfb : f32Frac b ≠ 0) :
    f32ClassValue (fp32MulFull (f32FlushSub a) (f32FlushSub b)) = 0 := by
  rw [fp32MulFull_flush_both_subnormal a b ha hfa hb hfb]
  exact f32ClassValue_fp32Zero (f32Sign a != f32Sign b)


end IntelGpu
