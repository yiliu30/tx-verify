-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32MulResult
public import Intel.Fp32Decode

@[expose] public section

/-!
# IEEE-class FP32 multiply

`fp32Mul` is the finite-normal product. `fp32MulClass` adds the IEEE class
dispatch around it: NaN propagates as the canonical quiet NaN, infinities and
zeros follow the sign rules (`inf * 0` is invalid and yields the canonical
NaN), and normal operands fall back to `fp32Mul`. Subnormal operands are
documented as out of scope and also fall back to `fp32Mul`.
-/

namespace IntelGpu

/-- Canonical quiet NaN: sign 0, exponent 255, top fraction bit set. -/
def fp32QNaN : Word := encodeF32Normal false 255 (2 ^ 22)

/-- Signed infinity. -/
def fp32Inf (sign : Bool) : Word := encodeF32Normal sign 255 0

/-- Signed zero. -/
def fp32Zero (sign : Bool) : Word := encodeF32Normal sign 0 0

theorem f32Exp_fp32QNaN : f32Exp fp32QNaN = 255 :=
  f32Exp_encodeF32Normal false 255 (2 ^ 22) (by decide) (by decide)

theorem f32Frac_fp32QNaN : f32Frac fp32QNaN = 2 ^ 22 :=
  f32Frac_encodeF32Normal false 255 (2 ^ 22) (by decide) (by decide)

theorem f32Sign_fp32QNaN : f32Sign fp32QNaN = false :=
  f32Sign_encodeF32Normal false 255 (2 ^ 22) (by decide) (by decide)

theorem decodeF32_fp32QNaN : decodeF32 fp32QNaN = .nan false (2 ^ 22) := by
  rw [decodeF32_nan fp32QNaN f32Exp_fp32QNaN (by rw [f32Frac_fp32QNaN]; decide),
    f32Sign_fp32QNaN, f32Frac_fp32QNaN]

theorem f32Exp_fp32Inf (sign : Bool) : f32Exp (fp32Inf sign) = 255 :=
  f32Exp_encodeF32Normal sign 255 0 (by decide) (by decide)

theorem f32Frac_fp32Inf (sign : Bool) : f32Frac (fp32Inf sign) = 0 :=
  f32Frac_encodeF32Normal sign 255 0 (by decide) (by decide)

theorem f32Sign_fp32Inf (sign : Bool) : f32Sign (fp32Inf sign) = sign :=
  f32Sign_encodeF32Normal sign 255 0 (by decide) (by decide)

theorem decodeF32_fp32Inf (sign : Bool) : decodeF32 (fp32Inf sign) = .inf sign := by
  rw [decodeF32_inf (fp32Inf sign) (f32Exp_fp32Inf sign) (f32Frac_fp32Inf sign),
    f32Sign_fp32Inf]

theorem f32Exp_fp32Zero (sign : Bool) : f32Exp (fp32Zero sign) = 0 :=
  f32Exp_encodeF32Normal sign 0 0 (by decide) (by decide)

theorem f32Frac_fp32Zero (sign : Bool) : f32Frac (fp32Zero sign) = 0 :=
  f32Frac_encodeF32Normal sign 0 0 (by decide) (by decide)

theorem f32Sign_fp32Zero (sign : Bool) : f32Sign (fp32Zero sign) = sign :=
  f32Sign_encodeF32Normal sign 0 0 (by decide) (by decide)

theorem decodeF32_fp32Zero (sign : Bool) : decodeF32 (fp32Zero sign) = .zero sign := by
  rw [decodeF32_zero (fp32Zero sign) (f32Exp_fp32Zero sign) (f32Frac_fp32Zero sign),
    f32Sign_fp32Zero]

/-- Class-dispatching FP32 multiply. -/
def fp32MulClass (a b : Word) : Word :=
  match decodeF32 a, decodeF32 b with
  | .nan _ _, _ => fp32QNaN
  | _, .nan _ _ => fp32QNaN
  | .inf _, .zero _ => fp32QNaN
  | .zero _, .inf _ => fp32QNaN
  | .inf sa, .inf sb => fp32Inf (sa != sb)
  | .inf sa, .normal sb _ _ => fp32Inf (sa != sb)
  | .inf sa, .subnormal sb _ => fp32Inf (sa != sb)
  | .normal sa _ _, .inf sb => fp32Inf (sa != sb)
  | .subnormal sa _, .inf sb => fp32Inf (sa != sb)
  | .zero sa, .zero sb => fp32Zero (sa != sb)
  | .zero sa, .normal sb _ _ => fp32Zero (sa != sb)
  | .zero sa, .subnormal sb _ => fp32Zero (sa != sb)
  | .normal sa _ _, .zero sb => fp32Zero (sa != sb)
  | .subnormal sa _, .zero sb => fp32Zero (sa != sb)
  | _, _ => fp32Mul a b

theorem fp32MulClass_nan_left (a b : Word) (s : Bool) (p : Nat)
    (h : decodeF32 a = .nan s p) : fp32MulClass a b = fp32QNaN := by
  simp [fp32MulClass, h]

theorem fp32MulClass_nan_right (a b : Word) (s : Bool) (p : Nat)
    (h : decodeF32 b = .nan s p) : fp32MulClass a b = fp32QNaN := by
  cases hda : decodeF32 a <;> simp [fp32MulClass, hda, h]

theorem fp32MulClass_inf_zero (a b : Word) (sa sb : Bool)
    (ha : decodeF32 a = .inf sa) (hb : decodeF32 b = .zero sb) :
    fp32MulClass a b = fp32QNaN := by
  simp [fp32MulClass, ha, hb]

theorem fp32MulClass_zero_inf (a b : Word) (sa sb : Bool)
    (ha : decodeF32 a = .zero sa) (hb : decodeF32 b = .inf sb) :
    fp32MulClass a b = fp32QNaN := by
  simp [fp32MulClass, ha, hb]

theorem fp32MulClass_inf_inf (a b : Word) (sa sb : Bool)
    (ha : decodeF32 a = .inf sa) (hb : decodeF32 b = .inf sb) :
    fp32MulClass a b = fp32Inf (sa != sb) := by
  simp [fp32MulClass, ha, hb]

theorem fp32MulClass_inf_normal (a b : Word) (sa sb : Bool) (e f : Nat)
    (ha : decodeF32 a = .inf sa) (hb : decodeF32 b = .normal sb e f) :
    fp32MulClass a b = fp32Inf (sa != sb) := by
  simp [fp32MulClass, ha, hb]

theorem fp32MulClass_normal_inf (a b : Word) (sa sb : Bool) (e f : Nat)
    (ha : decodeF32 a = .normal sa e f) (hb : decodeF32 b = .inf sb) :
    fp32MulClass a b = fp32Inf (sa != sb) := by
  simp [fp32MulClass, ha, hb]

theorem fp32MulClass_zero_zero (a b : Word) (sa sb : Bool)
    (ha : decodeF32 a = .zero sa) (hb : decodeF32 b = .zero sb) :
    fp32MulClass a b = fp32Zero (sa != sb) := by
  simp [fp32MulClass, ha, hb]

theorem fp32MulClass_zero_normal (a b : Word) (sa sb : Bool) (e f : Nat)
    (ha : decodeF32 a = .zero sa) (hb : decodeF32 b = .normal sb e f) :
    fp32MulClass a b = fp32Zero (sa != sb) := by
  simp [fp32MulClass, ha, hb]

theorem fp32MulClass_normal_zero (a b : Word) (sa sb : Bool) (e f : Nat)
    (ha : decodeF32 a = .normal sa e f) (hb : decodeF32 b = .zero sb) :
    fp32MulClass a b = fp32Zero (sa != sb) := by
  simp [fp32MulClass, ha, hb]

theorem fp32MulClass_normal_normal (a b : Word) (sa sb : Bool) (ea eb fa fb : Nat)
    (ha : decodeF32 a = .normal sa ea fa) (hb : decodeF32 b = .normal sb eb fb) :
    fp32MulClass a b = fp32Mul a b := by
  simp [fp32MulClass, ha, hb]

end IntelGpu
