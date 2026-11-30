-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32MulClass

@[expose] public section

/-!
# The invalid flag of the class multiply

`fp32MulClassInvalid` is the IEEE invalid-operation predicate for the class
multiply: NaN operands, and the invalid `inf * 0` forms.
`fp32MulClassInvalid_sound` proves any flagged multiply returns the
canonical quiet NaN.
-/

namespace IntelGpu

def fp32MulClassInvalid (a b : Word) : Bool :=
  match decodeF32 a, decodeF32 b with
  | .nan _ _, _ => true
  | _, .nan _ _ => true
  | .inf _, .zero _ => true
  | .zero _, .inf _ => true
  | _, _ => false

theorem fp32MulClassInvalid_sound (a b : Word) (h : fp32MulClassInvalid a b = true) :
    fp32MulClass a b = fp32QNaN := by
  unfold fp32MulClassInvalid at h
  cases ha : decodeF32 a <;> cases hb : decodeF32 b
  all_goals first
    | (exfalso; simpa [ha, hb] using h)
    | simp [fp32MulClass, ha, hb]

theorem fp32MulClassInvalid_nan_left (a b : Word) (s : Bool) (p : Nat)
    (h : decodeF32 a = .nan s p) : fp32MulClassInvalid a b = true := by
  simp [fp32MulClassInvalid, h]

theorem fp32MulClassInvalid_nan_right (a b : Word) (s : Bool) (p : Nat)
    (h : decodeF32 b = .nan s p) : fp32MulClassInvalid a b = true := by
  cases ha : decodeF32 a <;> simp [fp32MulClassInvalid, ha, h]

theorem fp32MulClassInvalid_inf_zero (a b : Word) (sa sb : Bool)
    (ha : decodeF32 a = .inf sa) (hb : decodeF32 b = .zero sb) :
    fp32MulClassInvalid a b = true := by
  simp [fp32MulClassInvalid, ha, hb]

theorem fp32MulClassInvalid_zero_inf (a b : Word) (sa sb : Bool)
    (ha : decodeF32 a = .zero sa) (hb : decodeF32 b = .inf sb) :
    fp32MulClassInvalid a b = true := by
  simp [fp32MulClassInvalid, ha, hb]


end IntelGpu
