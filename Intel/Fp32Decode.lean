-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Bf16Fields

@[expose] public section

/-!
# FP32 decode classes

First step of the FP32 ALU plan: partition a 32-bit word into the IEEE
classes (NaN, infinity, zero, subnormal, normal) and expose the sign,
biased exponent and 23-bit fraction. The classification laws below are
the base for the multiply/mad rounds.
-/

namespace IntelGpu

/-- The IEEE FP32 classes. -/
inductive F32Class where
  | nan (sign : Bool) (payload : Nat)
  | inf (sign : Bool)
  | zero (sign : Bool)
  | subnormal (sign : Bool) (frac : Nat)
  | normal (sign : Bool) (exp : Nat) (frac : Nat)
  deriving Repr, DecidableEq

/-- The sign bit. -/
def f32Sign (x : Word) : Bool := ((x >>> 31) &&& 1) == 1

/-- The biased exponent. -/
def f32Exp (x : Word) : Nat := ((x >>> 23) &&& 0xFF).toNat

/-- The 23-bit fraction. -/
def f32Frac (x : Word) : Nat := (x &&& 0x7FFFFF).toNat

/-- Decode a word into its IEEE class. -/
def decodeF32 (x : Word) : F32Class :=
  if f32Exp x = 255 then
    if f32Frac x = 0 then .inf (f32Sign x)
    else .nan (f32Sign x) (f32Frac x)
  else if f32Exp x = 0 then
    if f32Frac x = 0 then .zero (f32Sign x)
    else .subnormal (f32Sign x) (f32Frac x)
  else .normal (f32Sign x) (f32Exp x) (f32Frac x)

theorem f32Exp_le (x : Word) : f32Exp x ≤ 255 := by
  unfold f32Exp
  rw [word_exp_toNat]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 256))

theorem f32Frac_lt (x : Word) : f32Frac x < 2 ^ 23 := by
  unfold f32Frac
  rw [word_mant_toNat]
  exact Nat.mod_lt _ (by decide)

/-- A word with exponent 1..254 is a normal finite value. -/
theorem decodeF32_normal (x : Word) (h1 : 1 ≤ f32Exp x) (h2 : f32Exp x ≤ 254) :
    decodeF32 x = .normal (f32Sign x) (f32Exp x) (f32Frac x) := by
  unfold decodeF32
  have h255 : f32Exp x ≠ 255 := by omega
  have h0 : f32Exp x ≠ 0 := by omega
  simp [h255, h0]

/-- Exponent 255 with zero fraction is infinity. -/
theorem decodeF32_inf (x : Word) (he : f32Exp x = 255) (hf : f32Frac x = 0) :
    decodeF32 x = .inf (f32Sign x) := by
  simp [decodeF32, he, hf]

/-- Exponent 255 with nonzero fraction is NaN. -/
theorem decodeF32_nan (x : Word) (he : f32Exp x = 255) (hf : f32Frac x ≠ 0) :
    decodeF32 x = .nan (f32Sign x) (f32Frac x) := by
  simp [decodeF32, he, hf]

/-- Exponent zero with zero fraction is zero. -/
theorem decodeF32_zero (x : Word) (he : f32Exp x = 0) (hf : f32Frac x = 0) :
    decodeF32 x = .zero (f32Sign x) := by
  simp [decodeF32, he, hf]

/-- Exponent zero with nonzero fraction is subnormal. -/
theorem decodeF32_subnormal (x : Word) (he : f32Exp x = 0) (hf : f32Frac x ≠ 0) :
    decodeF32 x = .subnormal (f32Sign x) (f32Frac x) := by
  simp [decodeF32, he, hf]

end IntelGpu
