-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32Value
public import Intel.Fp32ValueError

@[expose] public section

/-!
# Subnormal-value arithmetic

`f32SubValue` is the value of a subnormal word (`frac * 2^-149`). The
encoded subnormal value and the power-of-two operand values are proved, and
the exact subnormal product `2^-64 * 2^-64 = 2^-128` is shown to match the
subnormal encoding.
-/

namespace IntelGpu

def f32SubValue (x : Word) : Rat := (f32Frac x : Rat) / (2 : Rat) ^ 149

theorem f32SubValue_encode (sign : Bool) (f : Nat) (hf : f < 2 ^ 23) :
    f32SubValue (encodeF32Normal sign 0 f) = (f : Rat) / (2 : Rat) ^ 149 := by
  unfold f32SubValue
  rw [f32Frac_encodeF32Normal sign 0 f (by decide) hf]

theorem rat_two_eq_natCast' : ((2 : Nat) : Rat) = (2 : Rat) := by decide

theorem rat_sub_div (k : Nat) (hk : k ≤ 149) :
    ((2 ^ k : Nat) : Rat) / (2 : Rat) ^ 149 = (2 : Rat) ^ ((k : Int) - 149) := by
  rw [Rat.natCast_pow]
  rw [rat_two_eq_natCast]
  rw [← Rat.zpow_natCast, ← Rat.zpow_natCast]
  rw [Rat.div_def, ← Rat.zpow_neg]
  rw [← Rat.zpow_add (by decide : ((2 : Nat) : Rat) ≠ 0)]
  have hk' : ((k : Nat) : Int) = (k : Int) := rfl
  rw [hk']
  have h149 : ((149 : Nat) : Int) = 149 := rfl
  rw [h149]
  have h : (k : Int) + -149 = (k : Int) - 149 := by omega
  rw [h]

theorem subnormalValue_two_pow_neg_128 :
    f32SubValue (encodeF32Normal false 0 (2 ^ 21)) = (2 : Rat) ^ (-128) := by
  rw [f32SubValue_encode false (2 ^ 21) (by decide)]
  rw [rat_sub_div 21 (by decide)]
  have h : (((21 : Nat) : Int) - 149) = -128 := by decide
  rw [h]



theorem f32Value_two_pow (k : Nat) (hk : k ≤ 127) :
    f32Value (encodeF32Normal false k 0) = (2 : Rat) ^ ((k : Int) - 127) := by
  rw [f32Value_encodeF32Normal false k 0 (by omega) (by decide)]
  simp only [Nat.add_zero]
  rw [Rat.natCast_pow, rat_two_eq_natCast]
  rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_natCast]
  rw [← Rat.zpow_add (by decide : ((2 : Nat) : Rat) ≠ 0)]
  rw [Rat.div_def, ← Rat.zpow_neg, ← Rat.zpow_add (by decide : ((2 : Nat) : Rat) ≠ 0)]
  have h23 : ((23 : Nat) : Int) = 23 := rfl
  have h150 : ((150 : Nat) : Int) = 150 := rfl
  rw [h23, h150]
  have h : (23 + (k : Int)) + -150 = (k : Int) - 127 := by omega
  rw [h]

theorem decodeF32_operand_two_pow_neg_64 :
    decodeF32 (encodeF32Normal false 63 0) = .normal false 63 0 := by
  have he : f32Exp (encodeF32Normal false 63 0) = 63 :=
    f32Exp_encodeF32Normal false 63 0 (by decide) (by decide)
  rw [decodeF32_normal (encodeF32Normal false 63 0)
    (by rw [he]; decide) (by rw [he]; decide)]
  rw [he, f32Frac_encodeF32Normal false 63 0 (by decide) (by decide),
    f32Sign_encodeF32Normal false 63 0 (by decide) (by decide)]

theorem subnormalProductExample :
    f32Value (encodeF32Normal false 63 0) * f32Value (encodeF32Normal false 63 0) =
      f32SubValue (encodeF32Normal false 0 (2 ^ 21)) := by
  rw [f32Value_two_pow 63 (by decide), subnormalValue_two_pow_neg_128]
  have h : (((63 : Nat) : Int) - 127) = -64 := by decide
  rw [h]
  have h2 : (-64 : Int) + -64 = -128 := by decide
  rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  rw [h2]


end IntelGpu
