-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalMul

@[expose] public section

/-!
# The mixed subnormal-times-normal product

A subnormal operand times a normal operand: the significand product is
`f32Frac a * f32Sig b` (no implicit bit on the subnormal side), placed on
the `2^-149` grid with shift `150 - exp b`. After scaling by `2^150`, the
rounded fraction stays within `2^149` of the exact product.
-/

namespace IntelGpu

/-- The grid shift of a subnormal-times-normal product. -/
def f32SubMulMixedShift (a b : Word) : Nat := 150 - f32Exp b

/-- The rounded mixed-product fraction. -/
def f32SubMulMixedFrac (a b : Word) : Nat :=
  roundShiftEven (f32Frac a * f32Sig b) (f32SubMulMixedShift a b)

/-- The encoded mixed-product word. -/
def f32SubMulMixedWord (s : Bool) (a b : Word) : Word :=
  encodeF32Normal s 0 (f32SubMulMixedFrac a b)

/-- The mixed shift stays positive when the normal exponent is at most
149. -/
theorem f32SubMulMixedShift_pos (a b : Word) (hb : f32Exp b ≤ 149) :
    0 < f32SubMulMixedShift a b := by
  unfold f32SubMulMixedShift
  omega

/-- The mixed shift splits `2^150` into the grid shift and the normal
exponent power. -/
theorem f32SubMulMixedShift_add (a b : Word) (hb : f32Exp b ≤ 149) :
    f32SubMulMixedShift a b + f32Exp b = 150 := by
  unfold f32SubMulMixedShift
  omega

/-- The encoded mixed word carries the fraction over `2^149`. -/
theorem f32SubValue_f32SubMulMixedWord (a b : Word) (s : Bool)
    (hf : f32SubMulMixedFrac a b < 2 ^ 23) :
    f32SubValue (f32SubMulMixedWord s a b) =
      (f32SubMulMixedFrac a b : Rat) / (2 : Rat) ^ 149 :=
  f32SubValue_encode s (f32SubMulMixedFrac a b) hf

/-- The scaled fractional product: the subnormal fraction times the scaled
normal significand. -/
theorem f32Frac_mul_scaled (a b : Word) :
    f32Frac a * f32Scaled b = f32Frac a * f32Sig b * 2 ^ f32Exp b := by
  rw [f32Scaled, Nat.mul_assoc]

/-- The rounded mixed fraction is within half a grid unit of the exact
product on the scaled grid. -/
theorem f32SubMulMixedFrac_scaled_half (a b : Word)
    (hb : f32Exp b ≤ 149) :
    f32SubMulMixedFrac a b * 2 ^ 150 ≤
        f32Frac a * f32Sig b * 2 ^ f32Exp b + 2 ^ 149 ∧
      f32Frac a * f32Sig b * 2 ^ f32Exp b ≤
        f32SubMulMixedFrac a b * 2 ^ 150 + 2 ^ 149 := by
  let e := f32Exp b
  let s := f32SubMulMixedShift a b
  have hs0 : 0 < s := by
    dsimp only [s, f32SubMulMixedShift]
    omega
  have hse : s + e = 150 := by
    dsimp only [s, e, f32SubMulMixedShift]
    omega
  have hhalf := roundShiftEven_half (f32Frac a * f32Sig b) s hs0
  have hrd : f32SubMulMixedFrac a b * 2 ^ 150 =
      f32SubMulMixedFrac a b * 2 ^ s * 2 ^ e := by
    rw [Nat.mul_assoc, ← Nat.pow_add, hse]
  have hhd : 2 ^ (s - 1) * 2 ^ e = 2 ^ 149 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  constructor
  · have hmul := Nat.mul_le_mul_right (2 ^ e) hhalf.1
    rw [Nat.add_mul, hhd] at hmul
    rw [hrd]
    exact hmul
  · have hmul := Nat.mul_le_mul_right (2 ^ e) hhalf.2
    rw [Nat.add_mul, hhd] at hmul
    rw [hrd]
    exact hmul


end IntelGpu
