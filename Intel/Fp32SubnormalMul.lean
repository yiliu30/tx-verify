-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalHalf
public import Intel.Fp32ValueAlg

@[expose] public section

/-!
# The subnormal multiply result

Two normal operands whose biased exponents sum to at most 151 place their
exact 46-48-bit significand product on the `2^-149` subnormal grid:
`f32SubMulFrac` rounds `fpMulSig a b / 2^(151 - (ea + eb))` with
`roundShiftEven`. After scaling by `2^151`, the rounded result stays within
half a grid unit (`2^150`) of the exact product.
-/

namespace IntelGpu

/-- The subnormal grid shift of the significand product. -/
def f32SubMulShift (a b : Word) : Nat := 151 - (f32Exp a + f32Exp b)

/-- The rounded subnormal result fraction. -/
def f32SubMulFrac (a b : Word) : Nat :=
  roundShiftEven (fpMulSig a b) (f32SubMulShift a b)

/-- The encoded subnormal product word. -/
def f32SubMulWord (s : Bool) (a b : Word) : Word :=
  encodeF32Normal s 0 (f32SubMulFrac a b)

/-- The encoded subnormal word carries the fraction over `2^149`. -/
theorem f32SubValue_f32SubMulWord (a b : Word) (s : Bool)
    (hf : f32SubMulFrac a b < 2 ^ 23) :
    f32SubValue (f32SubMulWord s a b) =
      (f32SubMulFrac a b : Rat) / (2 : Rat) ^ 149 :=
  f32SubValue_encode s (f32SubMulFrac a b) hf

/-- The scaled product of the operands is the significand product times the
exponent power. -/
theorem f32Scaled_mul (a b : Word) :
    f32Scaled a * f32Scaled b =
      fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) := by
  unfold f32Scaled fpMulSig f32Sig
  rw [Nat.pow_add]
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The subnormal shift stays positive when the exponents sum to at most
150. -/
theorem f32SubMulShift_pos (a b : Word) (hab : f32Exp a + f32Exp b ≤ 150) :
    0 < f32SubMulShift a b := by
  unfold f32SubMulShift
  omega

/-- The subnormal shift splits `2^151` into the grid shift and the operand
exponent power. -/
theorem f32SubMulShift_add (a b : Word) (hab : f32Exp a + f32Exp b ≤ 150) :
    f32SubMulShift a b + (f32Exp a + f32Exp b) = 151 := by
  unfold f32SubMulShift
  omega

/-- The rounded fraction is within half a grid unit of the exact product on
the scaled grid. -/
theorem f32SubMulFrac_scaled_half (a b : Word)
    (hab : f32Exp a + f32Exp b ≤ 150) :
    f32SubMulFrac a b * 2 ^ 151 ≤
        fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) + 2 ^ 150 ∧
      fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) ≤
        f32SubMulFrac a b * 2 ^ 151 + 2 ^ 150 := by
  let S := f32Exp a + f32Exp b
  let s := f32SubMulShift a b
  have hsS : s + S = 151 := by
    dsimp only [s, S, f32SubMulShift]
    omega
  have hspos : 0 < s := by
    dsimp only [s, f32SubMulShift]
    omega
  have hhalf := roundShiftEven_half (fpMulSig a b) s hspos
  have hrd : f32SubMulFrac a b * 2 ^ 151 =
      f32SubMulFrac a b * 2 ^ s * 2 ^ S := by
    rw [Nat.mul_assoc, ← Nat.pow_add, hsS]
  have hhd : 2 ^ (s - 1) * 2 ^ S = 2 ^ 150 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  constructor
  · have hmul := Nat.mul_le_mul_right (2 ^ S) hhalf.1
    rw [Nat.add_mul, hhd] at hmul
    rw [hrd]
    exact hmul
  · have hmul := Nat.mul_le_mul_right (2 ^ S) hhalf.2
    rw [Nat.add_mul, hhd] at hmul
    rw [hrd]
    exact hmul


end IntelGpu
