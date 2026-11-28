-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaHalfUlp

@[expose] public section

/-!
# The exponent-scaled half-ulp bound

A normalized positive FP32 value is `m * 2^(E - 150)` with a 24-bit
significand `m` and biased exponent `E` (1..254). `fp32Scaled` is the exact
value scaled by `2^150`, so it is an integer and no information is lost.

The half-up conversion rounds the significand on a `2^16` grid. The two-sided
bound `fp32Scaled_halfUlp` says the scaled error is at most `2^(E+15)`, i.e.
half a BF16 ulp at that exponent. When the rounding carries to `2^24`, the
result moves to the next binade; `fp32Scaled_carry` shows the same error is
within the (larger) half ulp `2^(E+16)` of that binade.

The sign is a separate multiplier; `fp32Scaled` takes it as a `Bool`, and the
bound holds for both signs. Extracting `(m, E)` from the FP32 bit pattern is
the remaining bit-level bridge.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
/-- The rounded significand as a `Nat` is at most `m + 2^15`. -/
theorem halfUpRoundBits_toNat_upper (m : BitVec 24) :
    (halfUpRoundBits m).toNat ≤ m.toNat + 32768 := by
  have h := (BitVec.le_def.mp (halfUpRoundBits_upper m))
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at h
  have hm : m.toNat < 2 ^ 24 := m.isLt
  omega

set_option maxRecDepth 1000000 in
/-- The rounded significand as a `Nat` is at least `m - 2^15`. -/
theorem halfUpRoundBits_toNat_lower (m : BitVec 24) :
    m.toNat ≤ (halfUpRoundBits m).toNat + 32768 := by
  have h := (BitVec.le_def.mp (halfUpRoundBits_lower m))
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at h
  have hm : m.toNat < 2 ^ 24 := m.isLt
  omega

/-- `2^15 * 2^E = 2^(E+15)`. -/
theorem halfUpRoundBits_pow_split (E : Nat) : (32768 : Nat) * 2 ^ E = 2 ^ (E + 15) := by
  rw [show (32768 : Nat) = 2 ^ 15 by decide, Nat.mul_comm, ← Nat.pow_add]

theorem halfUpRoundBits_scaled_upper_nat (m : BitVec 24) (E : Nat) :
    (halfUpRoundBits m).toNat * 2 ^ E ≤ m.toNat * 2 ^ E + 2 ^ (E + 15) := by
  have h := halfUpRoundBits_toNat_upper m
  calc
    (halfUpRoundBits m).toNat * 2 ^ E ≤ (m.toNat + 32768) * 2 ^ E :=
      Nat.mul_le_mul_right _ h
    _ = m.toNat * 2 ^ E + 32768 * 2 ^ E := Nat.add_mul _ _ _
    _ = m.toNat * 2 ^ E + 2 ^ (E + 15) := by rw [halfUpRoundBits_pow_split]

theorem halfUpRoundBits_scaled_lower_nat (m : BitVec 24) (E : Nat) :
    m.toNat * 2 ^ E ≤ (halfUpRoundBits m).toNat * 2 ^ E + 2 ^ (E + 15) := by
  have h := halfUpRoundBits_toNat_lower m
  calc
    m.toNat * 2 ^ E ≤ ((halfUpRoundBits m).toNat + 32768) * 2 ^ E :=
      Nat.mul_le_mul_right _ h
    _ = (halfUpRoundBits m).toNat * 2 ^ E + 32768 * 2 ^ E := Nat.add_mul _ _ _
    _ = (halfUpRoundBits m).toNat * 2 ^ E + 2 ^ (E + 15) := by rw [halfUpRoundBits_pow_split]

set_option maxRecDepth 1000000 in
theorem halfUpRoundBits_scaled_upper (m : BitVec 24) (E : Nat) :
    ((halfUpRoundBits m).toNat : Int) * (2 : Int) ^ E - (m.toNat : Int) * (2 : Int) ^ E ≤
      (2 : Int) ^ (E + 15) := by
  have h := halfUpRoundBits_scaled_upper_nat m E
  have h' : (((halfUpRoundBits m).toNat * 2 ^ E : Nat) : Int) ≤
      ((m.toNat * 2 ^ E + 2 ^ (E + 15) : Nat) : Int) := Int.ofNat_le.mpr h
  push_cast at h'
  omega

set_option maxRecDepth 1000000 in
theorem halfUpRoundBits_scaled_lower (m : BitVec 24) (E : Nat) :
    (m.toNat : Int) * (2 : Int) ^ E - ((halfUpRoundBits m).toNat : Int) * (2 : Int) ^ E ≤
      (2 : Int) ^ (E + 15) := by
  have h := halfUpRoundBits_scaled_lower_nat m E
  have h' : ((m.toNat * 2 ^ E : Nat) : Int) ≤
      (((halfUpRoundBits m).toNat * 2 ^ E + 2 ^ (E + 15) : Nat) : Int) := Int.ofNat_le.mpr h
  push_cast at h'
  omega

/-- The exact FP32 value scaled by `2^150`: `m * 2^E` with the sign applied. -/
def fp32Scaled (neg : Bool) (m E : Nat) : Int :=
  if neg then -((m : Int) * (2 : Int) ^ E) else (m : Int) * (2 : Int) ^ E

/-- The exponent-scaled half-ulp bound, for both signs. -/
theorem fp32Scaled_halfUlp (neg : Bool) (m : BitVec 24) (E : Nat) :
    fp32Scaled neg (halfUpRoundBits m).toNat E - fp32Scaled neg m.toNat E ≤
      (2 : Int) ^ (E + 15) ∧
    fp32Scaled neg m.toNat E - fp32Scaled neg (halfUpRoundBits m).toNat E ≤
      (2 : Int) ^ (E + 15) := by
  cases neg
  · exact ⟨halfUpRoundBits_scaled_upper m E, halfUpRoundBits_scaled_lower m E⟩
  · simp [fp32Scaled]
    constructor
    · have e : -(↑(halfUpRoundBits m).toNat * (2 : Int) ^ E) + (↑m.toNat * (2 : Int) ^ E) =
          (↑m.toNat * (2 : Int) ^ E) - (↑(halfUpRoundBits m).toNat * (2 : Int) ^ E) := by
        omega
      rw [e]; exact halfUpRoundBits_scaled_lower m E
    · have e : -(↑m.toNat * (2 : Int) ^ E) + (↑(halfUpRoundBits m).toNat * (2 : Int) ^ E) =
          (↑(halfUpRoundBits m).toNat * (2 : Int) ^ E) - (↑m.toNat * (2 : Int) ^ E) := by
        omega
      rw [e]; exact halfUpRoundBits_scaled_upper m E

theorem halfUpRoundBits_pow_mono (E : Nat) :
    (2 : Int) ^ (E + 15) ≤ (2 : Int) ^ (E + 16) := by
  have h : 2 ^ (E + 15) ≤ 2 ^ (E + 16) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

/-- Carry to the next binade: a rounded `2^24` is within half an ulp of the
new exponent (`2^(E+16)` in scaled units). -/
theorem fp32Scaled_carry (neg : Bool) (m : BitVec 24) (E : Nat)
    (h : (halfUpRoundBits m).toNat = 2 ^ 24) :
    fp32Scaled neg (2 ^ 24) E - fp32Scaled neg m.toNat E ≤ (2 : Int) ^ (E + 16) ∧
    fp32Scaled neg m.toNat E - fp32Scaled neg (2 ^ 24) E ≤ (2 : Int) ^ (E + 16) := by
  have hb := fp32Scaled_halfUlp neg m E
  rw [h] at hb
  exact ⟨Int.le_trans hb.1 (halfUpRoundBits_pow_mono E),
    Int.le_trans hb.2 (halfUpRoundBits_pow_mono E)⟩

end IntelGpu
