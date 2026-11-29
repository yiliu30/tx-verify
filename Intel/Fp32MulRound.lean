-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32MulBase
public import Intel.IeeeFp16Special
public import Intel.IeeeFp16GeneralRne

@[expose] public section

/-!
# FP32 rounded multiply

The exact 46-48 bit product is rounded to the 24-bit significand grid with
ties-to-even: `fpMulRoundNat p = roundEvenNat (2^shift) p`. The result is a
grid multiple within half a quantum, and exact on grid multiples.
-/

namespace IntelGpu

/-- Round the exact product to the significand grid. -/
def fpMulRoundNat (p : Nat) : Nat :=
  roundEvenNat (2 ^ fpMulShift p) p

/-- The rounded significand (quotient by the grid quantum). -/
def fpMulRoundSig (p : Nat) : Nat :=
  fpMulRoundNat p / 2 ^ fpMulShift p

theorem fpMulShift_pos (p : Nat) : 0 < fpMulShift p := by
  unfold fpMulShift
  split <;> decide

theorem fpMulRoundNat_dvd (p : Nat) :
    2 ^ fpMulShift p ∣ fpMulRoundNat p :=
  roundEvenNat_dvd _ _

theorem fpMulRoundNat_half (p : Nat) :
    fpMulRoundNat p ≤ p + 2 ^ (fpMulShift p - 1) ∧
      p ≤ fpMulRoundNat p + 2 ^ (fpMulShift p - 1) := by
  have hq : 0 < 2 ^ fpMulShift p := Nat.pow_pos (by decide : 0 < 2)
  have hs : fpMulShift p = (fpMulShift p - 1) + 1 := by
    have hp := fpMulShift_pos p
    omega
  have hhalf : 2 ^ fpMulShift p / 2 = 2 ^ (fpMulShift p - 1) := by
    rw [hs, Nat.pow_succ, Nat.mul_div_left _ (by decide : 0 < 2), Nat.add_sub_cancel]
  constructor
  · have h := roundEvenNat_le_add_half (2 ^ fpMulShift p) p hq
    rwa [hhalf] at h
  · have h := le_roundEvenNat_add_half (2 ^ fpMulShift p) p hq
    rwa [hhalf] at h

/-- A grid multiple is unchanged by the rounding. -/
theorem fpMulRoundNat_exact (p : Nat) (h : 2 ^ fpMulShift p ∣ p) :
    fpMulRoundNat p = p := by
  let q0 := 2 ^ fpMulShift p
  have hq0 : 0 < q0 := Nat.pow_pos (by decide : 0 < 2)
  obtain ⟨k, hk⟩ := h
  unfold fpMulRoundNat
  change roundEvenNat q0 p = p
  rw [hk]
  have hm := roundEvenNat_mul q0 k hq0
  simpa [Nat.mul_comm] using hm

/-- The significand of an exact grid multiple is the quotient. -/
theorem fpMulRoundSig_exact (p : Nat) (h : 2 ^ fpMulShift p ∣ p) :
    fpMulRoundSig p = p / 2 ^ fpMulShift p := by
  unfold fpMulRoundSig
  rw [fpMulRoundNat_exact p h]

/-- The significand quotient lies in the 24-bit range for every product in
`[2^46, 2^48)`. -/
theorem fpMulRoundSig_range (p : Nat) (h1 : 2 ^ 46 ≤ p) (h2 : p < 2 ^ 48) :
    2 ^ 23 ≤ fpMulRoundSig p ∧ fpMulRoundSig p ≤ 2 ^ 24 := by
  obtain ⟨k, hk⟩ := fpMulRoundNat_dvd p
  have hqpos : 0 < 2 ^ fpMulShift p := Nat.pow_pos (by decide : 0 < 2)
  have hdiv : fpMulRoundSig p = k := by
    unfold fpMulRoundSig
    rw [hk, Nat.mul_div_right _ hqpos]
  rw [hdiv]
  obtain ⟨hlo, hhi⟩ := fpMulRoundNat_half p
  rw [hk] at hlo hhi
  by_cases hlt : p < 2 ^ 47
  · have hs : fpMulShift p = 23 := by
      unfold fpMulShift
      simp [hlt]
    rw [hs] at hlo hhi
    constructor <;> omega
  · have hs : fpMulShift p = 24 := by
      unfold fpMulShift
      simp [hlt]
    rw [hs] at hlo hhi
    have hp : 2 ^ 47 ≤ p := Nat.le_of_not_lt hlt
    constructor <;> omega

end IntelGpu
