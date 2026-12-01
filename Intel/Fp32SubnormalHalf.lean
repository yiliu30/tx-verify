-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalRound

@[expose] public section

/-!
# Half-quantum error of the subnormal rounding

`roundShiftEven p s` stays within half a shift quantum of `p / 2^s`: the
nearest-even property needed for the subnormal result-value bound.
-/

namespace IntelGpu

theorem roundShiftEven_half_le (p s : Nat) (hs : 0 < s) :
    roundShiftEven p s * 2 ^ s ≤ p + 2 ^ (s - 1) := by
  have hmod : (p / 2 ^ s) * 2 ^ s + p % 2 ^ s = p := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod p (2 ^ s)
  have hlt : p % 2 ^ s < 2 ^ s := Nat.mod_lt p (Nat.two_pow_pos s)
  have he : 0 < 2 ^ (s - 1) := Nat.two_pow_pos _
  have hexp : (p / 2 ^ s + 1) * 2 ^ s = (p / 2 ^ s) * 2 ^ s + 2 ^ s :=
    Nat.succ_mul _ _
  have hdbl : 2 ^ s = 2 ^ (s - 1) + 2 ^ (s - 1) := by
    have hs1 : s - 1 + 1 = s := by omega
    calc 2 ^ s = 2 ^ (s - 1 + 1) := by rw [hs1]
      _ = 2 ^ (s - 1) * 2 := Nat.pow_succ 2 (s - 1)
      _ = 2 ^ (s - 1) + 2 ^ (s - 1) := by omega
  dsimp only [roundShiftEven]
  split
  · omega
  · split
    · split <;> omega
    · omega

theorem roundShiftEven_half_ge (p s : Nat) (hs : 0 < s) :
    p ≤ roundShiftEven p s * 2 ^ s + 2 ^ (s - 1) := by
  have hmod : (p / 2 ^ s) * 2 ^ s + p % 2 ^ s = p := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod p (2 ^ s)
  have hlt : p % 2 ^ s < 2 ^ s := Nat.mod_lt p (Nat.two_pow_pos s)
  have he : 0 < 2 ^ (s - 1) := Nat.two_pow_pos _
  have hexp : (p / 2 ^ s + 1) * 2 ^ s = (p / 2 ^ s) * 2 ^ s + 2 ^ s :=
    Nat.succ_mul _ _
  dsimp only [roundShiftEven]
  split
  · omega
  · split
    · split <;> omega
    · omega

theorem roundShiftEven_half (p s : Nat) (hs : 0 < s) :
    roundShiftEven p s * 2 ^ s ≤ p + 2 ^ (s - 1) ∧
      p ≤ roundShiftEven p s * 2 ^ s + 2 ^ (s - 1) :=
  ⟨roundShiftEven_half_le p s hs, roundShiftEven_half_ge p s hs⟩


end IntelGpu
