-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SubnormalRound

@[expose] public section

/-!
# Exactness and bracketing for the subnormal rounding

`roundShiftEven` is exact on multiples of the shift quantum and always lies
in `[p / 2^s, p / 2^s + 1]`, the bracketing needed for the subnormal
result-value bounds.
-/

namespace IntelGpu

theorem roundShiftEven_exact (p s : Nat) (hs : 0 < s) (h : p % 2 ^ s = 0) :
    roundShiftEven p s = p / 2 ^ s := by
  unfold roundShiftEven
  have hpos : 0 < 2 ^ (s - 1) := Nat.two_pow_pos _
  simp [h, hpos]

theorem roundShiftEven_ge (p s : Nat) : p / 2 ^ s ≤ roundShiftEven p s := by
  dsimp only [roundShiftEven]
  split
  · omega
  · split
    · split <;> omega
    · omega

theorem roundShiftEven_le (p s : Nat) : roundShiftEven p s ≤ p / 2 ^ s + 1 := by
  dsimp only [roundShiftEven]
  split
  · omega
  · split
    · split <;> omega
    · omega

theorem roundShiftEven_bounds (p s : Nat) :
    p / 2 ^ s ≤ roundShiftEven p s ∧ roundShiftEven p s ≤ p / 2 ^ s + 1 :=
  ⟨roundShiftEven_ge p s, roundShiftEven_le p s⟩


end IntelGpu
