-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32Subnormal

@[expose] public section

/-!
# Variable-shift round-to-nearest-even

`roundShiftEven` rounds `p / 2^s` to nearest-even, the core of subnormal
result rounding. Exact multiples, zero and both tie directions are proved.
-/

namespace IntelGpu

def roundShiftEven (p s : Nat) : Nat :=
  let q := p / 2 ^ s
  let r := p % 2 ^ s
  let h := 2 ^ (s - 1)
  if r < h then q
  else if r = h then (if q % 2 = 0 then q else q + 1)
  else q + 1

theorem roundShiftEven_zero (s : Nat) : roundShiftEven 0 s = 0 := by
  unfold roundShiftEven
  simp

theorem roundShiftEven_zero_shift (p : Nat) : roundShiftEven p 0 = p := by
  unfold roundShiftEven
  simp [Nat.mod_one]

theorem roundShiftEven_shift (q s : Nat) (hs : 0 < s) :
    roundShiftEven (q * 2 ^ s) s = q := by
  unfold roundShiftEven
  have hdiv : q * 2 ^ s / 2 ^ s = q := Nat.mul_div_cancel _ (Nat.two_pow_pos s)
  have hmod : q * 2 ^ s % 2 ^ s = 0 := by
    rw [Nat.mul_comm]
    exact Nat.mul_mod_right _ _
  have hpos : 0 < 2 ^ (s - 1) := Nat.two_pow_pos _
  simp [hdiv, hmod, hpos]

theorem roundShiftEven_tie_even (q s : Nat) (hs : 0 < s) (hq : q % 2 = 0) :
    roundShiftEven (q * 2 ^ s + 2 ^ (s - 1)) s = q := by
  unfold roundShiftEven
  have hlt : 2 ^ (s - 1) < 2 ^ s := by
    have hs1 : s - 1 + 1 = s := by omega
    rw [← hs1, Nat.pow_succ]
    simpa using Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2) (Nat.two_pow_pos (s - 1))
  have hdiv : (q * 2 ^ s + 2 ^ (s - 1)) / 2 ^ s = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hlt]
    simp
  have hmod : (q * 2 ^ s + 2 ^ (s - 1)) % 2 ^ s = 2 ^ (s - 1) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  simp [hdiv, hmod, hq]

theorem roundShiftEven_tie_odd (q s : Nat) (hs : 0 < s) (hq : q % 2 = 1) :
    roundShiftEven (q * 2 ^ s + 2 ^ (s - 1)) s = q + 1 := by
  unfold roundShiftEven
  have hlt : 2 ^ (s - 1) < 2 ^ s := by
    have hs1 : s - 1 + 1 = s := by omega
    rw [← hs1, Nat.pow_succ]
    simpa using Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2) (Nat.two_pow_pos (s - 1))
  have hdiv : (q * 2 ^ s + 2 ^ (s - 1)) / 2 ^ s = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hlt]
    simp
  have hmod : (q * 2 ^ s + 2 ^ (s - 1)) % 2 ^ s = 2 ^ (s - 1) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  simp [hdiv, hmod, hq]


end IntelGpu
