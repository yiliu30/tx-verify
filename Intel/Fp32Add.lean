-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SignedValue

@[expose] public section

/-!
# Finite-normal FP32 addition

This module models a single-rounding FP32 addition for normal finite
operands. A normal word `x` reads as `f32Value x = f32Sig x * 2^exp /
2^150`, so at the common integer scale `2^-300` its exact signed numerator is
`f32SignedScaled300 x`.  Adding the two numerators is exact alignment.

- `f32AddExactScaled`: exact aligned sum of two normal words at scale `2^-300`.
- `f32AddDestExp` / `f32AddQuantum`: the destination binade and its quantum,
  selected from the exact magnitude.
- `f32AddRounded`: one `roundEvenNat` rounding of that exact numerator.
- `f32AddNormal`: the encoded normal FP32 word, including the renormalization
  carry when the rounded significand reaches `2^24`.
- `f32AddNormal_scaled300`: the encoded result's scaled numerator is exactly
  the single rounded numerator.
- `f32AddNormal_halfUlp`: the signed value error is at most half an ulp of the
  encoded result, under explicit normal-range hypotheses.

## Proved class

Both operands are normal (`f32Normal`, biased exponent in `[1,254]`).
The exact sum is required to be normal: its magnitude is at least `2^174`
and the selected result exponent is at most `254`.  This excludes zero/
cancellation, subnormal results and overflow.  Within that class the encoded
word is normal and the half-ulp bound is proved.

## Outside the model

Subnormal operands and results, signed zero, cancellation to zero, overflow,
NaN, infinity and exception flags are not modelled.  The proof is a value
level single-rounding model, not a bit-level hardware adder.
-/

namespace IntelGpu

/-! ## The common `2 ^ -300` scale -/

def f32SignedScaled300 (x : Word) : Int :=
  if f32Sign x then -(f32Scaled300 x : Int) else (f32Scaled300 x : Int)

theorem f32SignedValue_mul_two_pow_300 (x : Word) :
    f32SignedValue x * (2 : Rat) ^ 300 = ((f32SignedScaled300 x : Int) : Rat) := by
  unfold f32SignedScaled300
  by_cases h : f32Sign x
  · rw [ite_eq_left h, f32SignedValue_of_sign_true x h, Rat.neg_mul,
      f32Value_mul_two_pow_300]
    norm_cast
  · rw [ite_eq_right h, f32SignedValue_of_sign_false x (by simpa using h),
      f32Value_mul_two_pow_300]
    norm_cast

/-! ## Exact aligned sum -/

def f32AddExactScaled (a b : Word) : Int :=
  f32SignedScaled300 a + f32SignedScaled300 b

theorem f32AddExactScaled_value (a b : Word) :
    ((f32AddExactScaled a b : Int) : Rat) / (2 : Rat) ^ 300 =
      f32SignedValue a + f32SignedValue b := by
  have hD : ((2 : Rat) ^ 300) ≠ 0 :=
    Rat.ne_of_gt (Rat.pow_pos (by decide : (0 : Rat) < 2))
  have ha := f32SignedValue_mul_two_pow_300 a
  have hb := f32SignedValue_mul_two_pow_300 b
  unfold f32AddExactScaled
  rw [Rat.intCast_add, Rat.div_def, Rat.add_mul]
  rw [show ((f32SignedScaled300 a : Int) : Rat) =
      f32SignedValue a * (2 : Rat) ^ 300 from ha.symm]
  rw [show ((f32SignedScaled300 b : Int) : Rat) =
      f32SignedValue b * (2 : Rat) ^ 300 from hb.symm]
  rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hD]
  rw [Rat.mul_one, Rat.mul_one]

/-! ## Destination binade, quantum and single rounding -/

def f32AddMag (a b : Word) : Nat := (f32AddExactScaled a b).natAbs

def f32AddDestExp (M : Nat) : Nat := Nat.log2 M - 173

def f32AddQuantum (M : Nat) : Nat := 2 ^ (Nat.log2 M - 23)

def f32AddRounded (M : Nat) : Nat := roundEvenNat (f32AddQuantum M) M

def f32AddMant (M : Nat) : Nat := f32AddRounded M / f32AddQuantum M

theorem f32AddQuantum_pos (M : Nat) : 0 < f32AddQuantum M :=
  Nat.pow_pos (by decide : 0 < 2)

theorem f32AddQuantum_half (M : Nat) (hk : 174 ≤ Nat.log2 M) :
    f32AddQuantum M / 2 = 2 ^ (Nat.log2 M - 24) := by
  unfold f32AddQuantum
  have hs : Nat.log2 M - 23 = (Nat.log2 M - 24) + 1 := by omega
  rw [hs, Nat.pow_succ, Nat.mul_div_left _ (by decide : 0 < 2)]

theorem f32AddQuantum_mul_23 (M : Nat) (hk : 23 ≤ Nat.log2 M) :
    2 ^ 23 * f32AddQuantum M = 2 ^ Nat.log2 M := by
  unfold f32AddQuantum
  rw [← Nat.pow_add]
  congr 1
  omega

theorem f32AddQuantum_mul_24 (M : Nat) (hk : 24 ≤ Nat.log2 M) :
    2 ^ 24 * f32AddQuantum M = 2 ^ (Nat.log2 M + 1) := by
  unfold f32AddQuantum
  rw [← Nat.pow_add]
  congr 1
  omega

theorem f32AddMant_range (M : Nat) (hk : 174 ≤ Nat.log2 M) :
    2 ^ 23 ≤ f32AddMant M ∧ f32AddMant M ≤ 2 ^ 24 := by
  let k := Nat.log2 M
  let q := f32AddQuantum M
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0] at hk
    simp at hk
  have hb := (Nat.log2_eq_iff hM0).mp rfl
  have hqpos : 0 < q := f32AddQuantum_pos M
  have hqhalf : q / 2 = 2 ^ (k - 24) := by
    dsimp [q]
    exact f32AddQuantum_half M hk
  have hMge : 2 ^ 23 * q ≤ M := by
    dsimp [q, k]
    rw [f32AddQuantum_mul_23 M (by omega)]
    exact hb.1
  have hMlt : M < 2 ^ 24 * q := by
    dsimp [q, k]
    rw [f32AddQuantum_mul_24 M (by omega)]
    exact hb.2
  have hRlo := le_roundEvenNat_add_half q M hqpos
  have hRhi := roundEvenNat_le_add_half q M hqpos
  obtain ⟨d, hd⟩ := roundEvenNat_dvd q M
  have hd' : f32AddRounded M = q * d := by
    unfold f32AddRounded
    rw [hd, Nat.mul_comm]
  have hqhalf_lt : q / 2 < q := Nat.div_lt_self hqpos (by decide)
  have hdiv : f32AddMant M = d := by
    unfold f32AddMant
    rw [hd', Nat.mul_div_right _ hqpos]
  rw [hdiv]
  constructor
  · by_cases hdlt : d < 2 ^ 23
    · have hdle : d ≤ 2 ^ 23 - 1 := by omega
      have hRle : f32AddRounded M ≤ q * (2 ^ 23 - 1) := by
        rw [hd']
        exact Nat.mul_le_mul_left q hdle
      omega
    · omega
  · by_cases hdle : d ≤ 2 ^ 24
    · exact hdle
    · have hdge : 2 ^ 24 + 1 ≤ d := by omega
      have hRge : q * (2 ^ 24 + 1) ≤ f32AddRounded M := by
        rw [hd']
        exact Nat.mul_le_mul_left q hdge
      omega

/-! ## Renormalization and encoded fields -/

def f32AddCarry (M : Nat) : Nat := if f32AddMant M = 2 ^ 24 then 1 else 0

def f32AddExp (M : Nat) : Nat := f32AddDestExp M + f32AddCarry M

def f32AddSig (M : Nat) : Nat :=
  if f32AddMant M = 2 ^ 24 then 2 ^ 23 else f32AddMant M

def f32AddFrac (M : Nat) : Nat := f32AddSig M - 2 ^ 23

theorem f32AddCarry_le (M : Nat) : f32AddCarry M ≤ 1 := by
  unfold f32AddCarry
  split <;> decide

theorem f32AddExp_eq (M : Nat) :
    f32AddExp M = Nat.log2 M - 173 + f32AddCarry M := by
  unfold f32AddExp f32AddDestExp
  rfl

theorem f32AddSig_range (M : Nat) (hk : 174 ≤ Nat.log2 M) :
    2 ^ 23 ≤ f32AddSig M ∧ f32AddSig M < 2 ^ 24 := by
  have hm := f32AddMant_range M hk
  unfold f32AddSig
  by_cases hc : f32AddMant M = 2 ^ 24
  · rw [ite_eq_left hc]
    decide
  · rw [ite_eq_right hc]
    exact ⟨hm.1, by omega⟩

theorem f32AddFrac_lt (M : Nat) (hk : 174 ≤ Nat.log2 M) :
    f32AddFrac M < 2 ^ 23 := by
  have hr := f32AddSig_range M hk
  unfold f32AddFrac
  omega

theorem f32AddDestExp_pos (M : Nat) (hk : 174 ≤ Nat.log2 M) :
    1 ≤ f32AddDestExp M := by
  unfold f32AddDestExp
  omega

theorem f32AddExp_pos (M : Nat) (hk : 174 ≤ Nat.log2 M) :
    1 ≤ f32AddExp M :=
  Nat.le_trans (f32AddDestExp_pos M hk) (Nat.le_add_right _ _)

/-! ## The encoded normal result -/

def f32AddSign (a b : Word) : Bool := f32AddExactScaled a b < 0

def f32AddNormal (a b : Word) : Word :=
  encodeF32Normal (f32AddSign a b) (f32AddExp (f32AddMag a b))
    (f32AddFrac (f32AddMag a b))

theorem f32AddNormal_exp (a b : Word) (hk : 174 ≤ Nat.log2 (f32AddMag a b))
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    f32Exp (f32AddNormal a b) = f32AddExp (f32AddMag a b) := by
  unfold f32AddNormal
  apply f32Exp_encodeF32Normal
  · omega
  · exact f32AddFrac_lt _ hk

theorem f32AddNormal_frac (a b : Word) (hk : 174 ≤ Nat.log2 (f32AddMag a b))
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    f32Frac (f32AddNormal a b) = f32AddFrac (f32AddMag a b) := by
  unfold f32AddNormal
  apply f32Frac_encodeF32Normal
  · omega
  · exact f32AddFrac_lt _ hk

theorem f32AddNormal_sign (a b : Word) (hk : 174 ≤ Nat.log2 (f32AddMag a b))
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    f32Sign (f32AddNormal a b) = f32AddSign a b := by
  unfold f32AddNormal
  apply f32Sign_encodeF32Normal
  · omega
  · exact f32AddFrac_lt _ hk

theorem f32AddNormal_sig (a b : Word) (hk : 174 ≤ Nat.log2 (f32AddMag a b))
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    f32Sig (f32AddNormal a b) = f32AddSig (f32AddMag a b) := by
  unfold f32Sig
  rw [f32AddNormal_frac a b hk hE2]
  have hr := f32AddSig_range (f32AddMag a b) hk
  unfold f32AddFrac
  omega

/-- The encoded result decodes as the normal class with the selected fields. -/
theorem f32AddNormal_decode (a b : Word)
    (hMlo : 2 ^ 174 ≤ f32AddMag a b)
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    decodeF32 (f32AddNormal a b) =
      .normal (f32AddSign a b) (f32AddExp (f32AddMag a b))
        (f32AddFrac (f32AddMag a b)) := by
  have hM0 : f32AddMag a b ≠ 0 := by
    intro h0
    rw [h0] at hMlo
    simp at hMlo
  have hk : 174 ≤ Nat.log2 (f32AddMag a b) := (Nat.le_log2 hM0).mpr hMlo
  have hE1 : 1 ≤ f32AddExp (f32AddMag a b) := f32AddExp_pos _ hk
  rw [decodeF32_normal _ (by rw [f32AddNormal_exp a b hk hE2]; exact hE1)
    (by rw [f32AddNormal_exp a b hk hE2]; exact hE2)]
  rw [f32AddNormal_sign a b hk hE2, f32AddNormal_exp a b hk hE2,
    f32AddNormal_frac a b hk hE2]

theorem f32AddMant_mul_quantum (M : Nat) :
    f32AddMant M * f32AddQuantum M = f32AddRounded M := by
  unfold f32AddMant
  exact Nat.div_mul_cancel (roundEvenNat_dvd _ _)

theorem f32AddNormal_scaled300 (a b : Word) (hk : 174 ≤ Nat.log2 (f32AddMag a b))
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    f32Scaled300 (f32AddNormal a b) = f32AddRounded (f32AddMag a b) := by
  let M := f32AddMag a b
  have hk' : 174 ≤ Nat.log2 M := hk
  have hE2' : f32AddExp M ≤ 254 := hE2
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0] at hk'
    simp at hk'
  have hb := (Nat.log2_eq_iff hM0).mp rfl
  have hq : f32AddQuantum M = 2 ^ (Nat.log2 M - 23) := rfl
  unfold f32Scaled300 f32Scaled
  rw [f32AddNormal_sig a b hk hE2, f32AddNormal_exp a b hk hE2]
  change f32AddSig M * 2 ^ f32AddExp M * 2 ^ 150 = f32AddRounded M
  rw [Nat.mul_assoc, ← Nat.pow_add]
  have hmant := f32AddMant_mul_quantum M
  by_cases hc : f32AddMant M = 2 ^ 24
  · have hcarry : f32AddCarry M = 1 := by
      unfold f32AddCarry
      rw [ite_eq_left hc]
    have hexp : f32AddExp M = Nat.log2 M - 172 := by
      rw [f32AddExp_eq, hcarry]
      omega
    have hsig : f32AddSig M = 2 ^ 23 := by
      unfold f32AddSig
      rw [ite_eq_left hc]
    rw [hexp, hsig]
    have hR : f32AddRounded M = 2 ^ (Nat.log2 M + 1) := by
      rw [← hmant, hc, hq, ← Nat.pow_add]
      rw [show 24 + (Nat.log2 M - 23) = Nat.log2 M + 1 by omega]
    rw [hR]
    rw [show Nat.log2 M - 172 + 150 = Nat.log2 M - 22 by omega]
    rw [← Nat.pow_add]
    rw [show 23 + (Nat.log2 M - 22) = Nat.log2 M + 1 by omega]
  · have hcarry : f32AddCarry M = 0 := by
      unfold f32AddCarry
      rw [ite_eq_right hc]
    have hexp : f32AddExp M = Nat.log2 M - 173 := by
      rw [f32AddExp_eq, hcarry, Nat.add_zero]
    have hsig : f32AddSig M = f32AddMant M := by
      unfold f32AddSig
      rw [ite_eq_right hc]
    rw [hexp, hsig, ← hmant, hq]
    rw [show Nat.log2 M - 173 + 150 = Nat.log2 M - 23 by omega]

/-! ## Rounding error -/

theorem f32AddRounded_error (M : Nat) (hk : 174 ≤ Nat.log2 M) :
    f32AddRounded M ≤ M + 2 ^ (Nat.log2 M - 24) ∧
      M ≤ f32AddRounded M + 2 ^ (Nat.log2 M - 24) := by
  have hqpos : 0 < f32AddQuantum M := f32AddQuantum_pos M
  have hhalf : f32AddQuantum M / 2 = 2 ^ (Nat.log2 M - 24) :=
    f32AddQuantum_half M hk
  constructor
  · unfold f32AddRounded
    rw [← hhalf]
    exact roundEvenNat_le_add_half _ _ hqpos
  · unfold f32AddRounded
    rw [← hhalf]
    exact le_roundEvenNat_add_half _ _ hqpos

theorem f32AddHalfUlpScale (M : Nat) (hk : 174 ≤ Nat.log2 M) :
    2 ^ (Nat.log2 M - 24) ≤ 2 ^ (f32AddExp M + 149) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [f32AddExp_eq]
  omega

theorem f32AddNormal_signedScaled300 (a b : Word)
    (hk : 174 ≤ Nat.log2 (f32AddMag a b))
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    f32SignedScaled300 (f32AddNormal a b) =
      if f32AddSign a b then -(f32AddRounded (f32AddMag a b) : Int)
      else (f32AddRounded (f32AddMag a b) : Int) := by
  unfold f32SignedScaled300
  rw [f32AddNormal_sign a b hk hE2, f32AddNormal_scaled300 a b hk hE2]

theorem f32AddExactScaled_eq_sign (a b : Word) :
    f32AddExactScaled a b =
      if f32AddSign a b then -(f32AddMag a b : Int)
      else (f32AddMag a b : Int) := by
  unfold f32AddSign f32AddMag
  by_cases h : f32AddExactScaled a b < 0
  · have hb : decide (f32AddExactScaled a b < 0) = true := decide_eq_true h
    rw [hb, ite_eq_left (by decide : (true = true))]
    exact Int.eq_neg_natAbs_of_nonpos (by omega)
  · have hb : decide (f32AddExactScaled a b < 0) = false := decide_eq_false h
    rw [hb, ite_eq_right (by decide : ¬ (false = true))]
    have hY : 0 ≤ f32AddExactScaled a b := by omega
    exact (Int.natAbs_of_nonneg hY).symm

/-! ## Value-level half-ulp bound -/

theorem int_natAbs_le_of_bounds {x : Int} {B : Nat}
    (h1 : x ≤ (B : Int)) (h2 : -x ≤ (B : Int)) : x.natAbs ≤ B := by
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx] at h1 ⊢
    exact Int.ofNat_le.mp h1
  · rw [hx] at h2 ⊢
    simpa using h2

theorem f32AddNormal_signed_error (a b : Word)
    (hk : 174 ≤ Nat.log2 (f32AddMag a b))
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    (f32SignedScaled300 (f32AddNormal a b) - f32AddExactScaled a b).natAbs ≤
      2 ^ (Nat.log2 (f32AddMag a b) - 24) := by
  let M := f32AddMag a b
  let R := f32AddRounded M
  let h := 2 ^ (Nat.log2 M - 24)
  have hk' : 174 ≤ Nat.log2 M := hk
  have herr := f32AddRounded_error M hk'
  have hRM : R ≤ M + h := herr.1
  have hMR : M ≤ R + h := herr.2
  have hRM' : (R : Int) ≤ (M : Int) + (h : Int) := by exact_mod_cast hRM
  have hMR' : (M : Int) ≤ (R : Int) + (h : Int) := by exact_mod_cast hMR
  rw [f32AddNormal_signedScaled300 a b hk hE2, f32AddExactScaled_eq_sign]
  change ((if f32AddSign a b then -(R : Int) else (R : Int)) -
      (if f32AddSign a b then -(M : Int) else (M : Int))).natAbs ≤ h
  by_cases hs : f32AddSign a b
  · rw [ite_eq_left hs, ite_eq_left hs]
    apply int_natAbs_le_of_bounds
    · omega
    · omega
  · rw [ite_eq_right hs, ite_eq_right hs]
    apply int_natAbs_le_of_bounds
    · omega
    · omega

theorem int_le_and_neg_le_of_natAbs_le {x : Int} {B : Nat} (h : x.natAbs ≤ B) :
    x ≤ (B : Int) ∧ -x ≤ (B : Int) := by
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx]
    constructor
    · exact_mod_cast h
    · have hz : (0 : Int) ≤ (B : Int) := by exact_mod_cast (Nat.zero_le B)
      omega
  · rw [hx]
    constructor
    · have hz : (0 : Int) ≤ (B : Int) := by exact_mod_cast (Nat.zero_le B)
      omega
    · rw [Int.neg_neg]
      exact_mod_cast h

theorem rat_neg_div (x : Rat) (D : Rat) : -(x / D) = (-x) / D := by
  rw [Rat.div_def, Rat.div_def, ← Rat.neg_mul]

theorem rat_abs_div_le_of_int_natAbs_le {x : Int} {B : Nat} {D : Rat}
    (hD : 0 < D) (hx : x.natAbs ≤ B) :
    ((x : Rat) / D).abs ≤ (B : Rat) / D := by
  have hDne : D ≠ 0 := Rat.ne_of_gt hD
  have hDinv : 0 ≤ D⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hD)
  have hb := int_le_and_neg_le_of_natAbs_le hx
  have h1 : (x : Rat) / D ≤ (B : Rat) / D := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) hDinv
  have h2 : -((x : Rat) / D) ≤ (B : Rat) / D := by
    rw [rat_neg_div, Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2) hDinv
  exact rat_abs_le_of_bounds h1 h2

theorem rat_eq_div_of_mul_eq {x : Rat} {n : Int} {D : Rat}
    (hD : D ≠ 0) (h : x * D = (n : Rat)) :
    x = (n : Rat) / D := by
  rw [Rat.div_def, ← h, Rat.mul_assoc, Rat.mul_inv_cancel D hD, Rat.mul_one]

theorem rat_int_div_sub (x y : Int) (D : Rat) :
    (x : Rat) / D - (y : Rat) / D = ((x - y : Int) : Rat) / D := by
  rw [Rat.intCast_sub, Rat.div_def, Rat.div_def, Rat.div_def]
  conv =>
    rhs
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
  rw [Rat.sub_eq_add_neg]

theorem f32HalfUlp_eq_pow_div (x : Word) :
    f32HalfUlp x = ((2 ^ (f32Exp x + 149) : Nat) : Rat) / (2 : Rat) ^ 300 := by
  unfold f32HalfUlp
  rw [← rat_pow_div_eq (f32Exp x)]

/-! ## Final normal-result theorems -/

theorem f32AddNormal_halfUlp (a b : Word) (_ha : f32Normal a)
    (_hb : f32Normal b)
    (hMlo : 2 ^ 174 ≤ f32AddMag a b)
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    (f32SignedValue (f32AddNormal a b) -
        (f32SignedValue a + f32SignedValue b)).abs ≤
      f32HalfUlp (f32AddNormal a b) := by
  let M := f32AddMag a b
  let Y := f32AddExactScaled a b
  let R := f32AddRounded M
  let SR := f32SignedScaled300 (f32AddNormal a b)
  let D : Rat := (2 : Rat) ^ 300
  have hMlo' : 2 ^ 174 ≤ M := hMlo
  have hE2' : f32AddExp M ≤ 254 := hE2
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0] at hMlo'
    simp at hMlo'
  have hk : 174 ≤ Nat.log2 M := (Nat.le_log2 hM0).mpr hMlo'
  have hDpos : (0 : Rat) < D := by
    unfold D
    exact Rat.pow_pos (by decide : (0 : Rat) < 2)
  have hDne : D ≠ 0 := Rat.ne_of_gt hDpos
  have hresMul : f32SignedValue (f32AddNormal a b) * D = (SR : Rat) := by
    dsimp [SR, D]
    exact f32SignedValue_mul_two_pow_300 (f32AddNormal a b)
  have hresDiv : f32SignedValue (f32AddNormal a b) = (SR : Rat) / D :=
    rat_eq_div_of_mul_eq hDne hresMul
  have hexactDiv : f32SignedValue a + f32SignedValue b = (Y : Rat) / D := by
    dsimp [Y, D]
    exact (f32AddExactScaled_value a b).symm
  have hdiff : f32SignedValue (f32AddNormal a b) -
      (f32SignedValue a + f32SignedValue b) = ((SR - Y : Int) : Rat) / D := by
    rw [hresDiv, hexactDiv, rat_int_div_sub]
  have hInt := f32AddNormal_signed_error a b hk hE2'
  have hrat := rat_abs_div_le_of_int_natAbs_le hDpos hInt
  have hpow := f32AddHalfUlpScale M hk
  have hhalf : ((2 ^ (Nat.log2 M - 24) : Nat) : Rat) / D ≤
      f32HalfUlp (f32AddNormal a b) := by
    rw [f32HalfUlp_eq_pow_div, f32AddNormal_exp a b hk hE2']
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (Rat.inv_pos.mpr hDpos))
    · exact_mod_cast hpow
  rw [hdiff]
  exact Rat.le_trans hrat (by simpa [D] using hhalf)

/-- The encoded addition result is normal whenever the exact magnitude and
selected exponent satisfy the stated normal-range hypotheses. -/
theorem f32AddNormal_normal (a b : Word)
    (hMlo : 2 ^ 174 ≤ f32AddMag a b)
    (hE2 : f32AddExp (f32AddMag a b) ≤ 254) :
    f32Normal (f32AddNormal a b) := by
  have hM0 : f32AddMag a b ≠ 0 := by
    intro h0
    rw [h0] at hMlo
    simp at hMlo
  have hk : 174 ≤ Nat.log2 (f32AddMag a b) := (Nat.le_log2 hM0).mpr hMlo
  constructor
  · rw [f32AddNormal_exp a b hk hE2]
    exact f32AddExp_pos _ hk
  · rw [f32AddNormal_exp a b hk hE2]
    exact hE2

/-- A convenient magnitude bound `2^174 ≤ M < 2^427` also keeps the result
normal; the upper bound rules out the top-binade carry into exponent `255`. -/
theorem f32AddNormal_halfUlp_of_mag_lt (a b : Word) (ha : f32Normal a)
    (hb : f32Normal b)
    (hMlo : 2 ^ 174 ≤ f32AddMag a b)
    (hMhi : f32AddMag a b < 2 ^ 427) :
    (f32SignedValue (f32AddNormal a b) -
        (f32SignedValue a + f32SignedValue b)).abs ≤
      f32HalfUlp (f32AddNormal a b) := by
  apply f32AddNormal_halfUlp a b ha hb hMlo
  have hM0 : f32AddMag a b ≠ 0 := by
    intro h0
    rw [h0] at hMlo
    simp at hMlo
  have hk : Nat.log2 (f32AddMag a b) < 427 := (Nat.log2_lt hM0).mpr hMhi
  rw [f32AddExp_eq]
  have hc := f32AddCarry_le (f32AddMag a b)
  omega

/-- The normal-result class used by the addition contract. -/
def f32AddOk (a b : Word) : Prop :=
  f32Normal a ∧ f32Normal b ∧ 2 ^ 174 ≤ f32AddMag a b ∧
    f32AddExp (f32AddMag a b) ≤ 254

/-- The FP32 addition contract, in the shape of `Fp32AluModel.add_value`. -/
theorem fp32Add_value (a b : Word) (h : f32AddOk a b) :
    (f32SignedValue (f32AddNormal a b) -
        (f32SignedValue a + f32SignedValue b)).abs ≤
      f32HalfUlp (f32AddNormal a b) :=
  f32AddNormal_halfUlp a b h.1 h.2.1 h.2.2.1 h.2.2.2

end IntelGpu
