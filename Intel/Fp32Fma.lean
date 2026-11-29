-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32Add

@[expose] public section

/-!
# Finite FP32 fused multiply-add

This module models the value of a finite normal FP32 fused
multiply-add with one round-to-nearest-even step.  The exact fused sum is held
at the common integer scale `2 ^ 300`:

* `fmaScaledInt` is the signed exact product plus addend at that scale;
* `fmaDestExp` and `fmaDestQuantum` select the destination binade from the
  magnitude with `Nat.log2`;
* `fmaRoundedFine` performs the single `roundEvenNat` rounding, and
  `fmaResultWord` encodes the rounded normal result (including the binade
  carry).

The main theorem bounds the signed error by half an ulp of the encoded result.

## Outside the model

Subnormal operands/results, zero and cancellation, overflow, NaN, infinity,
exception flags and bit-level hardware adder behavior are not modeled. The
hypotheses `hlo` and `hfine` select the normal finite range.
-/

namespace IntelGpu

noncomputable section

/-! ## Exact fused sum at the `2 ^ 300` scale -/

/-- A natural magnitude with an explicit sign as an integer. -/
def fmaSignedNat (neg : Bool) (n : Nat) : Int :=
  if neg then -((n : Nat) : Int) else ((n : Nat) : Int)

/-- The exact product at the `2 ^ 300` scale. -/
def fmaProductScaled (a b : Word) : Int :=
  fmaSignedNat (fpMulSign a b) (f32Scaled a * f32Scaled b)

/-- The addend shifted from the `2 ^ 150` value scale to `2 ^ 300`. -/
def fmaAddendScaled (c : Word) : Int :=
  f32SignedScaled300 c

/-- Exact `a * b + c` at the common integer scale `2 ^ 300`. -/
def fmaScaledInt (a b c : Word) : Int :=
  fmaProductScaled a b + fmaAddendScaled c

theorem fmaSignedNat_nat (n : Nat) :
    fmaSignedNat false n = ((n : Nat) : Int) := by
  simp [fmaSignedNat]

theorem fmaSignedNat_neg (n : Nat) :
    fmaSignedNat true n = -((n : Nat) : Int) := by
  simp [fmaSignedNat]

/-- A signed scaled value times `2 ^ 150` is the corresponding signed integer. -/
theorem f32SignedValue_mul_two_pow_150 (x : Word) :
    f32SignedValue x * (2 : Rat) ^ 150 =
      ((fmaSignedNat (f32Sign x) (f32Scaled x) : Int) : Rat) := by
  by_cases hs : f32Sign x
  · rw [f32SignedValue_of_sign_true x hs]
    rw [Rat.neg_mul, f32Value_mul_two_pow_150]
    simp [fmaSignedNat, hs, Rat.intCast_natCast]
  · have hf : f32Sign x = false := by
      cases h : f32Sign x <;> simp_all
    rw [f32SignedValue_of_sign_false x hf]
    rw [f32Value_mul_two_pow_150]
    simp [fmaSignedNat, hf, Rat.intCast_natCast]

/-- Multiplying signed operands multiplies their signs. -/
theorem fmaSignedNat_mul (sa sb : Bool) (m n : Nat) :
    ((fmaSignedNat sa m : Int) : Rat) * ((fmaSignedNat sb n : Int) : Rat) =
      ((fmaSignedNat (sa != sb) (m * n) : Int) : Rat) := by
  cases sa <;> cases sb <;>
    simp [fmaSignedNat, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

/-- The exact signed product scales to `fmaProductScaled`. -/
theorem f32SignedValue_mul_mul_two_pow_300 (a b : Word) :
    (f32SignedValue a * f32SignedValue b) * (2 : Rat) ^ 300 =
      ((fmaProductScaled a b : Int) : Rat) := by
  rw [rat_two_pow_300_eq]
  calc
    (f32SignedValue a * f32SignedValue b) *
        ((2 : Rat) ^ 150 * (2 : Rat) ^ 150) =
        (f32SignedValue a * (2 : Rat) ^ 150) *
          (f32SignedValue b * (2 : Rat) ^ 150) := by
      simp [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
    _ = ((fmaSignedNat (f32Sign a) (f32Scaled a) : Int) : Rat) *
          ((fmaSignedNat (f32Sign b) (f32Scaled b) : Int) : Rat) := by
      rw [f32SignedValue_mul_two_pow_150, f32SignedValue_mul_two_pow_150]
    _ = ((fmaSignedNat (f32Sign a != f32Sign b)
          (f32Scaled a * f32Scaled b) : Int) : Rat) :=
      fmaSignedNat_mul (f32Sign a) (f32Sign b) (f32Scaled a) (f32Scaled b)
    _ = ((fmaProductScaled a b : Int) : Rat) := by
      simp [fmaProductScaled, fpMulSign]

/-- The exact fused sum is `fmaScaledInt / 2 ^ 300`. -/
theorem fmaScaledInt_value (a b c : Word) :
    ((fmaScaledInt a b c : Int) : Rat) / (2 : Rat) ^ 300 =
      f32SignedValue a * f32SignedValue b + f32SignedValue c := by
  let D : Rat := (2 : Rat) ^ 300
  have hDpos : (0 : Rat) < D := Rat.pow_pos (by decide)
  have hDne : D ≠ 0 := Rat.ne_of_gt hDpos
  have hprod := f32SignedValue_mul_mul_two_pow_300 a b
  have hadd := f32SignedValue_mul_two_pow_300 c
  have hPinv : ((fmaProductScaled a b : Int) : Rat) * D⁻¹ =
      f32SignedValue a * f32SignedValue b := by
    rw [← hprod, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]
  have hAinv : ((fmaAddendScaled c : Int) : Rat) * D⁻¹ = f32SignedValue c := by
    simp only [fmaAddendScaled]
    rw [← hadd, Rat.mul_assoc, Rat.mul_inv_cancel D hDne, Rat.mul_one]
  unfold fmaScaledInt
  rw [Rat.div_def, Rat.intCast_add, Rat.add_mul, hPinv, hAinv]

/-! ## Destination binade and one rounding -/

/-- Biased destination exponent for a normal FP32 result at scale `2 ^ 300`. -/
def fmaDestExp (m : Nat) : Nat :=
  Nat.log2 m - 173

/-- Destination quantum at scale `2 ^ 300`. -/
def fmaDestQuantum (m : Nat) : Nat :=
  2 ^ (fmaDestExp m + 150)

/-- The single round-to-nearest-even step at the destination quantum. -/
def fmaRoundedFine (m : Nat) : Nat :=
  roundEvenNat (fmaDestQuantum m) m

/-- The rounded significand before a possible binade carry. -/
def fmaRoundedSig (m : Nat) : Nat :=
  fmaRoundedFine m / fmaDestQuantum m

/-- One when rounding carries into the next binade. -/
def fmaCarry (m : Nat) : Nat :=
  if fmaRoundedSig m = 2 ^ 24 then 1 else 0

/-- Final 24-bit significand, renormalized after a carry. -/
def fmaResultSig (m : Nat) : Nat :=
  if fmaCarry m = 1 then 2 ^ 23 else fmaRoundedSig m

/-- Final biased exponent, incremented after a carry. -/
def fmaResultExp (m : Nat) : Nat :=
  fmaDestExp m + fmaCarry m

theorem fmaDestQuantum_pos (m : Nat) : 0 < fmaDestQuantum m :=
  Nat.two_pow_pos _

theorem fmaDestQuantum_eq_pow (m : Nat) (hL : 173 ≤ Nat.log2 m) :
    fmaDestQuantum m = 2 ^ (Nat.log2 m - 23) := by
  unfold fmaDestQuantum fmaDestExp
  congr 1
  omega

/-- A rounded quotient in the selected binade lies between `2^23` and `2^24`. -/
theorem roundEvenNat_div_mem_2pow23 (q m : Nat) (hq : 0 < q)
    (hlo : 2 ^ 23 * q ≤ m) (hhi : m < 2 ^ 24 * q) :
    2 ^ 23 ≤ roundEvenNat q m / q ∧ roundEvenNat q m / q ≤ 2 ^ 24 := by
  have hr := roundEvenNat_div_mul q m
  have hhalf : q / 2 < q := Nat.div_lt_self hq (by decide)
  constructor
  · exact Nat.le_of_not_lt (by
      intro hlt
      have hk : roundEvenNat q m / q ≤ 2 ^ 23 - 1 := by omega
      have hkq : roundEvenNat q m / q * q ≤ (2 ^ 23 - 1) * q :=
        Nat.mul_le_mul_right _ hk
      have hle := le_roundEvenNat_add_half q m hq
      rw [← hr] at hle
      omega)
  · apply Nat.le_of_lt_succ
    exact Nat.lt_of_not_le (by
      intro hk
      have hkq : (2 ^ 24 + 1) * q ≤ roundEvenNat q m / q * q :=
        Nat.mul_le_mul_right _ (by omega)
      have hle := roundEvenNat_le_add_half q m hq
      rw [← hr] at hle
      omega)

theorem fmaRoundedSig_mem (m : Nat) (hlo : 2 ^ 174 ≤ m) :
    2 ^ 23 ≤ fmaRoundedSig m ∧ fmaRoundedSig m ≤ 2 ^ 24 := by
  have hm0 : m ≠ 0 := by omega
  have hL : 174 ≤ Nat.log2 m := (Nat.le_log2 hm0).mpr hlo
  have hL173 : 173 ≤ Nat.log2 m := by omega
  have hq : 0 < fmaDestQuantum m := fmaDestQuantum_pos m
  have hqpow : fmaDestQuantum m = 2 ^ (Nat.log2 m - 23) :=
    fmaDestQuantum_eq_pow m hL173
  have hlow : 2 ^ 23 * fmaDestQuantum m ≤ m := by
    rw [hqpow, ← Nat.pow_add]
    have hpow : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm0
    have hexp : 23 + (Nat.log2 m - 23) = Nat.log2 m := by omega
    rwa [hexp]
  have hhigh : m < 2 ^ 24 * fmaDestQuantum m := by
    rw [hqpow, ← Nat.pow_add]
    have hpow : m < 2 ^ (Nat.log2 m + 1) :=
      (Nat.log2_lt hm0).mp (Nat.lt_succ_self _)
    have hexp : 24 + (Nat.log2 m - 23) = Nat.log2 m + 1 := by omega
    rwa [hexp]
  exact roundEvenNat_div_mem_2pow23 (fmaDestQuantum m) m hq hlow hhigh

theorem fmaRoundedSig_mul_quantum (m : Nat) :
    fmaRoundedSig m * fmaDestQuantum m = fmaRoundedFine m := by
  unfold fmaRoundedSig
  exact Nat.div_mul_cancel (roundEvenNat_dvd _ _)

theorem fmaResultSig_mem (m : Nat) (hlo : 2 ^ 174 ≤ m) :
    2 ^ 23 ≤ fmaResultSig m ∧ fmaResultSig m < 2 ^ 24 := by
  obtain ⟨hge, hle⟩ := fmaRoundedSig_mem m hlo
  by_cases hc : fmaRoundedSig m = 2 ^ 24
  · have hcarry : fmaCarry m = 1 := by
      unfold fmaCarry
      rw [ite_eq_left hc]
    constructor
    · simp [fmaResultSig, hcarry]
    · simp [fmaResultSig, hcarry]
  · have hcarry : fmaCarry m = 0 := by simp [fmaCarry, hc]
    constructor
    · simpa [fmaResultSig, hcarry] using hge
    · have hlt : fmaRoundedSig m < 2 ^ 24 := by omega
      simpa [fmaResultSig, hcarry] using hlt

theorem two_pow23_mul_destQuantum (m : Nat) (hL : 173 ≤ Nat.log2 m) :
    2 ^ 23 * fmaDestQuantum m = 2 ^ Nat.log2 m := by
  rw [fmaDestQuantum_eq_pow m hL, ← Nat.pow_add]
  congr 1
  omega

theorem fmaRoundedFine_lower (m : Nat) (hlo : 2 ^ 174 ≤ m) :
    2 ^ Nat.log2 m ≤ fmaRoundedFine m := by
  have hm0 : m ≠ 0 := by omega
  have hL : 174 ≤ Nat.log2 m := (Nat.le_log2 hm0).mpr hlo
  have hL173 : 173 ≤ Nat.log2 m := by omega
  have hsig := (fmaRoundedSig_mem m hlo).1
  calc
    2 ^ Nat.log2 m = 2 ^ 23 * fmaDestQuantum m :=
      (two_pow23_mul_destQuantum m hL173).symm
    _ ≤ fmaRoundedSig m * fmaDestQuantum m := Nat.mul_le_mul_right _ hsig
    _ = fmaRoundedFine m := fmaRoundedSig_mul_quantum m

set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 512 in
theorem fmaResultExp_le_254 (m : Nat) (hlo : 2 ^ 174 ≤ m)
    (hfine : fmaRoundedFine m < 2 ^ 428) :
    fmaResultExp m ≤ 254 := by
  have hm0 : m ≠ 0 := by omega
  have hL : 174 ≤ Nat.log2 m := (Nat.le_log2 hm0).mpr hlo
  have hL173 : 173 ≤ Nat.log2 m := by omega
  by_cases hc : fmaRoundedSig m = 2 ^ 24
  · have hcarry : fmaCarry m = 1 := by
      unfold fmaCarry
      rw [ite_eq_left hc]
    have hR : fmaRoundedFine m = 2 ^ (Nat.log2 m + 1) := by
      rw [← fmaRoundedSig_mul_quantum m, hc,
        fmaDestQuantum_eq_pow m hL173, ← Nat.pow_add]
      congr 1
      omega
    have hLlt : Nat.log2 m < 427 := Nat.lt_of_not_ge (by
      intro hge0
      have hge : 428 ≤ Nat.log2 m + 1 := by omega
      have hpow : 2 ^ 428 ≤ 2 ^ (Nat.log2 m + 1) :=
        Nat.pow_le_pow_right (by decide) hge
      omega)
    have hExp : fmaResultExp m = fmaDestExp m + 1 := by
      unfold fmaResultExp
      rw [hcarry]
    rw [hExp]
    unfold fmaDestExp
    omega
  · have hcarry : fmaCarry m = 0 := by
      unfold fmaCarry
      rw [ite_eq_right hc]
    have hRlow := fmaRoundedFine_lower m hlo
    have hLlt : Nat.log2 m < 428 := Nat.lt_of_not_ge (by
      intro hge0
      have hge : 428 ≤ Nat.log2 m := by omega
      have hpow : 2 ^ 428 ≤ 2 ^ Nat.log2 m :=
        Nat.pow_le_pow_right (by decide) hge
      omega)
    have hExp : fmaResultExp m = fmaDestExp m := by
      unfold fmaResultExp
      rw [hcarry]
      rw [Nat.add_zero]
    rw [hExp]
    unfold fmaDestExp
    omega

theorem fmaResultExp_pos (m : Nat) (hlo : 2 ^ 174 ≤ m) :
    0 < fmaResultExp m := by
  have hm0 : m ≠ 0 := by omega
  have hL : 174 ≤ Nat.log2 m := (Nat.le_log2 hm0).mpr hlo
  unfold fmaResultExp fmaDestExp
  omega

theorem fmaCarry_pow_identity (E : Nat) :
    2 ^ 23 * 2 ^ (E + 1) * 2 ^ 150 = 2 ^ 24 * 2 ^ (E + 150) := by
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  congr 1
  omega

theorem fmaNoCarry_pow_identity (s E : Nat) :
    s * 2 ^ E * 2 ^ 150 = s * 2 ^ (E + 150) := by
  rw [Nat.pow_add, Nat.mul_assoc]

theorem fmaResult_scaled_eq_rounded (m : Nat) (hlo : 2 ^ 174 ≤ m) :
    fmaResultSig m * 2 ^ fmaResultExp m * 2 ^ 150 = fmaRoundedFine m := by
  have hm0 : m ≠ 0 := by omega
  have hL : 174 ≤ Nat.log2 m := (Nat.le_log2 hm0).mpr hlo
  have hL173 : 173 ≤ Nat.log2 m := by omega
  by_cases hc : fmaRoundedSig m = 2 ^ 24
  · have hcarry : fmaCarry m = 1 := by
      unfold fmaCarry
      rw [ite_eq_left hc]
    have hsig : fmaResultSig m = 2 ^ 23 := by
      unfold fmaResultSig
      rw [ite_eq_left hcarry]
    have hexp : fmaResultExp m = fmaDestExp m + 1 := by
      unfold fmaResultExp
      rw [hcarry]
    rw [← fmaRoundedSig_mul_quantum m, hc, hsig, hexp]
    unfold fmaDestQuantum
    exact fmaCarry_pow_identity (fmaDestExp m)
  · have hcarry : fmaCarry m = 0 := by
      unfold fmaCarry
      rw [ite_eq_right hc]
    have hsig : fmaResultSig m = fmaRoundedSig m := by
      unfold fmaResultSig
      rw [ite_eq_right (by rw [hcarry]; decide)]
    have hexp : fmaResultExp m = fmaDestExp m := by
      unfold fmaResultExp
      rw [hcarry]
      rw [Nat.add_zero]
    rw [← fmaRoundedSig_mul_quantum m, hsig, hexp]
    unfold fmaDestQuantum
    exact fmaNoCarry_pow_identity (fmaRoundedSig m) (fmaDestExp m)

/-! ## Encoding the normal result -/

/-- Encode a signed exact fused integer as a normal FP32 word. -/
def fmaResultWordOfZ (Z : Int) : Word :=
  encodeF32Normal (decide (Z < 0)) (fmaResultExp Z.natAbs)
    (fmaResultSig Z.natAbs - 2 ^ 23)

/-- The prototype FP32 fused multiply-add word. -/
def fmaResultWord (a b c : Word) : Word :=
  fmaResultWordOfZ (fmaScaledInt a b c)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
theorem fmaScaled_resultWordOfZ (Z : Int) (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    f32Scaled (fmaResultWordOfZ Z) =
      fmaResultSig Z.natAbs * 2 ^ fmaResultExp Z.natAbs := by
  have hsig := fmaResultSig_mem Z.natAbs hlo
  have hExpLe := fmaResultExp_le_254 Z.natAbs hlo hfine
  have hfrac : fmaResultSig Z.natAbs - 2 ^ 23 < 2 ^ 23 := by omega
  unfold fmaResultWordOfZ f32Scaled f32Sig
  rw [f32Frac_encodeF32Normal _ _ _ (by omega) hfrac,
    f32Exp_encodeF32Normal _ _ _ (by omega) hfrac]
  have hsig_eq : 2 ^ 23 + (fmaResultSig Z.natAbs - 2 ^ 23) =
      fmaResultSig Z.natAbs := by omega
  rw [hsig_eq]

theorem f32Scaled300_resultWordOfZ (Z : Int) (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    f32Scaled300 (fmaResultWordOfZ Z) = fmaRoundedFine Z.natAbs := by
  unfold f32Scaled300
  rw [fmaScaled_resultWordOfZ Z hlo hfine]
  exact fmaResult_scaled_eq_rounded Z.natAbs hlo

theorem f32Sign_resultWordOfZ (Z : Int) (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    f32Sign (fmaResultWordOfZ Z) = decide (Z < 0) := by
  have hfrac : fmaResultSig Z.natAbs - 2 ^ 23 < 2 ^ 23 := by
    have hsig := fmaResultSig_mem Z.natAbs hlo
    omega
  have hExpLe := fmaResultExp_le_254 Z.natAbs hlo hfine
  unfold fmaResultWordOfZ
  exact f32Sign_encodeF32Normal _ _ _ (by omega) hfrac

theorem f32Value_resultWordOfZ (Z : Int) (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    f32Value (fmaResultWordOfZ Z) =
      ((fmaRoundedFine Z.natAbs : Nat) : Rat) / (2 : Rat) ^ 300 := by
  have hDpos : (0 : Rat) < (2 : Rat) ^ 300 := Rat.pow_pos (by decide)
  have hDne : (2 : Rat) ^ 300 ≠ 0 := Rat.ne_of_gt hDpos
  have hmul := f32Value_mul_two_pow_300 (fmaResultWordOfZ Z)
  have hscaled := f32Scaled300_resultWordOfZ Z hlo hfine
  have hprod : f32Value (fmaResultWordOfZ Z) * (2 : Rat) ^ 300 =
      ((fmaRoundedFine Z.natAbs : Nat) : Rat) := by
    rw [hmul, hscaled]
  calc
    f32Value (fmaResultWordOfZ Z) =
        f32Value (fmaResultWordOfZ Z) * (2 : Rat) ^ 300 / (2 : Rat) ^ 300 :=
      (Rat.mul_div_cancel hDne).symm
    _ = ((fmaRoundedFine Z.natAbs : Nat) : Rat) / (2 : Rat) ^ 300 := by
      rw [hprod]

theorem fmaSignedNat_natAbs (Z : Int) :
    fmaSignedNat (decide (Z < 0)) Z.natAbs = Z := by
  by_cases h : Z < 0
  · have hle : Z ≤ 0 := by omega
    rw [show decide (Z < 0) = true by simp [h]]
    change -((Z.natAbs : Int)) = Z
    exact (Int.eq_neg_natAbs_of_nonpos hle).symm
  · have hnonneg : 0 ≤ Z := by omega
    rw [show decide (Z < 0) = false by simp [h]]
    change ((Z.natAbs : Int)) = Z
    exact Int.natAbs_of_nonneg hnonneg

theorem f32SignedValue_resultWordOfZ_mul (Z : Int)
    (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    f32SignedValue (fmaResultWordOfZ Z) * (2 : Rat) ^ 300 =
      ((fmaSignedNat (decide (Z < 0)) (fmaRoundedFine Z.natAbs) : Int) :
        Rat) := by
  have hDpos : (0 : Rat) < (2 : Rat) ^ 300 := Rat.pow_pos (by decide)
  have hDne : (2 : Rat) ^ 300 ≠ 0 := Rat.ne_of_gt hDpos
  have hval := f32Value_resultWordOfZ Z hlo hfine
  have hvalD : f32Value (fmaResultWordOfZ Z) * (2 : Rat) ^ 300 =
      ((fmaRoundedFine Z.natAbs : Nat) : Rat) := by
    rw [hval]
    exact Rat.div_mul_cancel hDne
  have hsign := f32Sign_resultWordOfZ Z hlo hfine
  by_cases hz : Z < 0
  · have hsignT : f32Sign (fmaResultWordOfZ Z) = true := by
      rw [hsign]
      simp [hz]
    rw [f32SignedValue_of_sign_true _ hsignT, Rat.neg_mul, hvalD]
    simp [fmaSignedNat, hz, Rat.intCast_natCast]
  · have hsignF : f32Sign (fmaResultWordOfZ Z) = false := by
      rw [hsign]
      simp [hz]
    rw [f32SignedValue_of_sign_false _ hsignF, hvalD]
    simp [fmaSignedNat, hz, Rat.intCast_natCast]

/-! ## The integer and rational rounding error -/

theorem fmaRoundedFine_int_error (m : Nat) :
    ((fmaRoundedFine m : Int) - (m : Int)).natAbs ≤ fmaDestQuantum m / 2 := by
  unfold fmaRoundedFine
  have hq := fmaDestQuantum_pos m
  have h1 := roundEvenNat_le_add_half (fmaDestQuantum m) m hq
  have h2 := le_roundEvenNat_add_half (fmaDestQuantum m) m hq
  apply natAbs_le_of_bounds
  · omega
  · omega

theorem fmaSignedNat_sub_natAbs (s : Bool) (m n : Nat) :
    (fmaSignedNat s m - fmaSignedNat s n).natAbs =
      ((m : Int) - (n : Int)).natAbs := by
  cases s
  · simp [fmaSignedNat]
  · simp [fmaSignedNat]
    have hneg : -((m : Int)) + (n : Int) =
        -(((m : Int)) - ((n : Int))) := by omega
    rw [hneg, Int.natAbs_neg]

theorem fmaSignedNat_sub_eq_natAbs (Z : Int) :
    (fmaSignedNat (decide (Z < 0)) (fmaRoundedFine Z.natAbs) - Z).natAbs =
      ((fmaRoundedFine Z.natAbs : Int) - (Z.natAbs : Int)).natAbs := by
  have h := fmaSignedNat_sub_natAbs (decide (Z < 0))
    (fmaRoundedFine Z.natAbs) Z.natAbs
  simpa [fmaSignedNat_natAbs Z] using h

theorem int_bounds_of_natAbs_le {z : Int} {B : Nat} (h : z.natAbs ≤ B) :
    -((B : Int)) ≤ z ∧ z ≤ (B : Int) := by
  have hle : ((z.natAbs : Int)) ≤ (B : Int) := by exact_mod_cast h
  rcases Int.natAbs_eq z with hz | hz
  · rw [hz]
    constructor <;> omega
  · rw [hz]
    constructor <;> omega

theorem fmaDestQuantum_div_two (m : Nat) :
    fmaDestQuantum m / 2 = 2 ^ (fmaDestExp m + 149) := by
  unfold fmaDestQuantum
  have hexp : fmaDestExp m + 150 = (fmaDestExp m + 149) + 1 := by omega
  rw [hexp, Nat.pow_succ, Nat.mul_div_left _ (by decide : 0 < 2)]

theorem fmaResult_signedValue_error (Z : Int) (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    (f32SignedValue (fmaResultWordOfZ Z) -
        ((Z : Rat) / (2 : Rat) ^ 300)).abs ≤
      (((fmaDestQuantum Z.natAbs / 2 : Nat)) : Rat) / (2 : Rat) ^ 300 := by
  have hDpos : (0 : Rat) < (2 : Rat) ^ 300 := Rat.pow_pos (by decide)
  have hDne : (2 : Rat) ^ 300 ≠ 0 := Rat.ne_of_gt hDpos
  have hres := f32SignedValue_resultWordOfZ_mul Z hlo hfine
  have hInt : (fmaSignedNat (decide (Z < 0)) (fmaRoundedFine Z.natAbs) - Z).natAbs ≤
      fmaDestQuantum Z.natAbs / 2 := by
    rw [fmaSignedNat_sub_eq_natAbs Z]
    exact fmaRoundedFine_int_error Z.natAbs
  have hdiv := rat_abs_div_le_of_int_natAbs_le
    (x := fmaSignedNat (decide (Z < 0)) (fmaRoundedFine Z.natAbs) - Z)
    (B := fmaDestQuantum Z.natAbs / 2) (D := (2 : Rat) ^ 300) hDpos hInt
  have hdiff : (f32SignedValue (fmaResultWordOfZ Z) -
        ((Z : Rat) / (2 : Rat) ^ 300)) * (2 : Rat) ^ 300 =
      (((fmaSignedNat (decide (Z < 0)) (fmaRoundedFine Z.natAbs) - Z : Int)) :
        Rat) := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, hres,
      Rat.div_mul_cancel hDne]
    rw [Rat.intCast_sub, Rat.sub_eq_add_neg]
  calc
    (f32SignedValue (fmaResultWordOfZ Z) -
        ((Z : Rat) / (2 : Rat) ^ 300)).abs =
        ((f32SignedValue (fmaResultWordOfZ Z) -
          ((Z : Rat) / (2 : Rat) ^ 300)) * (2 : Rat) ^ 300 /
            (2 : Rat) ^ 300).abs := by
      rw [Rat.mul_div_cancel hDne]
    _ = (((fmaSignedNat (decide (Z < 0))
          (fmaRoundedFine Z.natAbs) - Z : Int) : Rat) /
            (2 : Rat) ^ 300).abs := by
      rw [hdiff]
    _ ≤ (((fmaDestQuantum Z.natAbs / 2 : Nat)) : Rat) /
          (2 : Rat) ^ 300 := hdiv

theorem fmaResult_signedValue_halfDestUlp (Z : Int)
    (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    (f32SignedValue (fmaResultWordOfZ Z) -
        ((Z : Rat) / (2 : Rat) ^ 300)).abs ≤
      (2 : Rat) ^ ((fmaDestExp Z.natAbs : Int) - 151) := by
  have h := fmaResult_signedValue_error Z hlo hfine
  rw [fmaDestQuantum_div_two, rat_pow_div_eq] at h
  exact h

theorem f32Exp_resultWordOfZ (Z : Int) (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    f32Exp (fmaResultWordOfZ Z) = fmaResultExp Z.natAbs := by
  have hfrac : fmaResultSig Z.natAbs - 2 ^ 23 < 2 ^ 23 := by
    have hsig := fmaResultSig_mem Z.natAbs hlo
    omega
  have hExpLe := fmaResultExp_le_254 Z.natAbs hlo hfine
  unfold fmaResultWordOfZ
  exact f32Exp_encodeF32Normal _ _ _ (by omega) hfrac

theorem rat_two_pow_halfUlp_succ (E : Nat) :
    (2 : Rat) ^ ((E : Int) - 151) ≤
      (2 : Rat) ^ (((E + 1 : Nat) : Int) - 151) := by
  have hexp : (((E + 1 : Nat) : Int) - 151) = ((E : Int) - 151) + 1 := by
    omega
  rw [hexp, Rat.zpow_add (by decide), Rat.zpow_one]
  calc
    (2 : Rat) ^ ((E : Int) - 151) =
        (2 : Rat) ^ ((E : Int) - 151) * 1 := (Rat.mul_one _).symm
    _ ≤ (2 : Rat) ^ ((E : Int) - 151) * 2 :=
      Rat.mul_le_mul_of_nonneg_left (by decide : (1 : Rat) ≤ 2)
        (Rat.zpow_nonneg (by decide))

theorem fmaResult_signedValue_halfUlp (Z : Int)
    (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    (f32SignedValue (fmaResultWordOfZ Z) -
        ((Z : Rat) / (2 : Rat) ^ 300)).abs ≤
      f32HalfUlp (fmaResultWordOfZ Z) := by
  have h := fmaResult_signedValue_halfDestUlp Z hlo hfine
  apply Rat.le_trans h
  unfold f32HalfUlp
  rw [f32Exp_resultWordOfZ Z hlo hfine]
  by_cases hc : fmaRoundedSig Z.natAbs = 2 ^ 24
  · have hcarry : fmaCarry Z.natAbs = 1 := by
      unfold fmaCarry
      rw [ite_eq_left hc]
    have hexp : fmaResultExp Z.natAbs = fmaDestExp Z.natAbs + 1 := by
      unfold fmaResultExp
      rw [hcarry]
    rw [hexp]
    exact rat_two_pow_halfUlp_succ (fmaDestExp Z.natAbs)
  · have hcarry : fmaCarry Z.natAbs = 0 := by
      unfold fmaCarry
      rw [ite_eq_right hc]
    have hexp : fmaResultExp Z.natAbs = fmaDestExp Z.natAbs := by
      unfold fmaResultExp
      rw [hcarry, Nat.add_zero]
    rw [hexp]
    exact Rat.le_refl

theorem fmaResult_normal (Z : Int) (hlo : 2 ^ 174 ≤ Z.natAbs)
    (hfine : fmaRoundedFine Z.natAbs < 2 ^ 428) :
    decodeF32 (fmaResultWordOfZ Z) =
      .normal (decide (Z < 0)) (fmaResultExp Z.natAbs)
        (fmaResultSig Z.natAbs - 2 ^ 23) := by
  have hfrac : fmaResultSig Z.natAbs - 2 ^ 23 < 2 ^ 23 := by
    have hsig := fmaResultSig_mem Z.natAbs hlo
    omega
  have hexp : f32Exp (fmaResultWordOfZ Z) = fmaResultExp Z.natAbs :=
    f32Exp_resultWordOfZ Z hlo hfine
  have hsign : f32Sign (fmaResultWordOfZ Z) = decide (Z < 0) :=
    f32Sign_resultWordOfZ Z hlo hfine
  have hExpLe := fmaResultExp_le_254 Z.natAbs hlo hfine
  have hf : f32Frac (fmaResultWordOfZ Z) =
      fmaResultSig Z.natAbs - 2 ^ 23 := by
    unfold fmaResultWordOfZ
    exact f32Frac_encodeF32Normal _ _ _ (by omega) hfrac
  have hnorm := decodeF32_normal (fmaResultWordOfZ Z)
    (by rw [hexp]; exact fmaResultExp_pos Z.natAbs hlo)
    (by rw [hexp]; exact hExpLe)
  rw [hsign, hexp, hf] at hnorm
  exact hnorm

/-- The three finite normal operand exponent ranges. -/
structure FmaNormalInputs (a b c : Word) : Prop where
  aLo : 1 ≤ f32Exp a
  aHi : f32Exp a ≤ 254
  bLo : 1 ≤ f32Exp b
  bHi : f32Exp b ≤ 254
  cLo : 1 ≤ f32Exp c
  cHi : f32Exp c ≤ 254

/-- Finite normal FP32 fused multiply-add with one round-to-nearest-even step.

`hlo` keeps the exact fused magnitude at or above the smallest normal FP32
magnitude after scaling by `2 ^ 300`; `hfine` keeps the rounded fine integer
below `2 ^ 428`, so the encoded result has biased exponent at most 254 and
does not overflow. -/
theorem fmaResult_halfUlp (a b c : Word) (_hin : FmaNormalInputs a b c)
    (hlo : 2 ^ 174 ≤ (fmaScaledInt a b c).natAbs)
    (hfine : fmaRoundedFine (fmaScaledInt a b c).natAbs < 2 ^ 428) :
    (f32SignedValue (fmaResultWord a b c) -
        (f32SignedValue a * f32SignedValue b + f32SignedValue c)).abs ≤
      f32HalfUlp (fmaResultWord a b c) := by
  have h := fmaResult_signedValue_halfUlp (fmaScaledInt a b c) hlo hfine
  unfold fmaResultWord
  rw [fmaScaledInt_value a b c] at h
  exact h

end

end IntelGpu
