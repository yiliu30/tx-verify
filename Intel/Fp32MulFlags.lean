-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32ClassValue
public import Intel.Fp32MulOverflow

@[expose] public section

/-!
# Normal multiply flags

The normal-multiply inexact flag (`fp32MulInexact`) is set exactly when
the significand product misses the rounding grid. The overflow result
reads as zero in the class-aware value domain.
-/

namespace IntelGpu

/-- The rounded significand equals the product exactly on grid multiples. -/
theorem fpMulRoundNat_eq_iff (p : Nat) :
    fpMulRoundNat p = p ↔ 2 ^ fpMulShift p ∣ p := by
  constructor
  · intro h
    have hd : 2 ^ fpMulShift p ∣ fpMulRoundNat p := fpMulRoundNat_dvd p
    rwa [h] at hd
  · intro h
    exact fpMulRoundNat_exact p h

/-- The inexact flag of the normal multiply. -/
def fp32MulInexact (a b : Word) : Bool :=
  decide (fpMulRoundNat (fpMulSig a b) ≠ fpMulSig a b)

/-- The flag is set exactly when the product misses the rounding grid. -/
theorem fp32MulInexact_iff (a b : Word) :
    fp32MulInexact a b = true ↔
      ¬ 2 ^ fpMulShift (fpMulSig a b) ∣ fpMulSig a b := by
  unfold fp32MulInexact
  rw [decide_eq_true_eq, ← fpMulRoundNat_eq_iff]

/-- An overflowed product reads as zero in the class-aware value domain. -/
theorem f32ClassValue_fp32MulFull_overflow (a b : Word) (sga sgb : Bool)
    (ea fa eb fb : Nat) (ha : decodeF32 a = .normal sga ea fa)
    (hb : decodeF32 b = .normal sgb eb fb) (hov : fp32MulOverflow a b = true) :
    f32ClassValue (fp32MulFull a b) = 0 := by
  rw [fp32MulFull_overflow a b sga sgb ea fa eb fb ha hb hov]
  exact f32ClassValue_inf _ (f32Exp_fp32Inf _) (f32Frac_fp32Inf _)


end IntelGpu
