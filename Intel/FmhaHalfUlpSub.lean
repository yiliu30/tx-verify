-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaHalfUlpBits

@[expose] public section

/-!
# Subnormal half-ulp bound

For a subnormal FP32 word the significand has no implicit bit and the value
is `m * 2^-149`, i.e. `2*m` at the `2^-150` scale used by `fp32Scaled`.
`fp32SubScaled` is exactly that scaled value, so the half-up bound is the
same significand bound doubled: the error is at most `2^16`, which is half a
BF16 subnormal ulp (`2^-133` in value units).

The word-level extraction uses `fpSubSigBV = mantissa` (no hidden bit).
Infinities and NaNs are not covered.
-/

namespace IntelGpu

/-- The subnormal value scaled by `2^150`: twice the 23-bit fraction. -/
def fp32SubScaled (neg : Bool) (m : Nat) : Int := fp32Scaled neg (2 * m) 0

set_option maxRecDepth 1000000 in
/-- The two-sided subnormal half-ulp bound, for both signs. -/
theorem fp32SubScaled_halfUlp (neg : Bool) (m : BitVec 24) :
    fp32SubScaled neg (halfUpRoundBits m).toNat - fp32SubScaled neg m.toNat ≤
      (2 : Int) ^ 16 ∧
    fp32SubScaled neg m.toNat - fp32SubScaled neg (halfUpRoundBits m).toNat ≤
      (2 : Int) ^ 16 := by
  cases neg
  · have h := fp32Scaled_halfUlp false m 0
    simp [fp32SubScaled, fp32Scaled] at h ⊢
    omega
  · have h := fp32Scaled_halfUlp true m 0
    simp [fp32SubScaled, fp32Scaled] at h ⊢
    omega

/-- The 23-bit fraction of a subnormal word (no implicit bit). -/
def fpSubSigBV (x : Word) : BitVec 24 := (x &&& 0x7FFFFF).setWidth 24

set_option maxRecDepth 1000000 in
/-- The word-level subnormal bound. -/
theorem bf16Subnormal_halfUlp (x : Word) (_hE : ((x >>> 23) &&& 0xFF) = 0) :
    fp32SubScaled (fpNeg x) (halfUpRoundBits (fpSubSigBV x)).toNat -
        fp32SubScaled (fpNeg x) (fpSubSigBV x).toNat ≤ (2 : Int) ^ 16 ∧
    fp32SubScaled (fpNeg x) (fpSubSigBV x).toNat -
        fp32SubScaled (fpNeg x) (halfUpRoundBits (fpSubSigBV x)).toNat ≤ (2 : Int) ^ 16 :=
  fp32SubScaled_halfUlp (fpNeg x) (fpSubSigBV x)

theorem fp32SubScaled_zero (neg : Bool) : fp32SubScaled neg 0 = 0 := by
  cases neg <;> simp [fp32SubScaled, fp32Scaled]

end IntelGpu
