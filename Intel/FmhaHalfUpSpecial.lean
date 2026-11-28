-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaHalfUlpSub

@[expose] public section

/-!
# Infinity and NaN edge cases

The half-up conversion keeps the high 16 bits of `x + 0x8000`.

* Infinities stay infinities (`bf16RoundHalfUp_posInf`/`_negInf`).
* A NaN whose top seven mantissa bits survive and whose low bits do not
  carry remains a NaN (`bf16RoundHalfUp_nan_high`).
* A NaN with only low payload bits loses them and becomes infinity
  (`bf16RoundHalfUp_nan_payload_lost`).
* A payload large enough to carry into the exponent can wrap; the all-ones
  case is the documented counterexample (`bf16RoundHalfUp_nan_wrap`).

The finite normal and subnormal bounds are stages 298-301.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
theorem bf16RoundHalfUp_posInf : bf16RoundHalfUp 0x7F800000 = 0x7F80 := by decide

set_option maxRecDepth 1000000 in
theorem bf16RoundHalfUp_negInf : bf16RoundHalfUp 0xFF800000 = 0xFF80 := by decide

set_option maxRecDepth 1000000 in
/-- Low-only NaN payloads are dropped and the result is infinity. -/
theorem bf16RoundHalfUp_nan_payload_lost : bf16RoundHalfUp 0x7F800001 = 0x7F80 := by
  decide

set_option maxRecDepth 1000000 in
/-- The all-ones NaN payload carries through the exponent and wraps. -/
theorem bf16RoundHalfUp_nan_wrap : bf16RoundHalfUp 0x7FFFFFFF = 0x8000 := by
  decide

set_option maxRecDepth 1000000 in
/-- A NaN with a surviving high payload and no carry stays a NaN. -/
theorem bf16RoundHalfUp_nan_high (x : Word)
    (hE : ((x >>> 23) &&& 0xFF) = 0xFF)
    (hM : ((x >>> 16) &&& 0x7F) ≠ 0)
    (hNoCarry : (x &&& 0x7FFFFF) < (0x7F8000 : Word)) :
    ((bf16RoundHalfUp x >>> 7) &&& 0xFF) = 0xFF ∧
    (bf16RoundHalfUp x &&& 0x7F) ≠ 0 := by
  unfold bf16RoundHalfUp
  bv_decide

end IntelGpu
