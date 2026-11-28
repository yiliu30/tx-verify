-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaBf16Rne

@[expose] public section

/-!
# Round-half-up BF16 conversion (the FMHA P path)

The FMHA prefill P conversion does **not** use ties-to-even. The dump adds
`0x8000:uw` to the FP32 dword (`add r38.0<1>:ud r37.0<1;1,0>:ud 0x8000:uw`)
and then takes the high 16-bit halves with a strided `:uw` move
(`mov r22.0<1>:uw r38.1<2;1,0>:uw`). That is `(w + 0x8000) >>> 16`, i.e.
round-half-up, which differs from `bf16Round` at exact ties.

This module models the half-up conversion and records the tie difference.
-/

namespace IntelGpu

/-- Round-half-up FP32 -> BF16: add half an ulp, then keep the high half. -/
def bf16RoundHalfUp (w : Word) : Bf16 := ((w + 0x8000) >>> 16).truncate 16

/-- The half-up result in the packed high-half layout. -/
def bf16RoundHalfUpWord (w : Word) : Word :=
  (bf16RoundHalfUp w).zeroExtend 32 <<< 16

/-- A tie rounds up, unlike RNE. -/
theorem bf16RoundHalfUp_tie_up : bf16RoundHalfUp 0x3F808000 = 0x3F81 := by decide

/-- The RNE model keeps the tie down. -/
theorem bf16Round_tie_down_same_tie : bf16Round 0x3F808000 = 0x3F80 := by decide

/-- The two conversions differ exactly at a tie. -/
theorem bf16RoundHalfUp_ne_rne_tie :
    bf16RoundHalfUpWord 0x3F808000 ≠ bf16RoundWord 0x3F808000 := by
  decide

/-- Above half rounds up. -/
theorem bf16RoundHalfUp_above_half : bf16RoundHalfUp 0x3F80C000 = 0x3F81 := by decide

/-- Below half rounds down. -/
theorem bf16RoundHalfUp_below_half : bf16RoundHalfUp 0x3F807FFF = 0x3F80 := by decide

/-- Half-up also only truncates or adds one ulp. -/
theorem bf16RoundHalfUpWord_trunc_or_succ (w : Word) :
    bf16RoundHalfUpWord w = (w &&& 0xFFFF0000) ∨
      bf16RoundHalfUpWord w = (w &&& 0xFFFF0000) + 0x10000 := by
  unfold bf16RoundHalfUpWord bf16RoundHalfUp
  bv_decide

end IntelGpu
