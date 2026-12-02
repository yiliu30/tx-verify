# FP32 model status

Status of the scalar FP32 model that feeds the SYCL-TLA FMHA
verification. Every theorem named here is kernel-checked and covered by
`Tools/check_axioms.py --all` (no native-certificate theorems).

## Proved

- **Decode/encode**: `Intel/Fp32Decode.lean`, `Intel/Fp32Encode.lean` --
  the five IEEE classes, field accessors and bounds, and the encoder
  roundtrips (`f32Exp_encodeF32Normal`, `f32Frac_encodeF32Normal`,
  `f32Sign_encodeF32Normal`).
- **Multiply core**: `Intel/Fp32MulBase.lean`, `Intel/Fp32MulRound.lean`,
  `Intel/Fp32MulResult.lean` -- the 24-bit significand product, the
  normalization shift, `roundEvenNat` grid rounding, and the encoded
  normal result (`f32Value_fp32Mul`).
- **Value bounds**: `Intel/Fp32ValueError.lean`,
  `Intel/Fp32SignedValue.lean` -- the two-sided integer bound, the
  rational half-ulp bound (`f32Value_fp32Mul_halfUlp`), and its signed
  form (`f32SignedValue_fp32Mul_halfUlp`).
- **Add and FMA**: `Intel/Fp32Add.lean`, `Intel/Fp32Fma.lean`,
  `Intel/Fp32AluConcrete.lean` -- finite-normal add and fused
  multiply-add with one `roundEvenNat` and half-ulp bounds, and the
  concrete `fp32AluModel`.
- **Classes and flags**: `Intel/Fp32MulClass.lean` (class dispatch and the
  invalid flag `fp32MulClassInvalid`), `Intel/Fp32MulOverflow.lean`
  (overflow to infinity), `Intel/Fp32MulFlags.lean` (normal inexact
  flag `fp32MulInexact`), `Intel/Fp32SubnormalFlags.lean` (subnormal
  inexact and underflow predicates).
- **Subnormal results**: `Intel/Fp32Subnormal.lean`,
  `Intel/Fp32SubnormalRound.lean`, `Intel/Fp32SubnormalBounds.lean`,
  `Intel/Fp32SubnormalHalf.lean`, `Intel/Fp32SubnormalMul.lean`,
  `Intel/Fp32SubnormalValue.lean` -- the subnormal value, the
  variable-shift RNE core, exactness/bracketing, the half-quantum
  error, the grid result model, and the `2^-150` value bound with the
  exact `2^-64 * 2^-64 = 2^-128` regression.
- **FTZ and DAZ**: `Intel/Fp32Flush.lean`, `Intel/Fp32DAZ.lean`,
  `Intel/Fp32SubnormalFTZ.lean` -- the idempotent flush layer, its
  class-multiply composition, and the flushed multiply result.
- **Mixed and sub-subnormal products**: `Intel/Fp32SubnormalMixed.lean`,
  `Intel/Fp32SubnormalMixedValue.lean`, `Intel/Fp32SubnormalMixedHalf.lean`,
  `Intel/Fp32SubnormalSub.lean` -- subnormal-times-normal and
  subnormal-times-subnormal grid models and `2^-150` value bounds.
  This closes the subnormal product family.
- **Class value**: `Intel/Fp32ClassValue.lean` -- normal/subnormal
  readings and zero readings for zeros, infinities and NaNs.
- **Accumulation and composition**: `Intel/RatAbs.lean`,
  `Intel/Fp32SumError.lean`, `Intel/Fp32Dot.lean`,
  `Intel/Fp32WeightedSum.lean`, `Intel/Fp32SignedSum.lean` -- the
  triangle inequality and product-of-approximations lemma, the rational
  sum error accumulation, the QK dot-product bound, the weighted-sum
  bridge, and its signed PV variant. `Intel/ScAcc.lean` and
  `Intel/ScAccError.lean` add the rolling accumulator's closed form and
  its error-bounded machine version (`scaledAcc_closed`,
  `runSteps_error_closed`).
- **Softmax**: `Intel/Fp32Softmax.lean`, `Intel/Fp32ScoreExp.lean` --
  the MUFU weight and row budgets under the `MufuModel` contract, and
  the score-to-exp propagation.
- **FMHA assembly**: `Intel/Fp32RowOutput.lean`, `Intel/Fp32QKRow.lean`,
  `Intel/Fp32PVTotal.lean`, `Intel/Fp32PVRow.lean`, `Intel/Fp32PV.lean`
  -- the end-to-end row output bound, the concrete QK-fed variant, and
  the PV term and row bounds with FTZ weights.

## Trusted base

The audit admits `Classical.choice` only (see `Tools/check_axioms.py`;
the report lists zero native-certificate theorems). The following are
documented modeling assumptions, supplied as hypotheses rather than
axioms:

- `MufuModel.Spec`: the hardware MUFU contract (absolute error budgets
  for `exp`, `inv` and `log`, plus monotonicity).
- `ExpLip m L`: an explicit Lipschitz constant for the exp reference,
  chosen by the caller to match the measured IGC implementation.
- `f32ClassValue` reads zeros, infinities and NaNs as zero in the
  signed value domain (`-0 = 0`).

## Remaining

- **Hardware conformance reference run**: needs an Intel GPU node with
  the SYCL-TLA FMHA binary and a working Level Zero stack. The B200
  node has no Intel tooling, and the current host lacks
  `libze_loader.so.1`, so the numeric comparison is pending.
- **Concrete MUFU budgets**: `L` and the numeric error budgets for the
  actual IGC `exp`/`inv` implementation still need to be measured and
  plugged into `ExpLip`/`MufuModel`.
- **Epilogue gluing**: the reciprocal scaling is glued to the PV row
  bound (`Intel/Fp32EpilogueGlue.lean`, `pvRow_epilogue_error`). The
  128-multiplication normalization chain now carries per-lane half-ulp
  bounds end to end (`fmhaNormAllRun_error`, `Intel/FmhaEpilogueFirstWindowError.lean`);
  gluing that chain to the row-level value bounds and the store remains
  future work.
