# FP32 scalar ALU model: implementation plan

Stage 394 corrected the scope: the `TlaAlu` `.mul`/`.mad` value laws are
word-level algebraic identities. This note scopes the FP32 model needed to
upgrade them to hardware semantics.

## Required semantics

The LSE log2 polynomial and the epilogue normalization use `:f` operations:

- `mul (16|M0) dst src1 src2` (PCs 1777-1880, epilogue normalization);
- `mad (16|M0) dst src1 src2 src3` (PCs 1961-1972, log2 polynomial);
- `add`/`mov`/`sel` for the exponent and mask handling.

A faithful model needs:

1. `decodeF32 : Word → F32Class` with finite-normal fields (sign, exponent,
   ​23-bit fraction), subnormal, zero, infinity and NaN classes.
2. An exact integer product/sum over the decoded significands and exponents.
3. Round-to-nearest-even to 24 significand bits, with exponent renormalization;
   the existing `Fp32Rounding.roundEven` and `f32Quantum` are candidates for
   the final grid step but operate on `Int` values, not encoded words.
4. Overflow, underflow/FTZ, signed-zero, NaN and infinity rules matching the
   IGC/oneAPI scalar `:f` behavior (the run uses FTZ/DAZ settings captured in
   the numeric epilogue stages).
5. A `Fp32AluModel` contract, mirroring `MufuModel`: bit functions plus a
   rational reference and per-op error bounds, so downstream theorems carry
   the model as a parameter.

## What already exists

- `Intel/Fp32Rounding.lean`: `f32Quantum`, `f32Round` (round-even on the
  magnitude-relative integer grid) and small/large examples.
- `Intel/IeeeFp16Add.lean`, `IeeeFp16Fma.lean`: the FP16 IEEE add/FMA
  developments, which are the style/technique template.
- `Intel/FmhaHalfUlp*.lean`: FP32 significand/rounding lemmas used by the
  BF16 conversion.
- `Intel/TlaMath.lean`: the `MufuModel` contract pattern to mirror.

## Upgrade path

1. `Intel/Fp32Decode.lean`: decode/encode and roundtrip laws for finite
   normals; bit-field lemmas (`exp = w >>> 23 & 0xFF`, `frac = w & 0x7FFFFF`).
2. `Intel/Fp32Mul.lean`: exact product, round-even, normal-result correctness;
   then the `mul` value law under the model.
3. `Intel/Fp32Mad.lean`: fused multiply-add with a single rounding.
4. `Intel/Fp32AluModel.lean`: the contract structure and the bridge from
   `TlaMath`/`TlaAlu` float instructions.
5. Re-state the epilogue normalization, LSE combination and log2 Horner value
   laws in terms of the model; keep the word-level laws as structural lemmas.

## Acceptance

- `Fp32Mul` proves round-to-nearest-even for a representative normal grid and
  the FP16-style edge cases (tie, carry, subnormal boundary).
- The upgraded value laws carry the `Fp32AluModel` parameter in their
  statements, like every `MufuModel` consumer.
- The word-level structural theorems stay available and are referenced by the
  new model theorems.
