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

## Status (stage 438)

Done:

- `Intel/Fp32Decode.lean`: five IEEE classes, field accessors and bounds.
- `Intel/Fp32MulBase.lean`: 24-bit significand, exact product bounds and the
  normalization shift.
- `Intel/Fp32MulRound.lean`: grid rounding (`roundEvenNat`), half-quantum
  error, exactness on multiples, significand range.
- `Intel/Fp32Encode.lean`: normal encoder and the three-field roundtrip.
- `Intel/Fp32MulResult.lean`: sign/carry/final-significand composition and
  the `fp32Mul` decode theorem.
- `Intel/Fp32ValueAlg.lean`: the scaled-value bridge
  (`f32Value = f32Scaled / 2^150`) and exact rational checks for 1.0x2.0,
  1.5x2.0, 3.0x3.0 and -1.0x2.0.
- `Intel/Fp32ValueError.lean`: the exponent factorization, the two-sided
  integer-scaled bound, the rational error bound and the half-ulp statement
  `f32Value_fp32Mul_halfUlp`.
- `Intel/Fp32SignedValue.lean`: the signed value domain and the signed
  half-ulp product bound.
- `Intel/Fp32AluModel.lean`: the multiply/add/mad contracts and the float
  ALU step; `fp32MulModel` instantiates the multiply contract.
- `Intel/FmhaEpilogueFloat.lean`/`Intel/FmhaLseFloat.lean`: PC 1777 and
  PC 1975 value laws carrying the `Fp32AluModel` error budgets.
- `Intel/Fp32Add.lean`: finite-normal FP32 addition with exact alignment,
  `Nat.log2` binade selection, one `roundEvenNat` and the half-ulp bound.
- `Intel/Fp32Fma.lean`: finite-normal fused multiply-add with one
  `roundEvenNat`, encoded normal result and the half-ulp bound.
- `Intel/Fp32AluConcrete.lean`: the concrete `fp32AluModel` (mul/add/FMA)
  and concrete PC 1777/PC 1975 value laws.
- `Intel/FmhaSumFloat.lean`: PC 1773 softmax denominator add with the
  concrete `f32AddNormal` budget.
- `Intel/FmhaEpilogueAllFloat.lean`: the 76-entry normalization table and
  the generic concrete `fp32Mul` lane value theorem.
- `Intel/FmhaLseFloat.lean`: LSE `inv`/`log` MUFU budgets, mantissa/exponent
  extraction and the PC 1972 concrete `mad`.
- `Intel/FmhaLseFloat.lean` also composes PC 1975-1979: the concrete `mad`
  word, the move and the store, ending in `fmaResultWord`.
- `Intel/FmhaLseHornerFloat.lean`: the seven-step Horner fold through the
  concrete model, with the per-step half-ulp budget and `hornerEvalConcrete`.
- `Intel/FmhaLseHornerError.lean`: the affine rational fold, the summed
  `hornerErrBound`, and the accumulated chain-error theorem.
- `Intel/FmhaLseLogPath.lean`: the seven software-log2 float sites with
  concrete mul/add/FMA half-ulp laws; `parseTlaSrc` now gives hex immediates
  precedence over register shorthand.
- `Intel/FmhaLseControl.lean`: the 1941-1944 software-path decision, the
  subnormal compare/select sites, the integer bias adds and the self move.
- `Intel/FmhaLseSelectChain.lean`: PC 1950 and the 1950-1953 exponent select
  chain.
- `Intel/FmhaLseChain.lean`: the `LseOp` runner and the state-threaded
  1950-1972 software-log2 chain, with integer vs FP32 add distinguished.
- `Intel/FmhaLseOutputChain.lean`: PC 1975/1977/1979 composition and the
  stored-tile half-ulp bound.
- `Intel/FmhaLseFullChain.lean`: the full PC 1940-1979 software-log2 LSE
  chain, including the `inv` MUFU budget, branch, selects and store.
- `Intel/FmhaLseInvBranch.lean`: the model-aware `LseOpM` runner and the
  PC 1940-1944 inv/branch prefix.
- `Intel/FmhaLseRunCompose.lean`: the model-aware runner bridge, append law
  and 1950-1953 prefix composition.
- `Intel/FmhaLseFullRun.lean`: the branch+prefix+tail and ALU+tail
  composition laws.
- `Intel/FmhaLseFullRunChain.lean`: the single-run composition over an
  abstract full op list.
- `Intel/FmhaOStoreWindow.lean`: the generic `rBASE:8` store FP32 value
  bound with source/reciprocal index functions.
- `Intel/FmhaOStoreCoverage.lean`: the exact O-store normalization coverage
  census (76 rows covered, 52-row gap).
- `Intel/FmhaEpilogueNormAll.lean`: the complete 128-mul table (PCs
  1777-1965), full 16-window coverage and zero missing rows.
- `Intel/FmhaEpilogueNormAllValue.lean`: parse and concrete FP32 value laws
  for every one of the 128 normalization muls.
- `Intel/FmhaEpilogueNormOrder.lean`: destination uniqueness/range and the
  read-before-write ordering of the 128 muls.
- `Intel/FmhaEpilogueNormOps.lean`: the 128-entry ALU execution list and
  its strictly increasing, distinct PC order.
- `Intel/FmhaEpilogueFirstWindow.lean`: the eight-mul `r218:8` window run
  end to end, all 16 lanes.
- `Intel/FmhaEpilogueSecondWindow.lean`: the eight-mul `r210:8` window run
  end to end, anchored to the second table slice.
- `Intel/FmhaEpilogueRemainingWindows.lean`: windows 3-16 (PCs 1796-1953),
  eight muls each, anchored to their table slices.
- `Intel/FmhaEpilogueFullRun.lean`: the full 128-mul `fmhaNormMulOps` run
  from any state, with `writeTlaMasked` frame/value lemmas and an induction
  carrying a frame condition.
- `Intel/FmhaEpilogueStoreWindow.lean`: each window run followed by its
  `rBASE:8` O-store, with a lane-aware store bound and 16 window theorems.
- `Intel/FmhaOStorePcs.lean`: the 16 store PCs, their parsed instructions,
  and the window-order correspondence with the normalization windows.
- `Intel/FmhaEpilogueCensus.lean`: the full PC 1777-1964 census (128 muls,
  16 stores, 42 housekeeping ops, 2 labels) and the data-register
  disjointness of the housekeeping destinations.
- `Intel/Fp32MulClass.lean`: NaN/inf/zero class dispatch around `fp32Mul`,
  with agreement on normal operands.
- `Intel/FmhaEpilogueFrames.lean`: ALU register-write frames, send/label/
  sync machine frames, and the PC 1959 EOT send classification.
- `Intel/FmhaEpilogueStep.lean`: the float-aware epilogue step and its
  mul/store/housekeeping PC bridges.
- `Intel/FmhaEpilogueRun.lean`: the PC-list runner, its append law, and
  the store-state preservation for all sixteen store PCs.
- `Intel/FmhaEpilogueMulRun.lean`: the mul-PC program-order run equals the
  model run, with the register value law on the actual PCs.
- `Intel/FmhaEpilogueSafe.lean`: the housekeeping data-register frame and
  the decide-checked census over the 44 housekeeping PCs.
- `Intel/FmhaEpilogueOrder.lean`: the protected-register housekeeping
  frame and the table-order facts for the program-order invariant.
- `Intel/FmhaEpilogueStoreAsm.lean`: all sixteen window store bounds at
  the parsed store instructions, through `loadStoreStep`.
- `Intel/FmhaEpilogueWindowRun.lean`: per-instruction window frames and the
  `runPcs_frame` list induction.
- `Intel/FmhaEpilogueOrderStore.lean`: the first program-order store
  theorem (muls 1777-1786, store 1787).
- `Intel/FmhaEpilogueOrderAll.lean`: all sixteen window stores in their
  actual program order, housekeeping and interleaved muls framed away.
- `Intel/Fp32MulClassFlag.lean`: the invalid-operation predicate of the
  class multiply and its soundness.
- `Intel/FmhaEpilogueFullRange.lean`: every window store from the full
  store-erased epilogue prefix.
- `Intel/Fp32MulOverflow.lean`: finite-product overflow to infinity and
  its agreement laws.
- `Intel/FmhaEpilogueStateOnly.lean`: the state-only step flag and the
  per-class state extraction lemmas.
- `Intel/FmhaEpilogueStateCongr.lean`: state congruence of state-only
  steps and PC lists.
- `Intel/FmhaEpilogueErase.lean`: store erasure preserves the run state.
- `Intel/FmhaEpiloguePieces.lean`: piece-level state-only censuses and the
  flatten lemma.
- `Intel/FmhaEpilogueInsert.lean`: insertion/filter machinery and the
  piece not-store censuses.
- `Intel/FmhaEpilogueTruePrefix.lean`: every window store from the literal
  PC range prefix, earlier stores included.
- `Intel/TlaAluTotal.lean`: totality of the integer and float ALU opcode
  tables.
- `Intel/TlaAluStepTotal.lean`: totality of the state-threaded ALU steps.
- `Intel/FmhaEpilogueStepTotal.lean`: per-class totality of the epilogue
  step.
- `Intel/FmhaEpilogueRangeTotal.lean`: the per-PC total predicate and
  range-level run totality.
- `Intel/FmhaEpilogueRunExists.lean`: every true prefix executes from any
  machine.
- `Intel/Fp32Subnormal.lean`: the subnormal value function and an exact
  subnormal product example.
- `Intel/Fp32SubnormalRound.lean`: variable-shift round-to-nearest-even.
- `Intel/Fp32SubnormalBounds.lean`: exactness and bracketing of the
  subnormal rounding.
- `Intel/Fp32SubnormalHalf.lean`: the half-quantum error of the subnormal
  rounding.
- `Intel/Fp32SubnormalMul.lean`: the subnormal multiply result on the
  `2^-149` grid, with the scaled half-unit bound.
- `Intel/Fp32SubnormalValue.lean`: the subnormal half-ulp value bound and
  the exact `2^-64 * 2^-64 = 2^-128` regression check.
- `Intel/Fp32Flush.lean`: the FTZ flush layer for subnormal words.
- `Intel/Fp32SubnormalFlags.lean`: the inexact and underflow predicates of
  the subnormal multiply, with the exact-result zero-error law.
- `Intel/Fp32DAZ.lean`: DAZ operand composition over the class multiply.
- `Intel/Fp32SubnormalFTZ.lean`: the FTZ-flushed subnormal multiply
  result.
- `Intel/Fp32SumError.lean`: rational sum error accumulation for the QK
  and PV dot products.
- `Intel/Fp32Dot.lean`: the QK-style dot-product half-ulp bound.
- `Intel/Fp32ClassValue.lean`: the class-aware value with zero readings
  for zeros, infinities and NaNs.
- `Intel/Fp32PV.lean`: the PV dot-product bound with FTZ weights.
- `Intel/RatAbs.lean`: rational triangle inequality and the
  product-of-approximations error lemma.
- `Intel/Fp32Softmax.lean`: the softmax normalization weight and row
  bounds under the MUFU contract.
- `Intel/Fp32WeightedSum.lean`: the weighted-sum error composition.
- `Intel/Fp32ScoreExp.lean`: score-to-exp error propagation under an
  explicit Lipschitz contract.
- `Intel/Fp32RowOutput.lean`: the end-to-end attention row output bound.
- `Intel/Fp32QKRow.lean`: the QK-fed attention row bound.
- `Intel/Fp32SignedSum.lean`: the signed weighted-sum error for PV.
- `Intel/Fp32PVTotal.lean`: the end-to-end PV term bound.
- `Intel/Fp32PVRow.lean`: the end-to-end PV row bound.
- `Intel/Fp32SubnormalMixed.lean`: the mixed subnormal-times-normal
  product.
- `Intel/Fp32SubnormalMixedValue.lean`: the mixed product value scaling
  identities.
- `Intel/Fp32SubnormalMixedHalf.lean`: the mixed product half-ulp value
  bound.
- `Intel/Fp32MulFlags.lean`: the normal multiply inexact flag and the
  overflow value reading.
- `Intel/Fp32SubnormalSub.lean`: the subnormal-times-subnormal product.
- `Intel/Fp32SubnormalSub.lean` also carries the `2^299` value scaling
  identities and the sub-subnormal half-ulp value bound.
- `Intel/FP32_MODEL_STATUS.md`: the FP32 model status report.
- `Intel/Fp32EpilogueGlue.lean`: the epilogue reciprocal glued to the
  PV row bound.
- `Intel/Fp32DpasPhase.lean`: the DPAS phase runner, frame, and
  accumulator census.
- `Intel/Fp32DpasSum.lean`: the FMHA DPAS slab-value chain.
- `Intel/Fp32DpasSum.lean` also bridges the phase runner to
  `fmhaAtomRun` and exposes the general above-or-below chain.
- `Intel/Fp32DpasPhaseSum.lean`: the phase-interleaved multi-block
  chain and the QK^T separation censuses.
- `Intel/Fp32DpasPhaseSum.lean` also instantiates the chain on the QK^T
  phase (all four blocks).
- `Intel/Fp32DpasPhaseSum.lean` also instantiates the chain on the PV
  phase (all sixteen blocks).
- `Intel/Fp32DpasPhaseSum.lean` also records the schedule-gap censuses
  between the QK^T and PV phases.
- `Intel/FMHA_PREFILL_STATUS.md`: the FMHA prefill verification status
  report.
- `Intel/Fp32ExpFootprint.lean`: the exp block's destination-register
  footprint and its coverage of the `r42` block.
- `Intel/Fp32ExpFootprint.lean` also records the eight PV atoms that read
  the `r14` exp-chain destination.
- `Intel/Fp32ExpFootprint.lean` also checks the four recorded chain moves
  against the prefill repack list.
- `Intel/FmhaEpilogueFirstWindowError.lean`: the first epilogue window's
  per-lane value error.
- `Intel/FmhaEpilogueFirstWindowError.lean` also covers the second
  epilogue window and the remaining fourteen windows (3-16), completing
  all 16 windows and 128 muls with per-lane half-ulp bounds, and lifts
  the bound to the full `fmhaNormMulOps` run.
- `Intel/FmhaPvInterleave.lean`: the PV interleaving census — stable P
  window, six V-tile reloads, no other operand writes between atoms.
- `Intel/FmhaQkInterleave.lean`: the QK interleaving census — recorded
  Q/K reloads, DPAS-only accumulators and stable high operands.
- `Intel/FmhaTransition.lean`: the QK-to-PV transition census — exact
  P-window writes and the repack final-write law.
- `Intel/FmhaPvProvenance.lean`: the P window's source provenance — 26
  source registers, all written in the transition, last writers recorded.
- `Intel/FmhaPvRescale.lean`: the PV rescale table — 96 in-place `r7`
  scales over `r106..r201`, one per register.
- `Intel/FmhaPvRescaleRun.lean`: the PV rescale run — all 96 scales
  execute with the value law and frame.
- `Intel/FmhaExpBlock.lean`: the exp block's operand index — 33 entries,
  the eleven P-window exps and the value law.
- `Intel/FmhaHalfUpBlock.lean`: the half-up add block — 32 adds, the
  dataflow edges and the value/rounding laws.
- `Intel/FmhaSelBlock.lean`: the masked-score select block — 63 sels, the
  fifteen P-window entries and the value law.
- `Intel/FmhaPChain.lean`: the P value chain — exp, half-up and move
  composed, with the recorded `r41 -> r29 -> r30 -> r14` instance.
- `Intel/FmhaPChains.lean`: the sixteen recorded P chains, in program
  order, covering the P window `r14..r29`.
- `Intel/FmhaLayout.lean`: the window views of the two 16-lane encodings —
  lane laws and frames, with the reconciliation tracked as an issue.
- `Intel/FmhaLayoutWindow.lean`: the split-convention run of the first
  epilogue window; the stored tile is the scaled low halves.
- `Intel/FmhaLayoutWindows.lean`: the general split-window law covering
  all sixteen epilogue windows.
- `Intel/FmhaLayoutFlat.lean`: the flat end of the bridge — flat and
  split steps agree on the stored low half; split scale corrected to
  `r4.j`.
- `Intel/FmhaScaledPv.lean`: the PV slabs survive the interleaved
  rescales; block slab sums are the pre-run sums.
- `Intel/ScAcc.lean`: the scaled-accumulation closed form and its append
  laws.
- `Intel/ScAccError.lean`: the error-bounded rolling accumulator — the
  per-step law and the closed-form error budget.
- `Intel/FmhaLayoutView.lean`: the flat view of the split encoding —
  lane laws coincide across the two encodings.
- `Intel/FmhaVReload.lean`: the remaining five V-tile reloads bridged to
  the BF16 B reads.
- `Intel/FmhaBlockSums.lean`: the per-block slab counts and the PV
  two-slab value law.
- `Intel/FmhaBlockPcs.lean`: the per-block atom PCs and the QK
  eight-slab value law.
- `Intel/FmhaPChainView.lean`: the P chain in the flat view — moved
  words are the high halves of the flat lanes.
- `Intel/FmhaPChainsFull.lean`: the sixteen chains with their registers
  and the per-chain flat value law.
- `Intel/FmhaLoadWindowGen.lean`: count-generic load windows and the QK
  reload instances.
- `Intel/FmhaQkTile.lean`: the QK A-window tiling — four loads fill the
  base-10 tile with the offset lanes.
- `Intel/FmhaQkB10Tile.lean`: the B-window tiling for the base-10 tile
  (interior and boundary loads).
- `Intel/FmhaQkB22Tile.lean`: the base-22 B tiling and the recorded
  base-30 boundary gap.
- `Intel/FmhaQkB30Tile.lean`: the base-30 tile for the eight-deep read.
- `Intel/FmhaPvRescaleCover.lean`: per-register rescale coverage and the
  framed low blocks.
- `Intel/FmhaPvBlock106.lean`: the block-106 schedule instance of the
  rolling-error law.

Remaining:

- Subnormal operands and results, the flag/trap classes, the end-to-end
  composition and a bit-level FMA.

## Acceptance

- `Fp32Mul` proves round-to-nearest-even for a representative normal grid and
  the FP16-style edge cases (tie, carry, subnormal boundary).
- The upgraded value laws carry the `Fp32AluModel` parameter in their
  statements, like every `MufuModel` consumer.
- The word-level structural theorems stay available and are referenced by the
  new model theorems.
