# Hardware conformance: the SYCL-TLA BF16 FMHA prefill

This note records the hardware evidence for the SYCL-TLA FMHA prefill kernel
whose assembly is imported in `Intel/Examples/RealFmhaPrefill.lean`
(1946 instructions, 1965 statements, sha256 provenance in that file).

## Kernel and run

- kernel: `XeFMHAFwdKernel` (SYCL-TLA flash attention), BF16 inputs with FP32
  accumulator, `head_size_qk = head_size_vo = 128`, batch 1, one Q/KV head;
- build: oneAPI 2026.1, IGC shader dump enabled with the standard dump
  environment (`IGC_ShaderDumpEnable=1`, `NEO_CACHE_PERSISTENT=0`,
  `NEOReadDebugKeys=1`, `RebuildPrecompiledKernels=1`);
- shape: `seq_len_qo = seq_len_kv = 256`, non-causal, one iteration;
- the LSE variant was used for the verification run.

## Result

- full output vs the device reference: **Passed**;
- LSE vs a host log-sum-exp reference: **max abs error `1.5e-05`**
  (tolerance-based, not bit-exact).

The plain prefill runner's built-in `--verify=1` is broken on this host: the
kernel returns `kErrorInternal` and the reference buffer stays zero. The LSE
runner is the pinned harness until that is fixed upstream.

## Relation to the Lean model

### B70 dump identity

The imported assembly hash was reproduced on the B70 host:

- sha256: `f8e2995a0b7379c3d283dae912beeee5344ec783e7462e7b7dbd69f5fae686db`;
- `instCount 1946`, platform `XE2`, `numGRF=256`, `numAcc=8`, `numSWSB=32`;
- kernel metadata: `FMHAProblemShape<false>` (non-varlen),
  `XeFHMAIndividualTileScheduler<false,false>` (Individual scheduler);
- compiler git hash `fc5261be1d4354bbea1715cef13e301bd9cb7d76`;
- options include `-emitCrossThreadOffR0Reloc`, `-TotalGRFNum 256`,
  `-GRFBumpUpNumber 2`, `-enableHalfLSC`, `-partialInt64`.

The dump declares `%group_id_x` at `r0.1`, `%group_id_y` at `r0.6` and
`%group_id_z` at `r0.7`; the `(16|M0) mov r6.0 r0.0` copy exposes those
values through `r6.*`. This identifies the dumped scheduler as the
Individual path, not the persistent path.

`Intel/FmhaIndividualLaunchBridge` records the matching zero-start launch
contract (`blk_k0 = 0`) and its loop consequences.

### Individual-path input table

The same dump's `.asm` input table binds the loop-entry sources:

```text
V0046  :d  0x4  r2+0x18  inline+0x18
V0047  :d  0x4  r2+0x1C  inline+0x1C
V0048  :d  0x4  r3       cti+0x20
```

The VISA IR shows these are `const_reg_dword4`, `const_reg_dword5` and
`const_reg_dword6`: `FMHAProblemShape::seq_len_kv` (byval offset 16),
`seq_len_kv_cache` (offset 20) and `head_size_qk` (offset 24). PC 156 adds the
first two into the KV-loop bound. PC 100's `r1.10 = r3.0 << 1` is the 2-byte
LSC block-descriptor width, not the loop counter.

The counter is the cache-tile clamp at PC 477/482/487/492:

```text
%qot = ashr(seq_len_kv_cache + 31, 5)
%96  = smax(%qot, 0)
%97  = %96 - %qot
```

`Intel/FmhaLaunchEntry` models this sequence, including the fused
compare-select `sel (ge)f0.0` semantics, and derives
`FmhaIndividualLoopBridge`; the zero-cache specialization recovers the
zero-start prefill bridge.

The zero cache-relative start also selects the straight-line path: PC 496's
`(gt)f0.1` comparison clears the flag and PC 503's `(W&~f0.1) jmpi _0_030`
jumps to PC 577, skipping the payload-offset update block at `_0_031`
(PC 504). `Intel/FmhaEntryBranch` proves the branch is taken under the
`FmhaIndividualLoopBridge` zero-start invariant.

The Q-tile guard at PC 42/43/44 is the standard scheduler bound: for a valid
coordinate `qBlock < ceil(seq_len_qo / 256)`, so `qBlock * 256 < seq_len_qo`,
the comparison sets `f1.1` and the `_0_025` jump is not taken. The body
label `_0_026` is PC 45; the skip target `_0_025` is PC 1957.
`Intel/FmhaQGuard` proves the comparison and the fall-through.

For the one-head conformance launch, PC 20's `(eq)f2.0` comparison sees
`num_heads_q = 1`, so the PC 29 `(W&~f2.0)` FastDivmod jump is not taken.
PCs 24/26 write `r1.14 = ~blockY + gridY`, PCs 27/28 and the PC 31 `mov`
preserve it, and PC 32 reaches `_0_024` (PC 41). `Intel/FmhaQBlock` proves
this path and composes it with the Q guard.

The pre-loop guard at PC 580/583/588 recomputes `seq_kv >> 5`, compares the
zero-start counter with it, and jumps to `_0_032` (PC 773) when the loop is
non-empty. `Intel/FmhaPreLoop` proves the comparison and the taken jump.

The loop prologue also clears the accumulator: 144 `mov (16|M0) rX.0 = 0`
statements in PC 773-959 target `r4` and the full `r74`-`r201` fragment.
`Intel/FmhaZeroFill` records the census and proves the 16-lane zero-move
value law. `Intel/FmhaZeroFillRun` runs the 187-statement straight-line
prologue and checks all 128 accumulator registers are zero in every lane.

The mask select at PC 1169/1170 compares the mask coordinate and writes the
score or `0xFF800000`; `Intel/FmhaMask` proves both outcomes under the
outer-predicate `sel` semantics.

The mask is then broadcast to the 32 score registers `r42`-`r73` by
`sel (lt)f0.0 rX rX acc0.0` (PC 1171-1202); the fused `lt` select is the
minimum. `Intel/FmhaMaskApply` proves both branches and the write.

The max tree starts with 16 pair maxima (PC 1204-1236) and ends at
PC 1266 `max(r7, r4)`; PC 1268 updates the running max with
`max(r251, acc0)`. `Intel/FmhaRowMax` proves the max-select laws and both
writes.

The sum tree ends at PC 1773 with `r4 = r7 + r4`; PC 1774 takes the
reciprocal with `math.inv`. `Intel/FmhaSumInv` proves the final add and the
`MufuModel.invFun` write.

The epilogue then scales the O fragments by the reciprocal: 76 `mul`
statements in PC 1777-1880 target `r7`-`r58` and `r202`-`r225`.
`Intel/FmhaEpilogueNorm` proves a representative lane and records the
census.

The normalized output is written by 16 plain block stores (PC 1787 onward),
starting with `[r1:1], r218:8`. `Intel/FmhaOStore` proves the `r218:8`
window lane value and records the store census.

The first eight muls write `r218+k = r74+k * r4+k`; composing them with the
`r218:8` store shows the stored lane is the normalized accumulator element
(`Intel/FmhaOStoreValue`).

The same window law is generic over the base register:
`Intel/FmhaOStoreAll` proves `storeWindow_readTileC` and
`storeWindow_norm_value` for every `rBASE:8` store.

The LSE kernel's 16 `math.log` instructions start at PC 1946; PC 1946 is
`math.log r2.4 = log(r2.2)`. `Intel/FmhaLseLog` proves the `MufuModel.logFun`
value law and records the lookup.

The final LSE store is PC 2683, `store.ugm.d32.a64 [r4:2], r3:1`.
`Intel/FmhaLseStore` proves the eight-lane `r3` window value law.

The LSE log subroutine starts at PC 1940 with `math.inv r2.2 = inv(r4.0)`;
`Intel/FmhaLseInv` proves the `MufuModel.invFun` value law.

The log result is combined at PC 1975 (`r7.0 * r2.4 + r1.2`), moved to
`r5`, and stored at PC 1979; `Intel/FmhaLseMad` proves the three steps.

Positive finite inputs take the software log2 path (PC 1948-1972):
mantissa `and 0x7FFFFF` (PC 1955), exponent `asr 23` (PC 1957), and the
final polynomial `mad` (PC 1972). `Intel/FmhaLseLogPoly` anchors all three.

The coefficient steps at PCs 1962-1968 fold to a Horner polynomial with the
coefficients in `r1.12`-`r1.5`; `Intel/FmhaLseHorner` proves the fold.

The polynomial's numerical accuracy is an explicit `LseLog2Model` contract
(mirroring `MufuModel`) on the bit-level result over `[1, 2)`; the measured
LSE budget is the current evidence for the instantiated error.

The scalar `.mul`/`.mad` value laws above use the `TlaAlu` word-level model;
the hardware `:f` FP32 rounding is not modeled. An FP32 mul/add/mad rounding
model is the prerequisite for upgrading those laws to float semantics.

`Intel/Fp32Decode` now partitions the word into the five IEEE classes with
sign/exponent/fraction accessors, the first step of that model.

`Intel/Fp32MulBase` proves the exact 24-bit significand product lies in
`[2^46, 2^48)` and the normalization shift brings it to `[2^23, 2^25)`.

`Intel/Fp32MulRound` rounds the exact product to the significand grid with
ties-to-even: grid multiple, half-quantum error, and exact on multiples.

`fpMulRoundSig_range` closes the significand range: every product in
`[2^46, 2^48)` rounds to a significand in `[2^23, 2^24]`.

`Intel/Fp32Encode` packs normal values by adding disjoint sign/exponent/
fraction fields and proves the `toNat` formula and fraction roundtrip.

The encoder roundtrip is complete: sign (`f32Sign_encodeF32Normal`),
exponent (`f32Exp_encodeF32Normal`) and fraction all match.

`Intel/Fp32MulResult` composes the product sign (xor), the binade carry and
the renormalized final significand for the encoder.

`Intel/Fp32MulResult.fp32Mul` encodes the product and
`decodeF32_fp32Mul` proves it decodes to the sign, exponent and final
fraction for normal operands whose product exponent stays in range.

`Intel/FmhaSummary.fp32_model_summary` conjoins the completed FP32 multiply
phase; `Intel/FP32_ALU_PLAN.md` records the status and remaining FMA/model
work.

`Intel/Fp32Value` reads normal words as rationals and proves the encoder
and rounded product monomials, the base for the value-level error bound.

`fpMulRoundNat_error` gives the integer half-ulp bound, and the concrete
1.0 x 2.0 checks pin the encoded exponent, fraction and sign.

The 1.5 x 2.0 case (`f32OneHalf`) pins the fraction, exponent and
significand through the rounded product.

The 3.0 x 0.5 binade-crossing and -1.0 x 2.0 sign cases pin the exponent
and xor-sign paths.

The 3.0 x 3.0 regression exposed and fixed the missing 24-bit-shift
renormalization +1 in `fp32MulExp` (9.0 = exponent 130, fraction 2^20).

Stage 410 adds the value-level reading: `f32Value_eq_scaled_div` proves
`f32Value x = f32Scaled x / 2^150`, and `f32Value_of_scaled_eq` turns an
exact scaled identity into a rational value. The same products now check as
1.0 x 2.0 = 2, 1.5 x 2.0 = 3, 3.0 x 3.0 = 9, and -1.0 x 2.0 has magnitude 2.

Stage 411 closes the rounding loop: `fp32MulExp_add` factors the result
exponent, `f32Scaled300_fp32Mul_error` bounds the integer-scaled product by
`2^(E+149)`, and `f32Value_fp32Mul_halfUlp` restates the two-sided bound as
half an ulp in `f32Value`.

Stage 412 adds the signed reading `f32SignedValue`; the signed product is
within the same half-ulp bound, and `-1.0 x 2.0` reads `-2`.

Stage 413 adds the `Fp32AluModel` contract and a float ALU step. PC 1777
(normalization `mul`) and PC 1975 (LSE `mad`) now have value laws carrying
the model's `mulErr`/`madErr`; the concrete add/FMA models are still open.

Stage 414 adds finite-normal FP32 addition: exact alignment at `2^-300`,
`Nat.log2` binade selection, one `roundEvenNat`, and the signed half-ulp
bound `f32AddNormal_halfUlp`.

Stage 415 adds finite-normal FP32 FMA (`fmaResultWord`, `fmaResult_halfUlp`)
and instantiates the concrete `fp32AluModel` with `fp32Mul`, `f32AddNormal`
and `fmaResultWord`. PC 1777 and PC 1975 now have concrete half-ulp budgets.

Stage 416 puts the PC 1773 softmax denominator add under the same concrete
model with the `f32AddNormal` half-ulp budget.

Stage 417 covers all 76 epilogue normalization muls: the table matches the
parser-derived list, has 76 entries, and `fp32AluMul_lane_value` gives each
active lane the concrete `fp32Mul` half-ulp bound.

Stage 418 adds the LSE MUFU budgets (`lseInv_spec`, `lseLog_spec`), the
software log2 mantissa/exponent extraction, and the PC 1972 concrete `mad`.

Stage 419 composes PC 1975-1979: the concrete `mad` word, the move to `r5`
and the store, proving the stored lane is `fmaResultWord` under `f32FmaOk`.

Stage 420 runs the seven Horner steps through `fp32AluModel`, with the
per-step `fmaResultWord` half-ulp budget and the `hornerEvalConcrete` fold.

Stage 421 proves the accumulated error bound: the rational Horner fold is
affine in its accumulator, so the chain error is bounded by the summed
per-step half-ulps (`hornerErrBound`).

Stage 422 fixes hex-immediate precedence in `parseTlaSrc` and models the
seven software-log2 float sites (1951, 1958, 1960, 1961, 1969-1971) with
concrete mul/add/FMA half-ulp laws.

Stage 423 closes the software-log2 entry decision (PCs 1941-1944), the
subnormal compare/select sites (1949/1952/1953), the integer bias adds
(1954/1956) and the self move (1959).

Stage 424 adds PC 1950 and composes the 1950-1953 exponent select chain.

Stage 425 adds the `LseOp` runner and composes PC 1950 through PC 1972 as a
single state-threaded software-log2 chain; the integer bias adds use the
integer ALU step.

Stage 426 composes PC 1975-1979: the stored tile is the concrete
`fmaResultWord` of the software-log2 result and is within half an ulp.

Stage 427 composes the full PC 1940-1979 software-log2 LSE path: `inv` MUFU
budget, the positive-finite branch, selects, the state-threaded ALU result,
the final `mad` and the PC 1979 store.

Stage 428 adds the model-aware runner and proves the PC 1940-1944 inv/branch
prefix from the initial state.

Stage 429 adds the reusable model-aware runner bridge, append law and
1950-1953 prefix composition.

Stage 430 adds the generic branch+prefix+tail and ALU+tail composition laws
for the single-run 1940-1979 chain.

Stage 431 packages the branch, prefix, ALU and output ops into one runner
result over an abstract full op list.

Stage 432 generalizes the epilogue O-store value bound to any `rBASE:8`
window with an `fp32Mul` normalization.

Stage 433 records the exact normalization coverage: 76 of the 128 O-store
rows are covered, leaving a 52-row gap for the remaining windows.

Stage 434 closes the gap: the complete table is PCs 1777-1965 with 128
muls, one per O-store row, and all 16 windows are fully covered.

Stage 435 proves every table entry parses to its reconstructed `mul` and
carries the concrete `fp32Mul` half-ulp bound.

Stage 436 proves the 128 muls are schedulable in PC order: unique
destinations, destination ranges, and read-before-write.

Stage 437 builds the 128-entry ALU execution list and proves its PCs are
strictly increasing and distinct.

Stage 438 runs the first eight-mul window (PCs 1777-1784) end to end and
proves the `r218..r225` values for all 16 lanes.

Stage 439 runs the second eight-mul window (PCs 1785-1793) end to end,
anchors it to the second slice of the parser-derived table, and proves the
`r210..r217` values for all 16 lanes.

Stage 440 runs the remaining fourteen windows (PCs 1796-1953), each anchored
to its table slice, completing all 16 windows and 128 muls.

Stage 441 composes the whole table: `fmhaNormAllRun` executes all 128 muls
from any state and proves every destination register equals `fp32Mul` of the
original source and reciprocal across all 16 lanes.

Stage 442 connects registers to memory: for each of the 16 windows, the
store after the window writes tile values within half an ulp of `fp32Mul` of
the pre-window source and reciprocal.

Stage 443 pins the 16 epilogue store PCs and proves each parses to its
`store_block2d.ugm.d32.a64 [r1:1]` window, in normalization-window order.

Stage 444 accounts for every instruction in PCs 1777-1964: 128 muls,
16 stores, 42 housekeeping operations and 2 labels, with housekeeping
destinations outside the data windows.

Stage 445 adds the IEEE-class dispatch around `fp32Mul`: NaN, infinity and
zero laws, with normal operands falling back to the verified normal product.

Stage 446 gives the housekeeping frames for the epilogue range: ALU writes
touch only their destination, send touches only the log, labels and syncs
change nothing.

Stage 447 defines the float-aware epilogue step and proves its behaviour on
every mul PC, every store PC and every housekeeping PC of the range.

Stage 448 adds the PC-list runner `runPcs`, its append law, and the
store-state preservation for all sixteen store PCs.

Stage 449 shows the mul-PC program-order run equals the model run: every
data register carries the verified `fp32Mul` value on the actual PCs.

Stage 450 proves the housekeeping instructions preserve the data registers:
movs and `or`s write only `r1`, `r240` or `null`, sends touch the log, and
labels/syncs change nothing.

Stage 451 extends the housekeeping frame to the protected set `r4` and
`r7..r225` and packages the destination uniqueness and read-before-write
table-order facts.

Stage 452 instantiates all sixteen window store bounds at the parsed store
instructions, using `loadStoreStep` as the store hypothesis.

Stage 453 gives the window frames: muls with out-of-window destinations,
stores and safe housekeeping all preserve `base..base+7`, lifted to PC lists
by `runPcs_frame`.

Stage 454 proves the first program-order store: the interleaved muls
1777-1786 keep the verified `fp32Mul` values and the store at PC 1787
writes tile values within half an ulp.

Stage 455 generalizes program-order stores to all sixteen windows, with the
housekeeping operations and next-window muls framed away.

Stage 456 adds the invalid-operation flag of the class multiply: NaN
operands and `inf * 0`, all returning the canonical quiet NaN.

Stage 457 lifts every window store to the full store-erased epilogue
prefix, framing the earlier windows' blocks with the per-piece frames.

Stage 458 adds finite-product overflow: exponent above 254 yields the
signed infinity, with agreement to `fp32Mul` and `fp32MulClass`.

Stage 459 records the exact state effect of each epilogue instruction class
and flags the state-only steps for the store-erasure bridge.

Stage 460 proves state congruence: equal-state machines step identically on
every state-only instruction, lifted to PC lists.

Stage 461 proves store erasure: dropping the store PCs from an epilogue run
preserves the final state.

Stage 462 gives piece-level state-only censuses and the flatten lemma, so
the epilogue prefix census needs no whole-list parsing.

Stage 463 adds the insertion/filter machinery for the store-interleaved
prefix and the piece not-store censuses.

Stage 464 builds each true prefix from the erased one by insertion and
proves the window store bounds for the literal PC range run.

Stage 465 proves the ALU opcode tables are total, the base facts for step
totality over the epilogue range.

Stage 466 proves the state-threaded integer and float ALU steps total on
every instruction and state.

Stage 468 gives per-class totality of the epilogue step: table ALU, block2d
stores with parsed addresses, and the housekeeping classes.

Stage 469 routes the per-class facts through `FmhaStepTotal` and lifts them
to `runPcs_total` for arbitrary epilogue PC lists.

Stage 470 census-checks the total predicate per piece and proves every true
prefix executes from any machine.

Stage 471 starts the subnormal result model: the subnormal value function,
power-of-two operand values, and an exact subnormal product example.

Stage 472 adds the variable-shift round-to-nearest-even core for subnormal
result rounding.

Stage 473 proves the rounding is exact on quantum multiples and brackets it
between `p / 2^s` and `p / 2^s + 1`.

Stage 474 bounds the rounding error by half a shift quantum.

Stage 475 places the significand product on the `2^-149` subnormal grid
and bounds the scaled fraction within `2^150` of the exact product.

Stage 476 divides that bound back into values: the encoded subnormal word
is within `2^-150` of the exact product, and the exact
`2^-64 * 2^-64 = 2^-128` case is recovered through the model.

Stage 477 adds the FTZ flush layer: subnormal words flush to signed zero,
idempotently, and the subnormal multiply word flushes to its signed zero.

Stage 478 adds the subnormal flag vocabulary: the inexact flag is set
exactly off the grid, and an exact result has zero value error.

Stage 479 composes the flush layer with the class multiply: normal operand
pairs are untouched, and flushed subnormal operands yield signed zero.

Stage 480 flushes the subnormal multiply model word: the result is the
signed zero of the product sign with zero value.

Stage 481 adds the rational sum error accumulation: termwise budgets
sum into a budget for the whole dot product.

Stage 482 instantiates it on the product model: the signal dot-product
sum is within the summed half-ulps of the exact sum.

Stage 483 adds the class-aware value: structural zeros read as zero, and
FTZ subnormal operands contribute zero to a product.

Stage 484 bounds the PV dot product: normal weights carry half-ulp
budgets and FTZ subnormal weights carry exact zeros.

Stage 485 adds the rational absolute-value bounds, including the
product-of-approximations error composition for the softmax normalization.

Stage 486 instantiates it on the softmax weight and row: exp and reciprocal
budgets compose, and the row sum carries `n` copies of the weight budget.

Stage 487 multiplies the weight budgets by the value magnitudes, bridging
the softmax row bound and the PV dot-product bound.

Stage 488 propagates the QK score budgets through the MUFU exp with an
explicit Lipschitz constant.

Stage 489 assembles the row: score budgets to exp budgets to weight
budgets to the weighted-sum output bound.

Stage 490 feeds the concrete QK dot-product budgets into the row bound.

Stage 491 handles signed PV values: per-term magnitude budgets sum into
a magnitude-weighted budget for the signed weighted sums.

Stage 492 bounds one PV term end to end: chain weight budget plus PV
product budget, combined by the triangle inequality.

Stage 493 lifts the PV term bound to the whole row.

Stage 494 adds the mixed subnormal-times-normal product on the `2^-149`
grid.

Stage 495 adds the scaled identities for the mixed product value bound.

Stage 496 completes the mixed product value bound: the encoded result is
within `2^-150` of the exact product.

Stage 497 completes the multiply flag vocabulary: the normal inexact flag
and the overflow class value.

Stage 498 adds the subnormal-times-subnormal product on the `2^-149`
grid.

Stage 499 adds its value scaling identities, and stage 500 completes the
half-ulp value bound.

Stage 501 adds `Intel/FP32_MODEL_STATUS.md`, the FP32 model status
report.

Stage 502 glues the epilogue reciprocal to the PV row bound.

Stage 503 runs the 64 DPAS atoms in program order with a phase frame
theorem and the accumulator census.

Stage 504 proves the per-accumulator slab-value chain for the FMHA atoms.

Stage 505 bridges the phase runner to `fmhaAtomRun` and exposes the
general disjunctive chain.

Stage 506 proves the phase-interleaved multi-block chain and the QK^T
separation censuses.

Stage 507 instantiates the chain on the whole QK^T phase.

Stage 508 instantiates the chain on the whole PV phase.

Stage 509 records the schedule-gap censuses between the phases.

Stage 510 adds `Intel/FMHA_PREFILL_STATUS.md`, the prefill verification
status report.

Stage 511 records the exp block's destination footprint: it covers the
whole `r42` block in place and leaves `r58` untouched.

Stage 512 records the eight PV atoms that read the `r14` exp-chain
destination.

Stage 513 checks the recorded chain moves against the prefill repack
list.

Stage 516 lifts the half-ulp law to the first epilogue window.

Stage 517 extends it to the second epilogue window. Stage 518 covers the
remaining fourteen windows (3-16), completing all 128 muls. Stage 519
lifts the bound to the single `fmhaNormMulOps` program end to end. Stage
520 censuses the PV interleaving: the P window is stable and V is
refreshed only by the six recorded `load_block2d` loads. Stage 521
repeats the census for the QK phase: recorded Q/K reloads, DPAS-only
accumulators and stable high operands. Stage 522 censuses the QK-to-PV
transition: the P window's writes are exactly the selects, exponent
offsets, exponentials, half-up adds and the sixteen repack moves, and the
PV phase never writes it again. Stage 523 tracks the P words to their 26
source registers and records each one's last transition writer; no P
input word is stale. Stage 524 records the PV rescale table: all 96 PV
multiplies are in-place `r7` scales of `r106..r201`, register `r` scaled
by `r7.((r + 6) % 16)`. Stage 525 runs the 96 rescales in program order:
every register `r106..r201` becomes its pre-run value times its `r7`
element, and the rest of the register file is framed. Stage 526 pins the
exp block's `(pc, dst, src)` table: 33 exps, eleven of which write the P
window `r13..r29`. Stage 527 pins the 32 half-up adds (`rD = rS +
0x8000`), their 23 dataflow edges and the lane value and rounding laws.
Stage 528 pins the 63 masked-score selects, the fifteen P-window entries
and the per-select value law. Stage 529 composes the exp, half-up and
move steps: the moved word is the half-up BF16 rounding of the
exponential, instantiated at the recorded `r41 -> r29 -> r30 -> r14`
chain. Stage 530 pins all sixteen recorded chains, in program order,
covering the P window `r14..r29`. Stage 531 makes the split and flat
16-lane encodings explicit (`flatLane`, lane laws, two-register frames)
and records the layout reconciliation as an open item. Stage 532 proves
the split-convention run of the first epilogue window: the stored tile
`r218:8` is the scaled low halves, the high halves being dead. Stage 533
generalizes the law to any window `(d, s)`, covering all sixteen.
Stage 534 corrects the split scale to `r4.j` (the epilogue reciprocal)
and proves the flat/split agreement on the stored low half. Stage 535
proves the interleaved PV rescales never disturb a DPAS slab, so the
block slab sums are the pre-run sums. Stage 536 gives the rolling
accumulator's closed form `init * Πs + Σ d_i * Π_{j>i} s_j` with the
append laws. Stage 537 lifts it to the machine steps: the per-step error
law and the closed-form error budget `e0 * Π|s| + Σ b_i Π_{j>i}|s_j|`.
Stage 538 gives the flat view of the split encoding and proves the two
lane laws coincide on every lane. Stage 539 extends the load-to-BF16
bridge to the other five V reloads, so all six have load semantics.
Stage 541 pins the per-block slab counts (two per PV block, eight per
QK block) and the PV two-slab value law. Stage 542 pins the per-block
atom PCs and the QK eight-slab value law. Stage 543 transports the P
chain through `flatView`: the moved words are the high halves of the
flat lanes. Stage 544 carries all sixteen chains with their registers
and applies the flat value law to each. Stage 545 generalizes the
load-to-tile bridges to any window count and instantiates them on the
QK^T reloads (PCs 1024, 1010). Stage 546 proves the four-load tiling of
the base-10 A tile. Stage 547 covers the base-10 B tile with the r18:4
and r10:8 loads (interior and boundary). Stage 548 covers the base-22
tile and records the base-30 boundary gap (r38). Stage 549 pins the
base-30 tile for the eight-deep read, where the gap does not arise.
Stage 550 gives the per-register rescale coverage and the framed low
blocks. Stage 551 instantiates the rolling-error law at the recorded
block-106 schedule.

`Intel/FmhaSummary.fmha_stage371_389_summary` conjoins the nineteen stage
summaries as one audited entry point.

`Intel/TlaMath.lean` models `math.exp`/`math.inv` as a `MufuModel`: bit-level
functions plus a rational contract (`expErr`, `invErr`, monotonicity). The
contract fields are parameters, so every theorem that consumes a budget shows
it in its statement. The `1.5e-05` end-to-end LSE measurement is the current
budget evidence for the composed softmax; per-op MUFU samples (exp/inv over a
dense input grid) still need a microbenchmark run and will refine the
`expErr`/`invErr` instantiation used by the stage-258 conformance theorem.

Product names and host details are withheld per the project's policy.


## LSE prefill run

A second run used the LSE prefill binary (`06_xe_fmha_fwd_lse`,
`head_size_qk = head_size_vo = 128`, batch 1, 1 Q/KV head, 256x256) on the
same lab GPU family:

- compiler: oneAPI 2025.3 IGC (Xe2);
- `Full kernel (LSE) output vs reference`: **Passed**;
- `LSE output vs host log-sum-exp reference`: **Passed**, max abs error
  **`1.52588e-05`**;
- `Sequence-parallel (1 chunks) combined vs reference`: **Passed**.

The assembly of this binary is imported in `Intel/Examples/RealFmhaLse.lean`
(2581 instructions / 2694 statements, sha256 provenance there) and
`Intel/FmhaLseCoverage.lean` proves 2694/2694 decode and execution.


## LSE conformance matrix

The LSE runner was verified at the following problem sizes (batch 1, one Q/KV
head unless noted); each row reports Full / LSE / SP-combined Passed and the
LSE max abs error:

| batch | heads q/kv | seq qo = kv | causal | result | LSE max abs err |
| --- | --- | --- | --- | --- | --- |
| 1 | 1 / 1 | 256 | no | Passed | 1.52588e-05 |
| 1 | 1 / 1 | 512 | no | Passed | 1.52588e-05 |
| 1 | 1 / 1 | 1024 | no | Passed | 1.52588e-05 |
| 2 | 1 / 1 | 256 | no | Passed | 1.52588e-05 |
| 1 | 2 / 2 | 256 | no | Passed | 1.52588e-05 |

The sequence-parallel LSE example rejects `--is_causal`, and the plain
prefill example's built-in `--verify=1` path still returns `kErrorInternal`
with a zero reference on both lab hosts. Causal hardware conformance
therefore needs an independent host reference.

The plain prefill runner was also probed with `--is_causal` at 128/256/512,
batch 1/2, and the Individual/Persistent schedulers. Every run ends with
`Got cutlass error: Error Internal` at the `CUTLASS_CHECK` after the kernel
launch, before the reference is evaluated, so causal conformance remains
blocked on the runner rather than on the mask semantics.


## Causal LSE run

The LSE example's causal guard was removed and an `FMHAConfig<true, ...>`
instantiation added; the sequence-parallel verify calls now pass
`options.is_causal`. Results (batch 1, one Q/KV head unless noted):

| batch | seq qo = kv | Full output | LSE host ref | SP combined |
| --- | --- | --- | --- | --- |
| 1 | 256 | Passed | Failed (non-causal ref, 12.38) | Passed |
| 1 | 512 | Passed | Failed (non-causal ref, 13.47) | Passed |
| 2 | 256 | Passed | Failed (non-causal ref, 12.38) | Passed |

The full-kernel and sequence-parallel combined outputs match the causal
reference. The host log-sum-exp reference is non-causal, so its check reports
a large error and the process exits `Error Internal` on that single check.


## P `:uw` repack evidence

Both dumps contain sixteen `(W) mov (32|M0) rD.0<1>:uw rS.1<2;1,0>:uw`
instructions between the half-up adds and the PV DPAS phase (prefill PCs
1361-1399, LSE 1323-1351). `Intel/TlaPRepack.lean` fixes the word-level
reading of that family and proves that the final A window `r14..r29` is
built from the high halves of the rounded registers. The LSE runs above
execute the same block on hardware and match the reference at 256/512/1024,
which bounds its end-to-end effect; a register-level dump of the block
itself remains the direct validation target.
