# Epilogue verification status

This report consolidates the verified SYCL-TLA FMHA prefill epilogue
pipeline. All statements are machine-checked with `lake build Intel` and the
full axiom audit (`Tools/check_axioms.py --all`).

## Instruction stream

- `Intel/FmhaPrefillCoverage.lean`: the prefill dump is decoded into 1965
  statements (1813 plain / 152 predicated split).
- `Intel/FmhaEpilogueCensus.lean`: PCs 1777-1964 hold 188 instructions =
  128 normalization muls + 16 O-stores + 42 housekeeping operations (35
  `mov`, 6 `or`, 1 `send.gtwy`) + 2 labels. Housekeeping destinations are
  outside the data windows.
- `Intel/FmhaOStorePcs.lean`: the 16 store PCs (1787, 1798, ..., 1956)
  parse to `store_block2d.ugm.d32.a64 [r1:1]` with windows `r218:8` through
  `r103:8`, in normalization-window order.

## Numeric model

- `Intel/Fp32MulRound.lean` .. `Intel/Fp32MulResult.lean`: round-to-nearest-
  even 24-bit multiply with carry renormalization.
- `Intel/Fp32Value.lean` .. `Intel/Fp32SignedValue.lean`: the product value
  and the signed half-ulp bound on `f32MulOk` inputs.
- `Intel/Fp32MulClass.lean`: IEEE class dispatch (NaN/inf/zero laws) with
  agreement to `fp32Mul` on normals.
- `Intel/Fp32MulClassFlag.lean`: the invalid-operation flag (NaN operands,
  `inf * 0`) and its soundness.
- `Intel/Fp32MulOverflow.lean`: finite-product overflow returns the signed
  infinity, agreeing with `fp32Mul` and `fp32MulClass` elsewhere.
- `Intel/TlaAluTotal.lean`, `Intel/TlaAluStepTotal.lean`: the integer and
  float ALU opcode tables and their state-threaded steps are total.

## Normalization table and runs

- `Intel/FmhaEpilogueNormAll.lean`: the complete 128-mul table (PCs
  1777-1965), parser equality, and full 16-window coverage.
- `Intel/FmhaEpilogueNormAllValue.lean`: per-entry parse and `fp32Mul`
  half-ulp value laws.
- `Intel/FmhaEpilogueNormOrder.lean`: destination uniqueness/range and
  read-before-write.
- `Intel/FmhaEpilogueNormOps.lean`: the 128-entry ALU execution list with
  strictly increasing, distinct PCs.
- `Intel/FmhaEpilogueFirstWindow.lean`, `Intel/FmhaEpilogueSecondWindow.lean`,
  `Intel/FmhaEpilogueRemainingWindows.lean`: each window run end to end,
  anchored to its table slice.
- `Intel/FmhaEpilogueFullRun.lean`: `fmhaNormAllRun` executes all 128 muls
  from any state, every destination register carrying the verified product.

## Program order and memory

- `Intel/FmhaEpilogueStep.lean`: the float-aware step (table ALU via the
  FP32 model, stores via block2d, else the FMHA dispatcher) with bridges
  for all 128 mul, 16 store and 44 housekeeping PCs.
- `Intel/FmhaEpilogueRun.lean`: the PC-list runner and store-state
  preservation.
- `Intel/FmhaEpilogueMulRun.lean`: the mul-PC program-order run equals the
  model run.
- `Intel/FmhaEpilogueSafe.lean`, `Intel/FmhaEpilogueOrder.lean`: housekeeping
  frames over the data and protected register sets; table-order facts.
- `Intel/FmhaEpilogueWindowRun.lean`: per-instruction window frames and
  `runPcs_frame`.
- `Intel/FmhaEpilogueStoreWindow.lean`: 16 window store bounds; each window
  run plus its `rBASE:8` store writes tile values within half an ulp of the
  product.
- `Intel/FmhaEpilogueStoreAsm.lean`: the same bounds at the actual parsed
  store instructions (`loadStoreStep` as the store hypothesis).
- `Intel/FmhaEpilogueOrderStore.lean`, `Intel/FmhaEpilogueOrderAll.lean`,
  `Intel/FmhaEpilogueFullRange.lean`: program-order stores, first for one
  window, then all 16, then from the full store-erased prefix.
- `Intel/FmhaEpilogueStateOnly.lean`, `Intel/FmhaEpilogueStateCongr.lean`,
  `Intel/FmhaEpilogueErase.lean`, `Intel/FmhaEpiloguePieces.lean`,
  `Intel/FmhaEpilogueInsert.lean`, `Intel/FmhaEpilogueTruePrefix.lean`:
  state-only census, state congruence, store erasure, piece censuses,
  insertion machinery, and finally the **true-prefix store theorems** for
  the literal PC range including all earlier stores.

## LSE output path

- `Intel/FmhaLseChain.lean` .. `Intel/FmhaLseFullRunChain.lean`: the
  PC 1940-1979 software-log2 chain, MUFU budgets, selects, the final mad,
  move and store.
- `Intel/FmhaLseStore.lean`: the last LSE output store (PC 2683).

## Out of scope

Subnormal operands/results, the inexact/overflow flag bits beyond the
class dispatch, the QK/PV composition, and hardware bit-for-bit comparison
remain outside the verified epilogue pipeline.
