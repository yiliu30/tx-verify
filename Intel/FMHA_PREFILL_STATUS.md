# FMHA prefill verification status

Repo-level status of the SYCL-TLA FMHA prefill verification: what the
kernel dump is, which theorem families cover it, and which steps remain
open. Every theorem named here is kernel-checked and audited.

## The kernel under verification

`Intel/Examples/RealFmhaPrefill.lean` carries the decoded prefill
program. Its pipeline is (see `Intel/TlaFmhaSchedule.lean`):

- QK^T DPAS atoms at PCs 995-1162 (32 atoms, four accumulator blocks);
- the `math.exp` block at PCs 1272-1412 (33 ops);
- PV DPAS atoms at PCs 1456-1654 (32 atoms, sixteen accumulator
  blocks);
- the single `math.inv` at PC 1774;
- the epilogue normalization muls and O/LSE stores (PCs 1777+).

## Covered by theorem families

- **Instruction semantics**: `Intel/TlaAlu*.lean`, `Intel/TlaExec*`,
  `Intel/Dpas*.lean`, `Intel/TlaDpas*.lean` -- the integer and float
  ALU ops, loads/stores, barriers, sends and the DPAS atom.
- **DPAS atoms**: `Intel/TlaFmhaDpas*.lean` -- the 64 parsed atoms, the
  single-accumulator shape, and the slab values.
- **Phase runners**: `Intel/Fp32DpasPhase.lean` -- the 64 atoms in
  program order, the phase frame theorem, and the accumulator census
  (20 blocks: 4 QK^T, 16 PV).
- **Per-block chains**: `Intel/TlaFmhaQk.lean`,
  `Intel/TlaFmhaPv*.lean`, `Intel/Fp32DpasSum.lean` -- each accumulator
  as its initial value plus the ordered BF16 slab sum.
- **Phase-instantiated chains**: `Intel/Fp32DpasPhaseSum.lean` -- the
  interleaved multi-block chain, the QK^T and PV phase instantiations,
  and the between-phase schedule-gap censuses.
- **Operand loads**: `Intel/TlaFmhaLoad.lean`,
  `Intel/TlaOperandLoad.lean`, `Intel/FmhaVReload.lean` -- the
  16-register load to packed-BF16 B bridge and all six V-tile reloads
  (PCs 1543, 1545, 1606, 1609, 1624, 1636; stage 539). The QK reloads'
  4- and 8-register windows are still outside the bridge.
- **Scalar FP32 model and value chain**: see
  `Intel/FP32_MODEL_STATUS.md` -- the multiply/add/FMA model, the
  subnormal and FTZ/DAZ layers, the flags, the accumulation lemmas, the
  softmax budgets and the QK/PV value bounds.
- **Epilogue**: `Intel/FmhaEpilogue*.lean` -- the 128 normalization
  muls, the 16 store windows, and the O/LSE store value laws. The
  per-window half-ulp error laws cover windows 1-16 and the full
  `fmhaNormMulOps` run (stages 516-519).
- **Interleaved schedules**: `Intel/FmhaPvInterleave.lean`,
  `Intel/FmhaQkInterleave.lean`, `Intel/FmhaTransition.lean` -- the atom
  PCs, the exact operand-window writes between atoms, the repack
  final-write law and the PV-phase stability of `r14..r29`
  (stages 520-522).
- **P provenance and pipeline indexes**:
  `Intel/FmhaPvProvenance.lean`, `Intel/FmhaExpBlock.lean`,
  `Intel/FmhaHalfUpBlock.lean`, `Intel/FmhaSelBlock.lean` -- the 26
  repack source registers and their last transition writers, the 33-exp
  index, the 32 half-up adds with their dataflow edges, and the 63
  masked-score selects (stages 523, 526-528).
- **P chains**: `Intel/FmhaPChain.lean`, `Intel/FmhaPChains.lean` -- the
  general `exp -> add 0x8000 -> word move` value law and all sixteen
  recorded chains covering `r14..r29` (stages 529-530).
- **Layout reconciliation**: `Intel/FmhaLayout*.lean` -- the split and
  flat 16-lane encodings, the stored-tile split law for all sixteen
  epilogue windows (scale in `r4`), the flat low-half agreement, and the
  `flatView` bridge making the two lane laws coincide (stages 531-534,
  538).
- **PV rescales and scaled accumulation**: `Intel/FmhaPvRescale.lean`,
  `Intel/FmhaPvRescaleRun.lean`, `Intel/FmhaScaledPv.lean`,
  `Intel/ScAcc.lean`, `Intel/ScAccError.lean` -- the 96-entry rescale
  table and its run, slab independence across the rescales, the rolling
  accumulator's closed form, and its error-bounded machine version
  (stages 524-525, 535-537).
- **Whole-program structure**: `Intel/Fmha*Summary.lean`,
  `Intel/FmhaLoop.lean` and the headline
  `IntelGpu.fmha_prefill_summary`.

## Open

- **Load/exp composition**: the PV atoms read registers overlapping the
  QK^T blocks `r42`/`r58` (16 and 8 atoms, stage 509); the `math.exp`
  block rewrites those registers in place, so the phases compose through
  the exp runner, not by concatenating DPAS chains. The exp chain
  (`Intel/TlaPExp*.lean`), the P chain value law and the six V-load
  bridges are the building blocks for that composition.
- **QK reload semantics**: the 27 QK reloads write 4- and 8-register
  windows (`load_block2d.d32t`, `load.ugm.d32x64t`); the load-to-BF16
  bridge currently covers only the six 16-register V loads.
- **P-chain transport**: the chain laws are stated in the split algebra.
  `Intel/FmhaLayoutView.lean` relates the split and flat encodings on
  every lane, but the word-level repack (`pMoveReg`) has not been
  transported to the flat state model, and the chain laws are not yet
  composed with the transition's frame census.
- **PV schedule instantiation**: the rolling-error budget
  (`Intel/ScAccError.lean`) is not yet instantiated at the recorded
  per-block atom/rescale order; the order is censused but not modelled
  as a sequence.
- **Epilogue gluing**: the 128-mul half-ulp chain is complete
  (`fmhaNormAllRun_error`); gluing it to the row-level PV value bounds
  and the store remains open.
- **Hardware conformance**: the numeric reference run needs an Intel GPU
  node with Level Zero and the SYCL-TLA FMHA binary; the reachable hosts
  do not provide it.
- **MUFU budgets**: the `MufuModel` error budgets and the `ExpLip`
  constant still need measured values from the IGC implementation.
