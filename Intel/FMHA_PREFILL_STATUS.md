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
  `Intel/TlaOperandLoad.lean` -- the 16-register load to packed-BF16 B
  bridge and the PC 1543 V load.
- **Scalar FP32 model and value chain**: see
  `Intel/FP32_MODEL_STATUS.md` -- the multiply/add/FMA model, the
  subnormal and FTZ/DAZ layers, the flags, the accumulation lemmas, the
  softmax budgets and the QK/PV value bounds.
- **Epilogue**: `Intel/FmhaEpilogue*.lean` -- the 128 normalization
  muls, the 16 store windows, and the O/LSE store value laws.
- **Whole-program structure**: `Intel/Fmha*Summary.lean`,
  `Intel/FmhaLoop.lean` and the headline
  `IntelGpu.fmha_prefill_summary`.

## Open

- **Load/exp composition**: the PV atoms read registers overlapping the
  QK^T blocks `r42`/`r58` (16 and 8 atoms, stage 509); the `math.exp`
  block rewrites those registers in place, so the phases compose through
  the exp runner, not by concatenating DPAS chains. The exp chain
  (`Intel/TlaPExp*.lean`) and the load bridges are the building blocks
  for that composition.
- **Schedule-local operand reloads**: the real schedule reloads A/B
  between short DPAS groups (`TlaFmhaPv` scope note), so the per-group
  chains still need to be woven with the load PCs.
- **Epilogue gluing**: the reciprocal scaling is glued
  (`Intel/Fp32EpilogueGlue.lean`); the 128-mul chain and the 16 store
  windows are verified structurally but not yet glued to the row-level
  value bounds.
- **Hardware conformance**: the numeric reference run needs an Intel GPU
  node with Level Zero and the SYCL-TLA FMHA binary; the reachable hosts
  do not provide it.
- **MUFU budgets**: the `MufuModel` error budgets and the `ExpLip`
  constant still need measured values from the IGC implementation.
