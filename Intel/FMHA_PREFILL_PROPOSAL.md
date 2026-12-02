# SYCL-TLA FMHA prefill: gap analysis and proposal

Status: proposal for stages 247+. The GEMM stack (stages 174–245) is merged
on `main`; this document scopes the next kernel family: the SYCL-TLA FMHA
prefill (`XeFMHAFwdKernel`, BF16, head dim 128). Stages 247 and 248 are
merged (PRs #251, #252, #254, #255, #256, #257, #258, #259, #260, #261,
#262, #263, #265, #266, #267, #268, #269, #270, #271, #272, #273, #274, #275, #276, #277, #278, #279, #280, #281, #282, #283, #284, #285, #286, #287, #288, #289, #290, #291, #292, #293, #294, #295, #296, #297, #298, #299, #300, #301, #302, #303, #304, #305, #306, #307, #308, #309, #310, #311, #312, #313, #314, #315, #316, #317, #318, #319, #320, #321, #322, #323, #324, #325, #326, #327, #328, #329, #330, #331); decoding and execution are total,
and the MUFU contract, softmax pipeline, causal mask, DPAS atoms, QK/PV
chains, RNE conversion, epilogue ratio and pipeline order are proved. The
remaining gaps are listed in section 8.

## 1. Scope

First target: the non-varlen **prefill** kernel for BF16 with
`head_size_qk = head_size_vo = 128`, batch 1, one Q head and one KV head
(GQA = 1), non-causal first, then causal. Out of scope for the first pass:
varlen, paged KV cache, FP8/MXFP KV, GQA/MQA, decode, and the
sequence-parallel LSE combining.

## 2. Evidence gathered

Hardware and dumps (lab GPU, oneAPI 2026.1 IGC):

- prefill kernel `XeFMHAFwdKernel`, non-varlen, BF16, hdim 128:
  1946 instructions (1965 statements with labels), `numGRF=256`,
  `numAcc=8`, `numSWSB=32`;
- 64 `dpas.8x8 (16|M0)` instructions with BF16 sources and FP32
  accumulators (the `XE_DPAS_TT<8, float, bfloat16, bfloat16, float>`
  8x8x16 atom): 4 use `null` as the second accumulator and 60 alias it to
  the first accumulator; 40 carry `{Atomic}` and 24 do not;
- softmax path: 33 `math.exp`, 1 `math.inv` (the LSE variant adds 8
  `math.log`), plus `cmp`/`sel`/`mad` for max, mask and sum;
- 66 `sel`, 69 `sync.nop`, 24 `sync.allrd`, 8 `sync.allwr`, 1 `sync.bar`,
  11 `jmpi`.

Verification harness:

- the LSE prefill runner verifies on this host: full output vs reference
  passes, and LSE vs a host log-sum-exp reference passes with max abs error
  `1.5e-05` — conformance is **tolerance-based**, not bit-exact;
- the plain prefill runner's built-in `--verify=1` is broken on this host
  (kernel returns `kErrorInternal`, reference buffer stays zero), so the
  plan uses the LSE runner and/or an independent host attention reference.

## 3. Measured decoder gap

`Tools/parse_igc.py` on the prefill dump, then the merged classifier
(`decodedAll`) over the 1965 statements:

- **1965 of 1965 statements decode (100%)** after the math stage;
- **no unclassified forms remain**.

The decoder covers 878 mov, 273 mul, 159 add, 49 mad, the predicated and
plain block2d loads/stores (`d32t`, `d16v`, `d16`, `d32x16t`, `d32x32t`,
`d32x64t`), `jmpi`, `send.gtwy`, `bfn`, `mach`/`macl`, the DPAS forms and the
34 math instructions. The stage-247 snapshot had 152 unclassified statements; stage 248
closed the 40 negated-source `mad` forms and the single `.v` immediate, and
stage 249 closed all 66 `sel` forms, stage 250 closed the plain
`cmp`/`not`/`bfn` singletons, stage 251 closed the eight `sync.allwr` waits,
and stage 252 closed the 34 math instructions.

These counts are machine-checked in `Intel/FmhaPrefillCoverage.lean`
(`fmhaPrefill_decoded_count`, `fmhaPrefill_unclassified_count`,
`fmhaPrefill_unclassified_forms`).

### 3.1 Verification contract

Decoding is necessary but not sufficient. For this kernel family,
"the assembly is verified" means all of the following:

- **A. Total decode**: `decodedAll` accepts all 1965 statements.
- **B. Step soundness**: every instruction class has a `tlaStep?` case and a
  theorem that the abstract step implements its specification.
- **C. Composition**: per-phase theorems (QK^T, row softmax, online-softmax
  rescaling, PV, epilogue) compose into one kernel-level statement about the
  attention output and, for the LSE variant, the log-sum-exp.
- **D. Tolerance provenance**: the end-to-end statement is
  `|result - reference| <= eps` where `eps` is built from measured MUFU
  (`exp`/`inv`/`log`) and BF16-rounding error budgets, not assumed.
- **E. Hardware conformance**: a pinned runner reproduces the dump hash and
  passes a host attention reference within the stated tolerance.
- **F. Trusted base**: `lake build Intel` plus `Tools/check_axioms.py --all`,
  with only `Classical.choice` among the axioms and no `sorry`.
- **G. Review artifact**: `visualization/verification.html` shows the FMHA
  pipeline, stage timeline and headline claims.

Every stage below lands as a PR that keeps A–G true for the statements it
covers; partial stages state which rows of the census they close.

### 3.2 Semantic coverage census

Decoder coverage is already 94.4%, but semantic coverage is the real metric.
The proposal adds a second census next to the decoder one: a
`semCensus : List (String × Nat)` that counts statements whose abstract step
is proved (not merely parsed), with theorems
`fmhaPrefill_sem_count` and `fmhaPrefill_sem_forms`. The target is
1965/1965; each stage PR updates both censuses, so progress is a checked
number rather than prose.

## 4. Semantic gaps

Decoding is only 7.7% of the work; the new semantics are:

1. **Select and predicates**: `sel` with `(ge)f0.0`-style conditions and plain
   selects, on `d`/`ud` operands (done in stage 249 as `TlaSel`).
2. **Negated sources**: `-rN.M<...>` as `0 - rN.M` (and `-imm`), used 40 times
   (done in stage 248 as `TlaSrc.negReg`).
3. **Scalar math**: `math.exp`, `math.inv` (and `math.log` in the LSE variant).
   These are MUFU approximations, not exact IEEE operations. Stage 252 adds a
   `MufuModel` with a rational `Spec` (error bounds, monotonicity); the
   end-to-end theorem stays tolerance-based and the measured LSE error
   (`1.5e-05`) is recorded in `Tools/conformance/sycl_tla_fmha.md`.
4. **`sync.allwr`**: an all-write scoreboard wait; extends the `sync` classes
   and the ordering story of stage 228 (done in stage 251 as
   `TlaSyncAllwr`).
5. **DPAS second-accumulator aliasing and the `Atomic` flag**: 64 forms,
   executed with the packed-BF16 slab (`fmhaBf16Slab`) since stage 266,
   8x8x16 BF16 atom (the same atom as the GEMM); the second accumulator is
  either `null` (4 forms) or aliased to the first (60 forms), so the model
  must skip `null` and treat the alias as one accumulation; the flag is
  recorded but its arithmetic meaning is to be confirmed (both dumps
  accumulate; `Atomic` appears in 40 of 64 forms).
6. **Row softmax**: row max via `cmp`/`sel`, `exp`, sum, reciprocal, scale —
   the fp32 softmax pipeline (done in stage 253 as `TlaSoftmax`).
7. **Online softmax over KV tiles**: running max `m`, denominator `l`, and
   `O ← O * exp(m_old − m_new) + P·V` rescaling, with the accumulator living
   across the KV-tile loop (done in stage 254 as `TlaOnlineSoftmax`).
8. **Causal masking**: `sel`/`cmp` build the mask on the diagonal tile; the
   theorem states exactly which `(q, k)` pairs contribute (done in stage 255
   as `TlaMask`).
9. **P conversion**: fp32 softmax block → BF16 before the second DPAS.
10. **Epilogue**: normalize by `1/l` and store `O` (and `log2(l)` for LSE),
    including the `store.ugm`/`store_block2d` mix.
11. **Reconvergence**: `join`/`goto` appear in the dump (8 each); the model
    needs a reconvergence story for the divergent mask tiles.

### 4.1 Design sketch

Working module names, following the GEMM stack conventions:

| Module | Content | Laws |
| --- | --- | --- |
| `Intel/TlaSel.lean` | `SelSrc` (`reg`/`imm`/`negReg`/`acc`), `parseSelSrc`, `readSelSrc`, `tlaSelStep` | select truth table, lane frame, `.d`/`.ud` agreement |
| `Intel/TlaCmpPlain.lean`, `Intel/TlaNot.lean` | plain `cmp`, `not` as `TlaInstr` cases | flag semantics, bitwise laws |
| `Intel/TlaBfnMask.lean` | third `bfn` mask form | mask algebra, agreement with the two existing forms |
| `Intel/TlaSyncAllWrite.lean` | `sync.allwr` class and scoreboard wait | ordering law relative to the stage-228 model |
| `Intel/TlaMufu.lean` | `mufuExp`/`mufuInv`/`mufuLog` with specs and error bounds | value laws, monotonicity, `|mufuExp x - exp x| <= epsExp` |
| `Intel/TlaSoftmax.lean` | row max, sum, reciprocal, scale | `softmaxRow` implementation theorem |
| `Intel/TlaOnlineSoftmax.lean` | running `(m, l, O)` across KV tiles | fold theorem: running state equals two-pass softmax |
| `Intel/TlaMask.lean` | causal mask construction | exact `(q, k)` contribution set |
| `Intel/TlaFmhaPhase.lean` | QK^T slab sum, P→BF16, PV slab sum | null acc1 skip, alias collapse, composed phase formula |
| `Intel/FmhaConformance.lean` | `Close eps x y` and composition lemmas | end-to-end tolerance theorem tied to harness data |

MUFU functions are modeled as total functions with an explicit error budget
rather than as exact IEEE operations; the budget is instantiated from
hardware samples recorded with the dump provenance.

## 5. What carries over from the GEMM stack

- the total decoder and `TlaInstr` structure; `classifyOp`/`tlaStep?` dispatch;
- the address model (`TlaAddr`), register windows (`TlaWindow`), tile memory
  and aliasing laws;
- `dpasSlab`/`tlaDpasRun` and the ordered slab sum, with the FP32-quantum
  rounding model (`f32Quantum`, `dpasAccF32`);
- the block2d load/store semantics and the accumulator-store bridge;
- the sync/barrier placement machinery and the SLM barrier model;
- the FTZ/DAZ, flag and trap models for the numeric epilogue;
- the review, axiom-audit and conformance process (and the visualization).

## 6. Proposed stages

Each stage is one stacked PR with `lake build Intel` and the full axiom audit.
Stages 247-551 are merged (PRs #251, #252, #254, #255, #256, #257, #258, #259, #260, #261, #262, #263, #265, #266, #267, #268, #269, #270, #271, #272, #273, #274, #275, #276, #277, #278, #279, #280, #281, #282, #283, #284, #285, #286, #287, #288, #289, #290, #291, #292, #293, #294, #295, #296, #297, #298, #299, #300, #301, #302, #303, #304, #305, #306, #307, #308, #309, #310, #311, #312, #313, #314, #315, #316, #317, #318, #319, #320, #321, #322, #323, #324, #325, #326, #327, #328, #329, #330, #331, #332, #333, #334, #335, #336, #337, #338, #339, #340, #341, #342, #343, #344, #345, #346, #347, #348, #349, #350, #351, #352, #353, #354, #355, #356, #357, #358, #359, #360, #361, #362, #363, #364, #365, #366, #367, #368, #369, #370, #371, #372, #373, #374, #375, #376, #377, #378, #379, #380, #381, #382, #383, #384, #385, #386, #387, #388, #389, #390, #391, #392, #393, #394, #395, #396, #397, #398, #399, #400, #401, #402, #403, #404, #405, #406, #407, #408, #409, #410, #411, #412, #413, #414, #415, #416, #417, #418, #419, #420, #421, #422, #423, #424, #425, #426, #427, #428, #429, #430, #431, #432, #433, #434, #435, #436, #437, #438, #439, #440, #441, #442, #443, #444, #445, #446, #447, #448, #449, #450, #451, #452, #453, #454, #455, #456, #457, #458, #459, #460, #461, #462, #463, #464, #465, #466, #467, #468, #469, #470, #471, #472, #473, #475, #476, #477, #478, #479, #480, #481, #482, #483, #484, #485, #486, #487, #488, #489, #490, #491, #492, #493, #494, #495, #496, #497, #498, #499, #500, #501, #502, #503, #504, #505, #506, #507, #508, #509, #510, #511, #512, #513, #514, #515, #516, #517, #518, #519, #520, #521, #522, #523, #524, #525, #526, #527, #528, #529, #530, #531, #532, #533, #534, #535, #536, #537, #539, #540, #541, #542, #543, #544, #545, #546, #547, #548, #549, #550, #551, #552, #553, #554, #555, #556, #557, #558, #559).

| Stage | Deliverable | Acceptance |
| --- | --- | --- |
| 247 | Import the prefill dump (`fmhaPrefillRaw`, sha256 provenance) and prove the coverage census above | 1965 statements, 1813/152 split, counts per form |
| 248 | Negated sources (`-rN`, `-imm`) and `.v` immediates | the 41 `mad`/`mov` forms decode; GEMM regression stays green |
| 249 | `sel` decoder and value semantics (fused compare and outer predicates) | 66 forms decode; fused select laws (truth table, lane frame) |
| 250 | Plain `cmp`, `not`, `bfn.(s0&s1\|~s0&s2)` | the 3 remaining scalar forms decode |
| 251 | `sync.allwr` class + scoreboard ordering | 8 forms classified; ordering law vs the `sync.nop` model |
| 252 | `math.exp`/`math.inv` model with an error budget | value laws, monotonicity, hardware-derived samples |
| 253 | Row-softmax algebra (max, exp, sum, reciprocal) | softmax value theorem on a full row |
| 254 | Online-softmax invariant and KV-tile rescaling | fold theorem: running (m, l, O) equals two-pass softmax |
| 255 | Causal mask theorem | exact (q, k) contribution set on the diagonal tile |
| 256 | QK^T DPAS phase (64 atoms, `null`-or-aliased acc1) | slab sum over the attention tiles; null and aliased accumulator handling |
| 257 | P→BF16 conversion, PV DPAS phase, epilogue O/LSE | composed attention formula with the recorded rounding |
| 258 | End-to-end prefill conformance | tolerance-based hardware runs (LSE runner + host reference), dump hash, review/visualization update |

## 7. Risks and open questions

- **MUFU accuracy**: exp/log/inv are approximations; the error budget must be
  measured (the LSE host check gives `1.5e-05` absolute on LSE) and stated,
  not guessed.
- **BF16 P rounding**: the softmax block is converted to BF16 before PV; the
  theorem must be tolerance-based or exact under a rounding hypothesis.
- **`Atomic` DPAS flag**: arithmetic meaning must be confirmed from codegen
  (`Atomic` on 40 of 64 forms; both dumps accumulate).
- **Divergent tiles**: `join`/`goto` reconvergence and mask-tile divergence
  need a small divergence model (the `Parked` model of
  `Intel/Divergence.lean` is the natural base).
- **Reference harness**: the plain prefill runner's built-in verify is broken
  on this host; the plan must pin a working harness (LSE runner or a host
  reference computed from the same deterministic inputs).
- **Shape coverage**: start with 256x256, hdim 128, batch 1, 1 head; extend to
  512/1024 context and causal/non-causal after the core composition.


## 8. Status after stage 313 and remaining gaps

Proved on the imported dumps: total decoding (prefill 1965/1965, LSE
2694/2694) and execution, the MUFU contract with hardware samples, the
softmax pipeline (row max, weights, online fold, causal contribution set),
the 64 DPAS atoms, the QK/PV chains and physical BF16 layout, the epilogue
ratio, and the full control-flow/loop structure.

The P conversion is half-up (`add 0x8000` + high-half move, not RNE), with
the 24-bit significand core, the exponent-scaled bound, the next-binade
carry, the FP32 word-level extraction, the subnormal bound, and the
Inf/NaN edge cases.

The P repack is verified through the word level: the 16 `:uw` moves, the
272-word `r14..r30` map, the `.wordMov` dispatcher class, the `readA16`
bridge, all 32 PV A windows, the V-window split, the last-writer
provenance (264 `addHigh` + 8 load words), and the add-depth census
(182 depth-1, 50 depth-2, 32 depth-3). The producer chain is 82 earlier
adds, 174 exp outputs and 8 mad outputs; all 64 simple chains (56 exp +
8 mad) have value forms.

Still open:

- **Longer P chains**: the 50 depth-2 and 32 depth-3 A words need their
  multi-move/multi-add lane offsets composed; the 8 PC 1367 load words
  remain opaque.
- **Register-view bridge**: the ALU/math steps use a flat per-window view
  while the repack uses the global `(register, dword)` view; the two are
  kept separate and need a formal bridge.
- **Plain runner**: its `--verify=1` path is broken (`kErrorInternal`,
  zero reference). The causal LSE path was enabled by adding an
  `FMHAConfig<true, ...>` instantiation: full and sequence-parallel outputs
  pass at 256/512 and batch 2; the host LSE reference is non-causal and
  reports a large error.
- **Scheduler mapping**: the workgroup-to-tile map that fixes the exact
  loop iteration count is not modelled.
- **Hardware depth**: LSE conformance covers 256/512/1024, batch 2 and two
  heads; a register-level dump of the repack block is still the direct
  validation target.
- **FP32 value error**: the scaled bridge, exact product checks, the half-ulp
  bound and the signed value domain are merged (stages 410-412); the
  `Fp32AluModel` contract and the PC 1777/PC 1975 value laws are merged
  (stage 413); finite-normal FP32 addition (stage 414) and FMA (stage 415)
  now instantiate the concrete model, the PC 1773 denominator add is covered
  (stage 416), and all 76 epilogue normalization muls are covered at the
  table plus generic lane-value level (stage 417); the LSE MUFU budgets and
  log2 anchors are merged (stage 418), and the LSE mad-move-store path is
  closed (stage 419), the concrete Horner fold is merged (stage 420), and the
  accumulated Horner error bound is proved (stage 421), and the software-log2
  float sites plus hex-immediate parsing are merged (stage 422), and the
  remaining LSE control/data sites are merged (stage 423), the 1950-1953
  exponent select chain is merged (stage 424), PC 1950-1972 is one
  state-threaded chain (stage 425), the PC 1975-1979 output chain is merged
  (stage 426), PC 1940-1979 is one full chain (stage 427), and the 1940-1944
  inv/branch prefix runs from the initial state (stage 428), and the
  model-aware runner composition laws are merged (stage 429), and the
  generic full-run composition laws are merged (stage 430), and the
  single-run chain is packaged (stage 431), and the generic O-store FP32
  value bound is merged (stage 432). The stage-433 52-row gap was a
  window-truncation bug; the complete table is PCs 1777-1965 with 128 muls
  and all 16 windows are covered (stage 434); every normalization mul now
  has a parse and FP32 value law (stage 435), and the muls are schedulable
  in PC order (stage 436), and the 128-entry execution list is verified
  (stage 437), and the first epilogue window runs end to end (stage 438),
  and the second window runs end to end, anchored to the table slice
  (stage 439), and the remaining fourteen windows are covered, so all 16
  windows and 128 muls run end to end (stage 440), and the full 128-mul
  table runs from any state (stage 441), and each window run is composed
  with its O-store into a half-ulp memory bound (stage 442), and the 16
  store PCs are pinned to their parsed instructions in window order
  (stage 443), and the whole PC 1777-1964 range is accounted for in one
  census (stage 444), and the IEEE-class dispatch around the FP32 multiply
  is merged (stage 445), and the housekeeping instruction frames are merged
  (stage 446), and the float-aware epilogue step bridges every mul, store
  and housekeeping PC (stage 447), and the PC-list runner with store-state
  preservation is merged (stage 448), and the mul-PC program-order run is
  proved equal to the model run (stage 449), and the housekeeping
  data-register frame is merged (stage 450), and the protected-register
  frame and table-order facts are merged (stage 451), and the window store
  bounds are instantiated at the actual parsed stores (stage 452), and the
  per-instruction window frames are merged (stage 453), and the first
  program-order store theorem is merged (stage 454), and all sixteen
  windows are covered in program order (stage 455), and the invalid flag
  of the class multiply is merged (stage 456), and every window store is
  lifted to the full epilogue prefix (stage 457), and finite-product
  overflow now yields the signed infinity (stage 458), and the per-class
  state effects are recorded (stage 459), and state congruence for
  state-only steps is merged (stage 460), and store erasure preserves the
  run state (stage 461), and the piece-level state-only censuses are
  merged (stage 462), and the insertion/filter machinery for the true
  prefix is merged (stage 463), and every window store is proved for the
  literal PC range run (stage 464), and the ALU opcode tables are total
  (stage 465), the state-threaded ALU steps are total (stage 466), and the
  epilogue step is total per class (stage 468), and totality lifts to
  arbitrary epilogue PC lists (stage 469), and every true prefix executes
  from any machine (stage 470), and the subnormal value arithmetic is
  started with an exact product example (stage 471), and the variable-shift
  RNE core is merged (stage 472), the exactness/bracketing laws are
  merged (stage 473), the half-quantum error bound is merged (stage
  474), the subnormal multiply result is placed on the grid (stage
  475), its half-ulp value bound is proved (stage 476), the FTZ flush
  layer is added (stage 477), the inexact/underflow flags are introduced
  (stage 478), the DAZ operand composition is proved (stage 479), the
  FTZ-flushed multiply result is characterized (stage 480), the sum
  error accumulation is available for dot products (stage 481), the QK
  dot-product half-ulp bound is proved (stage 482), the class-aware
  value reads structural zeros as zero (stage 483), the PV dot-product
  bound with FTZ weights is proved (stage 484), the rational abs error
  composition is available (stage 485), the softmax weight and row bounds
  are proved (stage 486), the weighted-sum bridge is proved (stage 487),
  the score-to-exp propagation is proved (stage 488), the end-to-end row
  output bound is assembled (stage 489), the concrete QK budgets are
  wired in (stage 490), the signed weighted-sum error covers the PV values
  (stage 491), the end-to-end PV term bound is proved (stage 492), the PV
  row bound is lifted (stage 493), the mixed subnormal-times-normal
  product is modelled (stage 494), its value scaling identities are proved
  (stage 495), its half-ulp value bound is complete (stage 496), and the
  multiply flag vocabulary is completed (stage 497), the
  subnormal-times-subnormal product is modelled (stage 498), its value
  scaling identities are proved (stage 499), its half-ulp value bound
  completes the subnormal family (stage 500), the FP32 model status
  report lands (stage 501), the epilogue reciprocal is glued to the PV row
  bound (stage 502), the DPAS phase chain runs in program order (stage
  503), the per-accumulator slab-value chain is proved (stage 504), and
  the runner is bridged to the general above-or-below chain (stage 505),
  the phase-interleaved multi-block chain is proved (stage 506), and the
  QK^T phase is instantiated (stage 507), the PV phase is instantiated
  (stage 508), the schedule-gap censuses are recorded (stage 509), and
  the prefill status report lands (stage 510), and the exp block's
  register footprint is recorded (stage 511), and the r14 exp-chain
  readers are listed (stage 512), and the chain moves are checked against
  the repack list (stage 513), and the text-check whitespace is cleaned
  (stage 514), the remaining text-check newlines are cleaned (stage 515),
  the first epilogue window's value error is proved (stage 516), the
  second window follows (stage 517), the remaining windows 3-16 complete
  the chain (stage 518), the bound lifts to the full normalization
  program (stage 519), the PV and QK interleavings are censused (stages
  520-521), the QK-to-PV transition fixes the P window (stage 522), and
  every P input word is traced to a fresh transition write (stage 523),
  the PV rescale table is recorded (stage 524), the rescales run with a
  value law and frame (stage 525), the exp block's operand index is
  pinned (stage 526), the half-up add block is indexed (stage 527), the
  select block is indexed (stage 528), one P value chain is composed
  (stage 529), all sixteen recorded chains are pinned (stage 530), and
  the two 16-lane encodings are made explicit (stage 531), and the split
  convention is proved on the first epilogue window (stage 532) and
  generalized to all sixteen (stage 533), and the flat end of the bridge
  plus the r4 scale correction land (stage 534), and the PV slabs are
  shown independent of the rescale run (stage 535), and the rolling
  accumulator's closed form is proved (stage 536), and its error-bounded
  machine version lands (stage 537), and the flat view closes the layout
  bridge (stage 538), and all six V reloads get load semantics (stage
  539), the status documents are refreshed (stage 540), and the
  per-block slab structure is pinned (stage 541), and the per-block atom
  PCs are recorded (stage 542), and the P chain is transported to the
  flat view (stage 543), and all sixteen chains carry their registers
  (stage 544), and the load windows are generalized to any count
  (stage 545), the QK A-window tiling is proved (stage 546), and the
  B-window tiling follows (stage 547), and the base-22 tile plus the
  base-30 gap are recorded (stage 548), and the base-30 tile is pinned
  for the eight-deep read (stage 549), and the rescale coverage is made
  per-register (stage 550), and the rolling-error law is instantiated at
  block 106 (stage 551).
  Remaining: the general subnormal rounding model, the remaining flag/trap classes
  and the end-to-end FMHA composition.
- **Out of scope**: varlen, paged KV, FP8/MXFP, GQA/MQA and decode.

Gates at stage 313: `lake build Intel` 253 jobs; audit 2684 theorems /
932 documented exceptions.
