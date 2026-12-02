# Response to review #63

This file maps each item of review #63 to the stages and artifacts that address
it, and separates what is proved from what remains trusted or open. The stage
numbering continues the original 61-stage stack; the PRs are in the staging
fork.

## Priority map

| Review item | Stages (PRs) | Evidence | Status |
| --- | --- | --- | --- |
| P0 real assembly import | 62 (#64), 65 (#67), 82 (#84), 83 (#85), 174, 183, 185 | four real dumps (add-one, integer GEMM, loop vector add, straight-line vector add) with sha256 provenance and generated statement lists; the FMHA DPAS line in 79 (#81); the raw SYCL-TLA 256x256x32 BF16 GEMM dump with 2252 statements and 32 DPAS, all 2252 statements decoded by a formal parser, with the prologue/epilogue census of the non-mainloop regions; a total decoder for that dump (stage 175) a census of its 968 predicated forms (stage 183) and structured decoding of all 377 predicated moves (stage 185) | addressed for these kernels; the SYCL-TLA dump is imported and total-decoded, but not yet connected to execution semantics |
| P0 reject unsupported explicitly | 62b (#64), 63 (#65), 82 (#84), 92 | `rejected`, `realGemm_rejectedOps`, `realVectorAdd_rejectedOps`, the fail-closed `parseExec` mask check, `masked_mov_decodes` and `parseExec_rejects_M9` | addressed; all dumps are all-or-nothing |
| P0 unified semantics | 63-67 (#65-#69), 68-77 (#70-#79), 83-85 (#85-#87), 104-113, 204-215 | one `RInstr`/`stepWith` model; `realAddOne_effect`, `realGemm_output`, `realVectorAdd_effect`; loop vector-add tables, index, body effect, per-lane CF and decoded branch sites; the SYCL-TLA loop-tail counter increments with their value and frame laws the loop-exit comparison with its flag semantics, the jump predicates with the exit-taken-iff-bound theorem the composed loop-tail transition with both outcomes the iteration theorems for continuing and exiting runs the mainloop iteration composing the DPAS phase with the loop tail under the DPAS register frame, the back-edge/exit targets and the lifted iteration theorems | addressed for the modeled slots; predicate-value composition remains |
| P0 GRF and SIMD | 64 (#66), 66 (#68), 68 (#70), 83 (#85), 90-98, 103, 105, 107, 112, 141, 151, 186, 187, 188, 189, 190, 191, 192, 193 | regions, aliases, execution sizes in `Grf`/`gemmAlias`; per-lane predicates, predicated `sel`, predicate `and`/`or`, register comparisons, both predicated gotos; M1-M8 masks, all six masked moves, frame laws, a wrong-mask negative test, correct destination `<hstride>` parsing, dword/qword view laws, the 24-lane pack layout and a per-lane CF interpreter; generic active-window, operand-index, write-coverage and commutation laws; mask-aware add/load/store execution for the loop body with full-mask agreement and frame laws; execution of the SYCL-TLA predicated moves with destination frames and a proved entry block; a structured decoder and execution for the prologue `and`/`add`/`mad` forms, with a total parser for all 109 ALU forms, a destination-class census, 68 executed ALU forms (including `mach`/`macl`) and a multi-bank `acc`/`a`/`cr` state | addressed for the modeled loop body and the TLA moves; general instruction-level mask dispatch outside these classes remains |
| P0 SEND and SBID | 78 (#80), 147 | `issueLoad`/`issueStore`/`wait`/`commitLoad`, `loadPipeline_value`, `storePipeline_value`, `addOnePipeline_value`; one transcribed descriptor layout with SBID extraction, distinct-token progression and out-of-range rejection | mechanism modeled; the SBID bit layout is a documented transcription assumption because the dumps do not print the field |
| P1 memory and concurrency | 60, 64 (#66), 67 (#69), 106, 139, 152, 153, 154, 157, 162, 167, 168, 169, 194, 199, 200 | word/byte memory, alignment, `load32LE_store32LE_*`, `realAddOne_byteRangesDisjoint`, per-lane stores and frames, real loop-body `load/add/store` effect; a per-location visibility model with release/acquire message passing; global/SLM address-space disjointness and workgroup-barrier SLM visibility; cross-lane C-address disjointness from launch-id injectivity, a composed 32-lane store result and a write-through workgroup cache; two-cache broadcast-invalidation traffic; a directory with ownership transfer and sharer invalidation; relaxed/release/acquire/seq_cst store buffers; write-back dirty lines, eviction and FIFO request queues; an SLM bank-conflict/swizzle model; decoded block2d load/store forms, their parsed address operands, effective addresses, a tile-memory load/store semantics the `rN:M` register-window data regions with lane coverage of the accumulator block, the five plain loads feeding the DPAS A/B tiles under the flat view, the tile/window aliasing laws and the barrier placement versus all block memory operations the window/`readTileC` bridge for the accumulator loads and stores, the state-threaded 137-instruction load/store phase with its counter frame and the full load-DPAS-tail iteration | partial: no hardware address aliasing or arbitration/dual-port effects; the cache, store-buffer and bank models are separate; the tile memory abstracts swizzles and row geometry |
| P1 DPAS refinement | 49, 50, 79 (#81), 86 (#88), 99-101, 142, 150, 174, 176, 177, 179, 180, 181, 182, 184, 197, 201 | decoded `dpas.8x8`; `fmhaFp8Atom` 8x8x32 vs `tlaXeF16Atom` 8x16x16; atom counts 1 vs 2; packed A/B/C layouts, collision-free addresses and decoded register bases; value equality with one depth-32 slab, K=16 split, 2x1/2x2 tile composition and register-level execution at the decoded bases; a census of the 32 BF16 DPAS instructions in the real SYCL-TLA GEMM and register-level execution of each DPAS step, a two-step accumulation proof and a BF16-to-slab value bridge and packed-register half extraction and the full 32-step slab sum for both accumulator blocks, a BF16-decoded 32-step chain, the decoded mainloop block bounds, the classified mainloop schedule with the barrier after all DPAS and the unique back-edge at PC 1404, a refined per-dispatcher-class census with no unclassified statement, both accumulator blocks' stored values equal their ordered DPAS slab sums, the slab's exact-integer meaning below `2^32`, a ties-to-even rounding-aware accumulator (exact on the unit grid, a rounding counterexample on a coarser grid), the FP32 exponent-relative quantum with an exactness theorem below `2^24` and the rounding accumulator wired to the exact slab sum under that bound, the flat-view A/B operand-window bridge, the mainloop DPAS phase instantiation of the slab sum the plain mov/ALU/block2d forms of the prologue and epilogue, the unified per-instruction dispatcher over all classes (total on all 2252 statements), the predicate text of the 8 conditional comparisons with their gated flag write, the `bfn` and `send.gtwy` execution semantics, and the plain block2d loads whose `r64:16`/`r80:16`/`r96:16`/`r112:16`/`r30:31` windows cover every DPAS A/B base | addressed for the coded 8x8x32 layout and the real DPAS forms; the full 32-step sum and physical tile packing remain |
| P1 numerical semantics | 27-31, 43-56, 61, 80 (#82), 149, 156, 159, 164, 166, 170, 171, 172, 178, 229, 230 | fixed-point bounds, NaN payload propagation, `vstepIEEE` with `0 * inf = NaN`; exact-grid fp16 addition, ties-to-even and a single-rounding encode/decode path; total fp16 decode, signed zeros, subnormal crossings, the overflow threshold, NaN/Inf propagation and directed rounding with an exact overflow table; general per-binade RNE for every finite sum below the overflow threshold; sticky exception flags for the fp16 add path; a fused multiply-add with one RNE, ties-to-even and special-value flags; sticky per-lane flags folded over lanes and iterations; directed-rounding FMA with an exact overflow table; a BF16 bit decode and pair split for the SYCL-TLA DPAS sources | partial: stage 229 adds explicit FTZ/DAZ models, stage 230 exception masks and abstract trap delivery, stage 233 the architectural halting effect, and the before-rounding tininess convention is modelled with a counterexample against the after-rounding rule |
| P1 hardware conformance | 81 (#83), 231 | GPU vs `gemmDot`: `C00=-2 C11=-5 C6363=4 checksum=4294967290 bad=0`; add-one and vector-add runs; the SYCL-TLA GEMM is bit-equal to a CUTLASS device reference on hardware at four problem sizes (256x256x32, 256x256x64, 512x256x32, 128x128x64; `Disposition: Passed`), and a fresh dump of that binary reproduces the imported sha256 exactly (`Tools/conformance/sycl_tla_gemm.md`) | addressed at source level; the GEMM dump was compiled with a different compiler minor version; the SYCL-TLA GEMM has a bit-exact hardware run against its own reference |
| P2 complex kernels | 79 (#81), 82-85 (#84-#87), 99-102, 148, 150, 155, 163 | real FMHA DPAS decoded, packed and smoke-tested; real straight-line vector add end-to-end; E4M3 decode and an fp8 atom value path | open: full FMHA/SageAttention execution; the decoded atom, a T-step register-level mainloop and a zero-padded tail are modelled, but physical packing, masked/partial DPAS behavior and the rest of the kernel remain |

## Acceptance criteria

- Capture real unmodified IGC assembly: stages 62, 65, 82, 83.
- Record provenance and check the decoded program: hashes in the modules;
  `realAddOne_decoded_eq`, `realGemm_preamble_prefix`, `realVectorAddFlat_decoded_eq`.
- Execute with formal ISA semantics (address, predicates, memory, EOT/ret):
  `realAddOne_effect`, `realGemm_output`, `realVectorAdd_effect`.
- Memory safety, correct output, frame, race freedom, termination: the three
  effect theorems above, with alignment, bounds and distinct-address
  hypotheses stated explicitly.
- Reproducible hardware/model comparison and negative tests:
  `Tools/conformance/`, plus the decoder rejection theorems.
- Build and full axiom audit in CI, assumptions separate:
  `lake build Intel` (449 jobs) and `Tools/check_axioms.py --all`
  (4766 theorems, 2611 documented exceptions and **0
  native-certificate** theorems at stage 551; the audit fails on any new
  native certificate).
- Document the trusted base: below and in `Intel/README.md`.

## Trusted base

Transcribed, not derived from a formal IGC front end:

- the statement lists of the four real dumps, with their sha256 hashes and
  redacted platform/options lines;
- the `.decl` alias, type and element-count tables in `GemmReal`,
  `VectorAdd` and the add-one instance;
- the FMHA DPAS instruction and its operand types in `RealDpas`.

Parser/decoder scope:

- operands are parsed with structural `List Char` helpers; unsupported forms
  return `none`;
- M1-M8 and `_NM` masks are decoded into `Exec`; masked moves and the loop
  body's add/load/store have mask-aware execution (stages 141, 151);
- the scaled memory decoder accepts only the `0x4*index` form;
- the loop-back writeback packs dwords into `V0059`, while the body load reads
  qword lanes; `vaLoopLoopBack_dword_counterexample` shows the existing model
  does not literally identify the two views. Stage 160 adds an explicit
  `coalesceReg59` adapter and proves the literal second iteration; it does not
  change the raw semantics.

Model assumptions:

- word-addressed memory with aligned d32 accesses; byte memory is a separate
  refinement;
- per-lane distinct addresses for store frames and race freedom;
- SEND: fair completion, sample-at-issue, register-scoreboard wait, no token
  reuse while pending;
- DPAS: the 8x8x32 and 8x16x16 atom shapes and their K depths;
- numerics: the class model (`Fval`) with NaN payload propagation and
  `0 * inf = NaN`, not a full IEEE FMA.

SYCL-TLA stack assumptions (stages 174-224):

- tile memory is keyed by effective base address and carries one word per
  lane; swizzles, row/column geometry and partial tiles are abstracted
  (stage 200);
- a block2d data operand `rN:M` is a window of `M` eight-dword registers with
  lane `i` at `(N + i/8, i%8)` (stage 210);
- the DPAS C tile reads `rf (base+m) n`, the A tile `rf (base+k) m`, and the
  B tile `rf (base+n) (k)` with 16 depth elements per column; the `flat`
  register view `rf (r + e/8) (e%8)` connects the B layout to the physical
  windows (stages 176, 216);
- the DPAS slab is the Word-algebra `dpasSlab`; the BF16 bit decode is a
  separate bridge and the slab is not a full IEEE BF16 dot product
  (stages 174-184);
- `mach`/`macl` are the high/low 32 bits of the unsigned 64-bit product of
  the two sources; the 14 dump forms are address computations where signed
  and unsigned agree (stage 224);
- `sync.nop`, `sync.allrd` and `sync.bar` are no-ops in the TLA state
  semantics; the SLM/barrier ordering results (stages 139-169) are separate
  and not yet composed with the mainloop;
- conditional `cmp` gates the flag write on the guard flag (stage 222);
- `bfn` computes `(s0 &&& s1) ||| s2` or `s0 ||| s1 ||| s2` per element
  (stage 221), and `send.gtwy` appends to an abstract message log with the
  final `EOT` (stages 220-221).

Verified claims (SYCL-TLA stack): every one of the 2252 statements is decoded
(`realTlaGemm_decoded_all`, `realTlaGemm_classified`) and dispatched
(`realTlaGemm_step_total`); the mainloop's 32 DPAS instructions are exactly
`realTlaGemmDpas` and accumulate the ordered slab sum
(`mainloopDpasRun_acc0_sum`, `mainloopDpasRun_acc1_sum`); the accumulator
stores write that sum (`store21_dpas_sum`, `store25_dpas_sum`); the loop
counters and exit condition are `tlaTailLoop_continue`/`tlaTailLoop_exit`,
and the full three-phase loop is `mainloopLoopFull_continue`/
`mainloopLoopFull_exit`.

Logical axioms: `propext` and `Quot.sound` for the proofs; the documented
`Classical.choice` exceptions come from `String.toList` in the decoders and
from `Classical.choose` in the racing-store model.

## Remaining work

- masked/predicated loop vector add: predicate logic, both predicated `goto`s,
  the false-lane memory frame and generic mask laws are stages 130-151; the
  decoded PC 36-43 loop-back block and its value-level second iteration are
  stage 158. The dword/qword aliasing gap is bridged by the explicit
  coalescing adapter of stage 160, which proves the literal second-iteration
  store; a multi-iteration induction and the all-32-lane extension remain;
- FMHA/SageAttention execution: the 8x8x32 DPAS value path, the fp8 E4M3
  element path, one register-level DPAS step and a T-step register-level
  mainloop and a zero-padded tail are modelled (stages 142, 148, 150, 155,
  163); the SYCL-TLA physical tile packing is bridged by the flat register
  view and the A/B window loads (stages 216, 226), and hardware validation is
  stages 231-232; masked/partial DPAS behavior and the rest of the kernel
  remain;
- full IEEE semantics: stages 149, 156, 159 and 164 cover exact-grid fp16
  addition, ties-to-even, signed zeros, subnormal crossings, the overflow
  threshold, NaN/Inf propagation, directed rounding, general per-binade RNE
  sticky exception flags, sticky per-lane flag accumulation and a fused
  multiply-add and directed-rounding FMA; stage 229 adds explicit FTZ/DAZ
  models, stage 230 exception masks and abstract trap delivery, stage 233 the
  architectural halting effect, and the before-rounding tininess convention is
  modelled with a counterexample against the after-rounding rule; the FP32
  exponent-relative quantum and the rounding-aware DPAS accumulator are
  stages 236-238; hardware trap sequencing and timing remain;
- caches: stages 154, 157 and 162 model write-through caches with invalidate,
  broadcast traffic and a directory/ownership protocol; stage 167 models
  relaxed/release/acquire/seq_cst store buffers; stage 168 adds write-back
  dirty lines, eviction and request queues; stage 169 models SLM bank
  conflicts and XOR swizzling; the TLA tile and register-window aliasing laws
  are stage 227; hardware address aliasing and arbitration effects remain;
- SBID assignments are a documented transcription assumption (stage 147),
  because the dumps do not print the field;
- SYCL-TLA GEMM: all 2252 statements are decoded and classified (stages
  219-220, 239), the mainloop runs end-to-end with both accumulator sums and
  their stores (stages 200-241); the binary behind the four bit-exact hardware
  runs re-dumps to the imported sha256, and every problem size dispatches to
  that same kernel entry (stages 231-232, 243). The SBID field and the
  hardware FP32 product rounding remain.
- SYCL-TLA FMHA prefill: `Intel/FMHA_PREFILL_PROPOSAL.md` scopes the next
  kernel family. The prefill dump decodes 1813/1965 statements (92.3%) with
  the GEMM stack; the 152 unclassified forms (`sel`, negated `mad` sources,
  `math.exp`/`inv`, `sync.allwr` and five singletons) and the softmax,
  online-rescaling and causal-mask semantics are staged in the proposal.

## Stage index 137-172

| Stage | PR | Result |
| --- | --- | --- |
| 137 | #139 | memory effect through the decoded path |
| 138 | #140 | real P3/P6 guards from the decoded prefix |
| 139 | #141 | per-location visibility and release/acquire |
| 140 | #142 | PC 0 preamble and kernel effect from PC 0 |
| 141 | #143 | generic execution-mask laws |
| 142 | #144 | FMHA atom value refinement and tile composition |
| 143 | #145 | predicated lanes write nothing |
| 144 | #146 | reach `ret` with `halted = true` |
| 145 | #147 | global/SLM disjointness and workgroup barriers |
| 146 | #148 | grid-stride indices and store composition |
| 147 | #149 | SBID fields in an encoded descriptor |
| 148 | #150 | fp8 E4M3 decode for the FMHA atom |
| 149 | #151 | restricted IEEE fp16 addition rounding |
| 150 | #152 | register-level FMHA DPAS execution |
| 151 | #153 | mask-aware add/load/store for the loop body |
| 152 | #154 | cross-lane race freedom |
| 153 | #155 | composed 32-lane workgroup store result |
| 154 | #156 | write-through cache coherence |
| 155 | #157 | register-level T-step FMHA mainloop |
| 156 | #158 | fp16 special values and overflow |
| 157 | #159 | two-cache coherence traffic |
| 158 | #160 | decoded PC 36-43 loop-back block |
| 159 | #161 | directed fp16 rounding |
| 160 | #162 | dword/qword coalescing adapter |
| 161 | #163 | n-iteration grid-stride induction |
| 162 | #164 | directory/ownership coherence |
| 163 | #165 | FMHA tail and partial K |
| 164 | #166 | general fp16 round-to-nearest-even |
| 165 | #167 | review stage map refresh |
| 166 | #168 | fp exception flags |
| 167 | #169 | relaxed atomics and store buffers |
| 168 | #170 | write-back caches and request queues |
| 169 | #171 | SLM banks and swizzling |
| 170 | #172 | fp16 fused multiply-add |
| 171 | #173 | sticky per-lane flags |
| 172 | #174 | directed-rounding FMA |
| 173 | #175 | review stage map refresh |
| 174 | #176 | real SYCL-TLA GEMM import |
| 175 | #177 | total decoder for the SYCL-TLA dump |
| 176 | #178 | register-level execution of the SYCL-TLA DPAS chain |
| 177 | #179 | composing two SYCL-TLA DPAS steps |
| 178 | #180 | BF16 source decode |
| 179 | #181 | BF16 values in the DPAS slab |
| 180 | #182 | packed BF16 register halves |
| 181 | #183 | the full 32-step DPAS sum |
| 182 | #184 | the second accumulator |
| 183 | #185 | census of the predicated forms |
| 184 | #186 | the DPAS chain over BF16 values |
| 185 | #187 | decoding the predicated moves |
| 186 | #188 | executing the predicated moves |
| 187 | #189 | sequencing moves and the entry effect |
| 188 | #190 | decoding the predicated ALU forms |
| 189 | #191 | executing the prologue ALU |
| 190 | #192 | ALU parsed/rejected census |
| 191 | #193 | all ALU destinations |
| 192 | #194 | more register-destination ALU ops |
| 193 | #195 | multi-bank ALU state |
| 194 | #196 | block2d memory forms |
| 195 | #197 | control and scoreboard forms |
| 196 | #198 | control-flow targets |
| 197 | #199 | mainloop bounds |
| 198 | #200 | mainloop block census |
| 199 | #201 | block2d address operands |
| 200 | #202 | block2d address semantics |
| 201 | #203 | mainloop operand-window loads |
| 202 | #204 | mainloop DPAS phase |
| 203 | #205 | mainloop schedule |
| 204 | #206 | loop-tail counters |
| 205 | #207 | loop-exit comparison |
| 206 | #208 | loop tail |
| 207 | #209 | loop iteration |
| 208 | #210 | mainloop iteration |
| 209 | #211 | loop structure and mainloop iteration |
| 210 | #212 | block2d register windows |
| 211 | #213 | accumulator window bridge |
| 212 | #214 | stored accumulator is the DPAS sum |
| 213 | #215 | mainloop load/store phase |
| 214 | #216 | full mainloop iteration |
| 215 | #217 | full mainloop loop |
| 216 | #218 | A/B operand windows |
| 217 | #219 | prologue and epilogue census |
| 218 | #220 | plain instruction forms |
| 219 | #221 | conditional comparisons |
| 220 | #222 | bit-field/message forms; full coverage |
| 221 | #223 | bit-field and message execution |
| 222 | #224 | gated conditional comparisons |
| 223 | #225 | unified instruction dispatcher |
| 224 | #226 | 64-bit multiply high/low |
| 225 | #227 | trusted-base consolidation |
| 226 | #228 | mainloop loads feed the DPAS operands |
| 227 | #229 | aliasing laws |
| 228 | #230 | barrier placement |
| 229 | #231 | FTZ and DAZ |
| 230 | #232 | trap delivery and exception masks |
| 231 | #233 | SYCL-TLA GEMM hardware conformance |
| 232 | #234 | assembly provenance re-check |
| 233 | #235 | trap halting semantics |
| 234 | #236 | DPAS slab exact-integer meaning |
| 235 | #237 | SYCL-TLA conformance matrix |
| 236 | #238 | rounding-aware DPAS accumulation |
| 237 | #239 | FP32 exponent-relative rounding |
| 238 | #240 | DPAS accumulator with FP32-quantum rounding |
| 239 | #241 | refined instruction classification |
| 240 | #242 | jump predicate evaluation |
| 241 | #243 | second accumulator block output store |
| 242 | #244 | remaining-work review pass |
| 243 | #245 | one kernel entry for the whole conformance matrix |
| 244 | #246 | verification visualization |
| 245 | #247 | fix the accumulator store docstring |
| 246 | #248 | FMHA prefill gap analysis and proposal |
| 247 | #251 | FMHA prefill dump coverage |
| 248 | #252 | negated sources and `.v` immediates |
| 249 | #254 | the select instruction |
| 250 | #255 | plain `cmp`, `not` and the `bfn` mux |
| 251 | #256 | `sync.allwr` waits |
| 252 | #257 | `math.exp` and `math.inv` |
| 253 | #258 | row softmax algebra |
| 254 | #259 | online softmax invariant |
| 255 | #260 | causal mask |
| 256 | #261 | FMHA DPAS atoms |
| 257 | #262 | PV chain and epilogue ratio |
| 258 | #263 | verification summary and FMHA page |
| 259 | #265 | QK^T chain composition |
| 260 | #266 | RNE FP32 -> BF16 conversion |
| 261 | #267 | total classification and execution |
| 262 | #268 | PV phase census |
| 263 | #269 | pipeline order |
| 264 | #270 | verification-scope correction |
| 265 | #271 | RNE structural bound |
| 266 | #272 | packed-BF16 DPAS atom semantics |
| 267 | #273 | LSE model support |
| 268 | #274 | BF16 operand check |
| 269 | #275 | PV load -> BF16 operand bridge |
| 270 | #276 | the FMHA prefill LSE dump |
| 271 | #277 | measured MUFU samples |
| 272 | #278 | hardware conformance breadth |
| 273 | #279 | physical 8x8x16 BF16 layout |
| 274 | #280 | PV V-load coverage |
| 275 | #281 | V-window persistence |
| 276 | #282 | block2d region semantics |
| 277 | #283 | concrete V dataflow |
| 278 | #284 | Q-side A-row feeds |
| 279 | #285 | QK K-tile coverage |
| 280 | #286 | high QK A bases |
| 281 | #287 | P conversion is round-half-up, not RNE |
| 282 | #288 | the add-0x8000 instruction |
| 283 | #289 | 16-bit word view |
| 284 | #290 | control-flow census |
| 285 | #291 | the KV-tile loop |
| 286 | #292 | the loop tail |
| 287 | #293 | loop counter and bound |
| 288 | #294 | the loop's initial counter |
| 289 | #295 | half-ulp core bound |
| 290 | #296 | `join` reconvergence |
| 291 | #297 | P `:uw` repack window |
| 292 | #298 | word-move dispatcher |
| 293 | #299 | repacked dwords through `readA16` |
| 294 | #300 | first PV atom over the repacked window |
| 295 | #301 | every PV A window |
| 296 | #302 | half-up provenance of the repack sources |
| 297 | #303 | the loaded V window at `r30` |
| 298 | #304 | exponent-scaled half-ulp bound |
| 299 | #305 | FP32 word-level half-ulp bound |
| 300 | #306 | the machine `add 0x8000` |
| 301 | #307 | subnormal half-ulp bound |
| 302 | #308 | Infinity and NaN edge cases |
| 303 | #309 | last-writer provenance of the P window |
| 304 | #310 | coordinates of the non-half-up A words |
| 305 | #311 | sources of the 32 half-up adds |
| 306 | #312 | full producer census of the half-up block |
| 307 | #313 | producer chain of the A window |
| 308 | #314 | parsed exp producers |
| 309 | #315 | exp -> add -> repack value chain |
| 310 | #316 | generic chain and instances |
| 311 | #317 | simple-chain census |
| 312 | #318 | mad value chain |
| 313 | #319 | add-depth census |
| 314 | #320 | consolidated status |
| 315 | #321 | first depth-2 value chain |
| 316 | #322 | spill/reload provenance |
| 317 | #323 | global register-view layer |
| 318 | #324 | short-window flat/global bridge |
| 319 | #325 | 16-lane divergence |
| 320 | #326 | causal LSE conformance |
| 321 | #327 | KV-loop iteration count |
| 322 | #328 | physical pv98 group over repacked A |
| 323 | #329 | generic PV group over repacked A |
| 324 | #330 | all B-above PV groups |
| 325 | #331 | B=30 atoms in the V state |
| 326 | #332 | mixed PV groups |
| 327 | #333 | the whole PV phase |
| 328 | #334 | the PV phase under the V load |
| 329 | #335 | the PV phase at the word level |
| 330 | #336 | row-19 double-add chains |
| 331 | #337 | the audit reads every report |
| 332 | #338 | kernel-checked word-bit algebra |
| 333 | #339 | row-23/26/28 depth-2 chains |
| 334 | #340 | row-16 depth-2 chains |
| 335 | #341 | row-29 packed-dword words |
| 336 | #342 | depth-3 chains |
| 337 | #343 | first depth-1 move-plus-add clusters |
| 338 | #344 | rows-18/20/22/24 clusters |
| 339 | #345 | rows-25/30 clusters |
| 340 | #346 | two-move fragments at r14/r16 |
| 341 | #347 | A-window closure census |
| 342 | #348 | exp-1375 residual words |
| 343 | #349 | exp-1332 residual words |
| 344 | #350 | exp-1308/1327 residual words |
| 345 | #351 | PC 1367 load words |
| 346 | #352 | loop-carried tile accumulator |
| 347 | #353 | rescale telescoping |
| 348 | #354 | KV loop unrolling into the fold |
| 349 | #355 | KV loop counter sequence |
| 350 | #356 | kernel-checked rounded-significand bound |
| 351 | #357 | kernel-checked exponent-carry case split |
| 352 | #358 | kernel-checked half-ulp rounding core |
| 353 | #359 | FP32 field accessors |
| 354 | #360 | kernel-checked NaN special case |
| 355 | #361 | kernel-checked packed-half roundtrips |
| 356 | #362 | kernel-checked loop guard, packing and word views |
| 357 | #363 | kernel-checked RNE BF16 conversion |
| 358 | #364 | kernel-checked FP32 half-ulp chain; native certificates cleared |
| 359 | #365 | native-certificate-free audit enforcement |
| 360 | #366 | FMHA scheduler enumeration contract |
| 361 | #367 | Individual scheduler coordinate map |
| 362 | #368 | scheduler KV-tile count and loop bound |
| 363 | #369 | closed value coverage of the A window |
| 364 | #370 | the 256x256 scheduler instance |
| 365 | #371 | persistent prefill scheduler path |
| 366 | #372 | persistent launch-start remainder |
| 367 | #373 | explicit launch bridge |
| 368 | #374 | B70 dump identity and Individual zero-start bridge |
| 369 | #375 | first prologue launch-register writes |
| 370 | #376 | final loop-entry writes and source-register bridge |
| 371 | #377 | Individual-path inputs and the cache-tile entry |
| 372 | #378 | the cache-relative-start branch |
| 373 | #379 | the Q-tile early guard |
| 374 | #380 | the one-head launch path to the Q guard |
| 375 | #381 | the pre-loop guard |
| 376 | #382 | the accumulator zero-fill census |
| 377 | #383 | running the zero-fill |
| 378 | #384 | the masked-score select |
| 379 | #385 | the mask broadcast |
| 380 | #386 | the row max and running max |
| 381 | #387 | the final sum and reciprocal |
| 382 | #388 | the epilogue normalization |
| 383 | #389 | the epilogue O stores |
| 384 | #390 | the normalized O value |
| 385 | #391 | the generic output store window |
| 386 | #392 | the LSE log value |
| 387 | #393 | the final LSE store |
| 388 | #394 | the LSE input reciprocal |
| 389 | #395 | the LSE combination and first store |
| 390 | #396 | consolidated stage 371-389 coverage |
| 391 | #397 | the LSE software log2 anchors |
| 392 | #398 | the LSE log2 Horner chain |
| 393 | #399 | the software log2 contract boundary |
| 394 | #400 | scalar float ALU scope correction |
| 395 | #401 | the FP32 scalar ALU plan |
| 396 | #402 | the FP32 decode classes |
| 397 | #403 | the FP32 multiply significand |
| 398 | #404 | the FP32 rounded multiply core |
| 399 | #405 | the FP32 significand range |
| 400 | #406 | the FP32 normal encoder |
| 401 | #407 | the FP32 encoder roundtrip |
| 402 | #408 | the FP32 multiply result composition |
| 403 | #409 | the FP32 product decode |
| 404 | #410 | consolidated FP32 multiply phase |
| 405 | #411 | the FP32 value domain |
| 406 | #412 | the FP32 half-ulp bound and concrete tests |
| 407 | #413 | the 1.5 x 2.0 rounding check |
| 408 | #414 | binade and sign checks |
| 409 | #415 | the 24-bit shift exponent fix |
| 410 | #416 | the FP32 value-level checks |
| 411 | #417 | the FP32 value error |
| 412 | #418 | the signed FP32 value |
| 413 | #419 | the FP32 scalar ALU model |
| 414 | #420 | finite-normal FP32 addition |
| 415 | #421 | finite-normal FP32 FMA and the concrete ALU model |
| 416 | #422 | the softmax denominator add |
| 417 | #423 | all 76 epilogue normalization muls |
| 418 | #424 | LSE MUFU specs and log2 anchors |
| 419 | #425 | the LSE mad-move-store composition |
| 420 | #426 | the LSE Horner chain under the concrete model |
| 421 | #427 | the accumulated LSE Horner error |
| 422 | #428 | the software-log2 float path and immediate parsing |
| 423 | #429 | LSE control predicates and data sites |
| 424 | #430 | the LSE exponent select chain |
| 425 | #431 | the state-threaded LSE software-log2 chain |
| 426 | #432 | the LSE output chain |
| 427 | #433 | the full LSE chain, PC 1940-1979 |
| 428 | #434 | the LSE inv/branch prefix, PC 1940-1944 |
| 429 | #435 | model-aware LSE runner composition |
| 430 | #436 | generic full-run composition |
| 431 | #437 | the single-run LSE chain |
| 432 | #438 | generic O-store FP32 value bound |
| 433 | #439 | epilogue O-store normalization coverage |
| 434 | #440 | the complete epilogue normalization table |
| 435 | #441 | per-entry FP32 value laws for all 128 muls |
| 436 | #442 | normalization mul ordering |
| 437 | #443 | the normalization execution list |
| 438 | #444 | the first epilogue window, end to end |
| 439 | #445 | the second epilogue window, end to end |
| 440 | #446 | the remaining fourteen epilogue windows, end to end |
| 441 | #447 | the full 128-mul normalization run |
| 442 | #448 | epilogue store windows, from registers to memory |
| 443 | #449 | the sixteen epilogue store PCs |
| 444 | #450 | the epilogue PC-range census |
| 445 | #451 | the IEEE-class FP32 multiply |
| 446 | #452 | frames for the epilogue housekeeping instructions |
| 447 | #453 | the float-aware epilogue step |
| 448 | #454 | the PC-ordered epilogue runner |
| 449 | #455 | the mul-PC program-order run |
| 450 | #456 | housekeeping preserves the data registers |
| 451 | #457 | protected-register frames and table-order facts |
| 452 | #458 | window store bounds at the actual instructions |
| 453 | #459 | window frames for the program-order run |
| 454 | #460 | the first window store in program order |
| 455 | #461 | all window stores in program order |
| 456 | #462 | the invalid flag of the class multiply |
| 457 | #463 | full-prefix window stores |
| 458 | #464 | finite-product overflow in the class multiply |
| 459 | #465 | state effects of the epilogue instruction classes |
| 460 | #466 | state congruence for state-only steps |
| 461 | #467 | store erasure for the epilogue run |
| 462 | #468 | piece-level state-only censuses |
| 463 | #469 | insertion and filter machinery for the true prefix |
| 464 | #470 | the true-prefix window stores |
| 465 | #471 | totality of the ALU opcode tables |
| 466 | #472 | totality of the state-threaded ALU steps |
| 467 | #473 | epilogue verification status report |
| 468 | #475 | per-class totality of the epilogue step |
| 469 | #476 | range-level totality of the epilogue step |
| 470 | #477 | run existence for the true-prefix window stores |
| 471 | #478 | subnormal-value arithmetic |
| 472 | #479 | variable-shift round-to-nearest-even |
| 473 | #480 | exactness and bracketing for the subnormal rounding |
| 474 | #481 | half-quantum error of the subnormal rounding |
| 475 | #482 | the subnormal multiply result on the 2^-149 grid |
| 476 | #483 | the subnormal multiply value bound |
| 477 | #484 | the FTZ flush layer |
| 478 | #485 | flags of the subnormal multiply |
| 479 | #486 | DAZ operand composition |
| 480 | #487 | the FTZ-flushed subnormal multiply result |
| 481 | #488 | rational sum error accumulation |
| 482 | #489 | dot-product half-ulp bound |
| 483 | #490 | the class-aware FP32 value |
| 484 | #491 | PV dot-product bound with FTZ weights |
| 485 | #492 | rational absolute-value bounds |
| 486 | #493 | softmax normalization bound |
| 487 | #494 | weighted-sum error composition |
| 488 | #495 | score-to-exp error propagation |
| 489 | #496 | end-to-end attention row output bound |
| 490 | #497 | QK-fed attention row bound |
| 491 | #498 | signed weighted-sum error |
| 492 | #499 | end-to-end PV term bound |
| 493 | #500 | end-to-end PV row bound |
| 494 | #501 | the mixed subnormal-times-normal product |
| 495 | #502 | mixed product value scaling identities |
| 496 | #503 | the mixed product half-ulp value bound |
| 497 | #504 | normal multiply flags |
| 498 | #505 | the subnormal-times-subnormal product |
| 499 | #506 | sub-subnormal product value scaling identities |
| 500 | #507 | the sub-subnormal product half-ulp value bound |
| 501 | #508 | FP32 model status report |
| 502 | #509 | epilogue reciprocal gluing |
| 503 | #510 | the FMHA DPAS phase chain |
| 504 | #511 | the FMHA DPAS slab-value chain |
| 505 | #512 | the phase runner meets the general DPAS chain |
| 506 | #513 | phase-interleaved DPAS sums |
| 507 | #514 | the QK phase instantiation |
| 508 | #515 | the PV phase instantiation |
| 509 | #516 | schedule-gap censuses between the QK^T and PV phases |
| 510 | #517 | FMHA prefill verification status report |
| 511 | #518 | the exp block's register footprint |
| 512 | #519 | the `r14` exp-chain readers among the PV atoms |
| 513 | #520 | the exp-chain moves are prefill repack moves |
| 514 | #521 | whitespace maintenance for the text checks |
| 515 | #522 | completing the text-check cleanup |
| 516 | #523 | the first epilogue window's value error |
| 517 | #524 | the second epilogue window's value error |
| 518 | #525 | the remaining epilogue windows' value errors |
| 519 | #526 | the full normalization run's lane error |
| 520 | #527 | the PV interleaving census |
| 521 | #528 | the QK interleaving census |
| 522 | #529 | the QK-to-PV transition census |
| 523 | #530 | the P window's source provenance |
| 524 | #531 | the PV rescale table |
| 525 | #532 | the PV rescale run |
| 526 | #533 | the exp block's operand index |
| 527 | #534 | the half-up add block |
| 528 | #535 | the masked-score select block |
| 529 | #536 | the P value chain |
| 530 | #537 | the recorded P chains |
| 531 | #539 | the window views of the 16 lanes |
| 532 | #540 | the split convention on the epilogue window |
| 533 | #541 | the split convention on every epilogue window |
| 534 | #542 | the flat bridge and the r4 correction |
| 535 | #543 | the PV slabs survive the rescales |
| 536 | #544 | the scaled-accumulation closed form |
| 537 | #545 | the error-bounded rolling accumulator |
| 538 | #546 | the flat view of the split encoding |
| 539 | #547 | the remaining V-tile reloads |
| 540 | #548 | verification status refresh |
| 541 | #549 | the per-block slab structure |
| 542 | #550 | the per-block atom program counters |
| 543 | #551 | the P chain in the flat view |
| 544 | #552 | the P chains with their registers |
| 545 | #553 | count-generic load windows |
| 546 | #554 | the QK A-window tiling |
| 547 | #555 | the QK B-window tiling |
| 548 | #556 | the base-22 B tile and the base-30 gap |
| 549 | #557 | the base-30 B tile for the eight-deep read |
| 550 | #558 | per-register coverage of the PV rescales |
| 551 | #559 | the block-106 PV schedule instance |

The stack is intentionally one PR per stage (#64-#559), as requested. The
review's consolidation suggestion is left as a merge/upstreaming decision.
