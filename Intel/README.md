# Intel GPU semantic core

A staged Lean verification effort toward a SYCL-TLA GEMM kernel. Stage 1 built
the ISA core; later stages add the GEMM spec, the IGC parser, tiling, SLM,
DPAS, the SYCL-TLA instance, the numeric layer and the fp16 encoding. The
roadmap at the end lists all 54 stages.

## Audited headline theorems

`python3 Tools/check_axioms.py --md` regenerates this table. It is a curated
subset — one headline per layer — not every stage, and the numbers are table
entries, not stage numbers. The full sweep is `--all`, which reports three
categories: the allowed kernel axioms (`propext`, `Quot.sound`), documented
extra dependencies (all `Classical.choice`, from string and `decide`
evaluation), and `bv_decide` native certificates. The last group is printed
as `NATIVE:` lines and fails the audit by default; `--allow-native` downgrades
it to a trusted-base report for legacy inspection.

| # | Module | Headline theorem | Axioms |
|---|---|---|---|
| 1 | `Intel.AddOne` | `core_correct` | Quot.sound, propext |
| 2 | `Intel.Gemm` | `gemmRun_acc` | propext |
| 3 | `Intel.GemmBody` | `gemmBody_correct` | Quot.sound, propext |
| 4 | `Intel.Examples.GemmLoopDecoded` | `decode_gemmLoop` | Classical.choice |
| 5 | `Intel.GemmControl` | `gemmBodyD_correct` | Quot.sound, propext |
| 6 | `Intel.GemmLoop` | `dotProgram_correct` | Quot.sound, propext |
| 7 | `Intel.Address` | `gemmMemoryBody_correct` | Quot.sound, propext |
| 8 | `Intel.GemmMemoryLoop` | `mProgram_correct` | Quot.sound, propext |
| 9 | `Intel.GemmMatrix` | `mProgram_matrix` | Quot.sound, propext |
| 10 | `Intel.GemmTiling` | `gemmSpecW_of_tiles` | Quot.sound, propext |
| 11 | `Intel.GemmScheduler` | `mem_tileSchedule_of_lt` | Quot.sound, propext |
| 12 | `Intel.GemmScheduleProof` | `gemmSpecW_of_schedule` | Quot.sound, propext |
| 13 | `Intel.GemmSlm` | `gemmTile_slm_correct` | Quot.sound, propext |
| 14 | `Intel.GemmSlmCompute` | `gemmTile_executed` | Quot.sound, propext |
| 15 | `Intel.Dpas` | `dpasRun_correct` | Quot.sound, propext |
| 16 | `Intel.GemmDpasLoop` | `dpasProg_correct` | Quot.sound, propext |
| 17 | `Intel.TlaInstance` | `tlaXeF16_gemm_spec` | Quot.sound, propext |
| 18 | `Intel.DpasAtom` | `dpasSlab_two_atoms` | Quot.sound, propext |
| 19 | `Intel.DpasMask` | `tlaXeF16_gemm_spec_tail` | Quot.sound, propext |
| 20 | `Intel.Epilogue` | `gemmTile_end_to_end` | Quot.sound, propext |
| 21 | `Intel.EpilogueLd` | `epilogueLd_correct` | Quot.sound, propext |
| 22 | `Intel.EpilogueFrame` | `epilogueLd_frame` | Quot.sound, propext |
| 23 | `Intel.SharedBuffer` | `writeTiles_frame` | Quot.sound, propext |
| 24 | `Intel.SharedBuffer` | `separated_of_width` | Quot.sound, propext |
| 25 | `Intel.SharedBuffer` | `writeTiles_block` | Quot.sound, propext |
| 26 | `Intel.GemmAssembly` | `tlaXeF16_gemm_executed` | Quot.sound, propext |
| 27 | `Intel.Staging` | `stageSlab_correct` | Quot.sound, propext |
| 28 | `Intel.Mainloop` | `mainloop_correct` | Quot.sound, propext |
| 29 | `Intel.LaneStaging` | `laneBlock_value` | Quot.sound, propext |
| 30 | `Intel.Interleaved` | `copyInterleaved_value` | Quot.sound, propext |
| 31 | `Intel.InterleavedLanes` | `lane_mod` | Quot.sound, propext |
| 32 | `Intel.TilePipeline` | `mainloop_epilogue` | Quot.sound, propext |
| 33 | `Intel.Numeric` | `maccDot_error` | Quot.sound, propext |
| 34 | `Intel.Rounding` | `truncDot_error` | Quot.sound, propext |
| 35 | `Intel.RoundingNearest` | `roundDot_error` | Quot.sound, propext |
| 36 | `Intel.RoundingEven` | `evenDot_error` | Quot.sound, propext |
| 37 | `Intel.NumericBridge` | `wpDot_error` | Quot.sound, propext |
| 38 | `Intel.Exactness` | `evenDot_exact_on_grid` | Quot.sound, propext |
| 39 | `Intel.Fp16Shape` | `fp16_grid_exact_of_exp` | Quot.sound, propext |
| 40 | `Intel.Fp16Bits` | `fp16_bits_exact` | Quot.sound, propext |
| 41 | `Intel.Fp16Value` | `foldVal_fin` | propext |
| 42 | `Intel.Fp16Scaled` | `scaled_normal` | Quot.sound, propext |

## Assumption ledger

Every claim in this file is relative to these assumptions. Each is stated in
code and, where possible, exercised by an executable check; nothing here rests
on a silent assumption.

1. **Memory model** — word-addressed, modelled `d32` accesses 4-byte aligned.
   `Intel/Asm.lean` states the abstraction and takes alignment as an explicit
   precondition; stage 60 collects the store/load laws every frame argument
   needs (`Intel/MemoryLaws.lean`). Discharged in part — byte-level addressing
   and endianness are not modelled.
2. **Lane dimension** — the machines are scalar. Stage 59 adds a SIMD layer
   (`Intel/Simd.lean`): per-lane scalar states plus a mask, with predication
   (`simdRun`), and `add_one_simd` lifting the stage-1 proof to every active
   lane. Discharged in part — GRF regions and sub-group packing are not
   modelled.
3. **Uniform control flow** — `Intel/WControl.lean` gets it for free via a
   single predicate. Stage 58 states what it buys (`Intel/Divergence.lean`): a
   barrier retires only when every lane has parked, so one diverged lane leaves
   the workgroup stuck. Discharged in part — the hazard is proved, the masks
   themselves are not modelled.
4. **SLM visibility** — `Intel/Slm.lean` makes writes visible at retire, so the
   barrier only orders phases there. Stage 55 adds the minimal hazard model
   (`Intel/SlmLatency.lean`) and proves the barrier is *necessary*: reading
   before it sees stale data. Discharged in part — write latency is a single
   pending buffer, not a pipeline.
5. **DPAS as a tile operation** — `Intel/Dpas.lean`. Discharged in part by
   stage 49: a depth-`d` slab is a chain of atom-depth instructions over
   shifted operands (`dpasSlab_split`, `dpasSlab_two_atoms`), so the tile
   operation is a composition rather than a primitive. Register-file dispatch
   itself is still not modelled.
6. **Tile shape** `256 x 256 x 32` with an `8 x 16 x 16` atom, taken from the
   upstream Xe GEMM configuration. `Intel/TlaInstance.lean`. Re-check if
   upstream changes.
7. **Accumulator rounding** — nearest, ties to even, on the accumulator
   quantum. `Intel/NumericBridge.lean` (`hstep`). Discharged on a shared grid
   (stage 34); bounded by `n * (q / 2)` off it (stages 30-32).
8. **Staging** — **discharged in both shapes**. Block distribution: stage 37.
   Interleaved: `copyInterleaved` (stage 50), residue-class disjointness
   (stage 51), and full slab coverage `lanesInterleaved_covers` (stage 57).
9. **fp16 classes** — **discharged**. NaN carries a payload with a stated
   propagation rule (`Fp16Value.lean`, stage 61); infinities carry a sign and
   follow the same-sign/opposite-sign rule (stage 44); subnormals are values in
   units of `2 ^ -24` (stage 46) tied to the numeric scale (stage 56).

10. **Transcription fidelity** — `Intel/Examples/RealAddOne.lean` is a hand
    transcription of a real IGC dump (sha256 `1a4889be…`), not a parsed one.
    The correspondence is checked by comparing the module against the quoted
    dump; a parser is what stage 63 starts to build. The dump's platform line
    and build-option string name a product and are redacted.

Assumption 7 is the one with real numeric content, and it is the one that has
been reduced furthest: on a shared quantization grid the rounding is the
identity (stage 34), so exactness holds outright; off the grid the error is
bounded by `n * (q / 2)` (stages 30-32).

`python3 Tools/check_axioms.py --all` audits **every** theorem in every Intel
module — 200 of them — and `.github/workflows/build.yml` runs that on every push
and pull request. The curated default (one headline per stage) is the quick
check; `--all` is the gate.

## What is modeled (stage 1)

- Word-addressed global memory (one 32-bit word per address).
- 32-bit data registers and 64-bit address registers.
- `load.ugm.d32.a64`, `add`, `store.ugm.d32.a64`, and EOT.
- The modeled `d32` accesses assume 4-byte alignment.

## What is proved

`IntelGpu.core_correct`:

```lean
theorem core_correct (s : State) (addr : Addr) (v : Word)
    (h : AddOnePre s addr v) : AddOnePost s (run s core) addr v
```

For one lane: if the address register holds `addr` and the old word at that
address is `v`, the core sequence halts, writes `v + 1`, and leaves every
other word unchanged.

`#print axioms IntelGpu.core_correct` reports only `[propext, Quot.sound]`;
there is no `sorryAx` and no `bv_decide` certificate axiom.

## Stage 2: GEMM specification

`Intel/Gemm.lean` adds the exact integer GEMM loop invariant:

```lean
def dot (A B : Nat → Nat → Int) (i j : Nat) : Nat → Int
theorem gemmRun_acc ... : (gemmRun A B i j n).acc = dot A B i j n
def GemmSpec (A B C : Nat → Nat → Int) (M N K : Nat) : Prop
```

`#print axioms IntelGpu.gemmRun_acc` reports only `[propext]`. This is the
spec/loop layer.

## Stage 3: GEMM loop body

`Intel/GemmBody.lean` adds `mul`/`add` to the core and proves one straight-line
IGC-style body iteration:

```lean
theorem gemmBody_correct ... :
    let s' := run s gemmBody
    s'.regs 4 = sum + a * b ∧ s'.mem = s.mem ∧ s'.halted = s.halted
```

This is one lane; SIMD masks, loop control, pointer increment, and the
SYCL-TLA tile/DPAS kernel are later stages.

## Stage 4: IGC syntax/parser

`Intel/Syntax.lean` defines a raw IGC `Stmt`/`Program` syntax.
`Tools/parse_igc.py` parses a canonical GEMM loop-body fixture into
`Intel/Examples/GemmLoop.lean`, and `--check` verifies the generated file is
current. Operands remain raw strings; decoding is the next stage.

## Stage 16: SLM staging and workgroup barriers

`Intel/Slm.lean` adds a two-lane workgroup machine over word-indexed global
memory plus shared local memory:

```lean
structure WState where
  lanes : Nat → Lane   -- regs, global pointer, SLM pointer, done
  mem : Nat → Word
  slm : SLM
  phase : Nat
```

`barrier` retires only when no lane has finished early (`barrierOK`) and bumps
`phase`; a lane that already executed `eot` leaves the barrier stuck, which is
the modeled deadlock symptom for divergent exit.

`Intel/GemmSlm.lean` uses GEMM as the worked example. Lane 0 stages A row 0
into SLM words `[0, K)`, lane 1 stages A row 1 into `[K, 2K)`, the workgroup
hits a barrier, and the compute phase reads the staged tile:

```lean
theorem stageProg_correct ... : StageInv K K mem (wrun s (stageProg K))
theorem stageBarrier_correct ... :
    let s' := wrun s (stageProg K ++ [.barrier])
    s'.phase = 1 ∧ s'.mem = mem ∧ ...   -- staged tile readable by the group
theorem lane0_reads_lane1 ...           -- lane 0 reads lane 1's staged row
theorem gemmTile_slm_correct ... :
    ∀ l < 2, dotRange (fun t => s'.slm (l * K + t)) (fun t => B t 0) 0 K =
      dotMat A B l 0 K
```

`#print axioms` on each of these reports only `[propext, Quot.sound]`.

## Stage 17: workgroup control flow and the SLM compute loop

`Intel/WControl.lean` adds a pc-based program layer over the stage-16 machine:

```lean
inductive CInstr where
  | w (i : WInstr)
  | cmpGe (K : Nat)
  | incK
  | jmpiIf (target : Nat)
  | jmpi (target : Nat)
```

Control flow is uniform across the workgroup (one `pred`, one `k`), which is
the lockstep requirement a barrier already imposes; per-lane masks are a later
refinement.

`Intel/GemmSlmCompute.lean` runs the compute phase for real. `computeProg K`
loads A from the lane's SLM slot, loads the B column from global memory,
multiplies, accumulates into register 4, advances both pointers and the shared
counter, and branches while `k < K`:

```lean
theorem dotRange_add_last ...        -- loop appends one term per iteration
theorem dotRange_eq_dotMatFrom ...   -- loop sum agrees with the spec
theorem computeProg_correct ... :
    let s' := crun (computeProg K) (10 * K + 3) s
    s'.halted = true ∧ s'.w.phase = 1 ∧
      ∀ l < 2, (s'.w.lanes l).regs 4 = dotMat A B l 0 K
theorem gemmTile_executed ... :      -- staging + barrier + loop, end to end
    fin.halted = true ∧ fin.w.phase = 1 ∧
      ∀ l < 2, (fin.w.lanes l).regs 4 = dotMat A B l 0 K
```

`#print axioms` on each of these reports only `[propext, Quot.sound]`.

## Stage 18: DPAS / XMX tiled accumulation

`Intel/Dpas.lean` models the XMX systolic instruction. One `dpas` updates a
whole output tile:

```
C[m][n] += Σ_{k < d} A[k][m] * B[k][n]
```

with systolic depth `d` (`systolicDepth = 8` on Xe-HPC). A GEMM tile of depth
`K` is `T = K / d` instructions, each fed the next depth slab:

```lean
def dpasSlab ...                    -- systolic dot over one slab
def dpas (d) (A B) (C) ...          -- one instruction
def dpasRun ... (T) (C) ...         -- T back-to-back instructions
theorem dotMatFrom_append ...       -- split the spec at a depth boundary
theorem dpasSlab_eq_dotMatFrom ...  -- one slab is a slice of the spec
theorem dpasRun_correct ... :
    dpasRun A B i j d T (fun _ _ => 0) m n = dotMat A B (i + m) (j + n) (T * d)
theorem dpasRun_systolic ...        -- the depth-8 specialization
```

`Intel/GemmDpasLoop.lean` makes it executable. `dpasProg T` is the mainloop
(`cmpGe`, `jmpiIf`, load A slab, load B slab, `dpas`, `incT`, `jmpi`), and

```lean
theorem dpasProg_correct ... :
    let s' := xrun ... (dpasProg T) (7 * T + 3) s
    s'.halted = true ∧
      ∀ m n, s'.acc m n = dotMat Ag Bg (i + m) (j + n) (T * d)
```

The depth remainder (`K` not a multiple of `d`) is handled at the kernel
instance stage, where the last slab is masked.

`#print axioms` on each of these reports only `[propext, Quot.sound]`.

## Stage 19: SYCL-TLA Xe GEMM instance

`Intel/TlaInstance.lean` pins the shape of the Xe DPAS GEMM in SYCL-TLA,
taken from `test/unit/gemm/device/default_gemm_configuration.hpp`:

```
using TileShape = Shape<_256, _256, _32>;
using TiledMma  = TiledMMAHelper<MMA_Atom<XE_8x16x16_F32F16F16F32_TT>, ...>::TiledMMA;
```

so a workgroup tile is `256 x 256` with K tile `32`, and an atom is `8 x 16`
with depth `16` (two atoms deep per K tile).

```lean
def tlaXeF16 : TlaShape          -- 256 x 256 x 32, atom 8 x 16 x 16
theorem tlaXeF16_mAtoms ...      -- 256 = 32 * 8
theorem tlaXeF16_nAtoms ...      -- 256 = 16 * 16
theorem tlaXeF16_kAtoms ...      -- 32 = 2 * 16
theorem tlaXeF16_dpasPerTile ... -- 1024 DPAS instructions per workgroup tile
theorem tlaXeF16_kTile_mainloop ... -- one K tile executes in 17 steps
```

The refinement statement composes stages 15 and 18:

```lean
theorem tileSpec_of_dpas ... :    -- DPAS-produced tile satisfies TileSpec
theorem tla_gemm_spec ... : GemmSpecW A B C M N K
theorem tlaXeF16_gemm_spec ... : -- the 256x256x32 instance
```

Assumptions are stated in the module doc: K a multiple of the atom depth (no
last-slab masking), operands already in the DPAS tile registers, and elements
modeled as 32-bit words so fp16/bf16 rounding is out of scope.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 20: partial K tail

`Intel/DpasMask.lean` removes the "K is a multiple of the atom depth"
assumption. The last K tile has only `r` live depth slots, which on Xe is the
same instruction with the remaining slots masked, i.e. a `dpas` of live depth
`r`:

```lean
def dpasTail ...                    -- T full slabs plus one r-deep slab
theorem dpasTail_correct ... :
    dpasTail A B i j d T r (fun _ _ => 0) m n = dotMat A B (i + m) (j + n) (T * d + r)
theorem tileSpec_of_dpasTail ...    -- TileSpec for K = T * d + r
theorem tla_gemm_spec_tail ... : GemmSpecW A B C M N K
theorem tlaXeF16_gemm_spec_tail ... -- every K: K / 16 full slabs, K % 16 tail
```

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 21: executed epilogue store

`Intel/Epilogue.lean` closes the last executable gap for one tile: the
accumulator is written to global memory by a real loop rather than assumed to
appear in C.

```lean
def epilogueProg (T : Nat)          -- cmpGe / jmpiIf / store / inc / jmpi
theorem epilogue_correct ... :
    let s' := erun base N (epilogueProg T) (5 * T + 3) (eHead mem acc)
    s'.halted = true ∧ ∀ k < T, s'.mem (base + k) = acc (k / N) (k % N)
theorem epilogue_block ...          -- the tile lands at its C block, origin (gi, gj)
theorem gemmTile_end_to_end ... :   -- DPAS mainloop + epilogue, end to end
    s1.halted = true ∧ e.halted = true ∧
      ∀ m < BM, ∀ n < BN,
        e.mem (base + (ti * BM + m) * BN + (tj * BN + n)) =
          dotMat A B (ti * BM + m) (tj * BN + n) (T * d)
theorem tileSpec_of_store ...       -- bridges the store to TileSpec
```

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 22: epilogue with a leading dimension

`Intel/EpilogueLd.lean` generalizes the stage-21 store from a packed tile to a
row-major output with leading dimension `ldC ≥ N`.

The only new ingredient is that strided tile indices must not alias:

```lean
theorem packed_inj ...               -- k ↦ (k / N) * ldC + k % N is injective
theorem epilogueLd_correct ... :
    let s' := lrun base ldC N (epilogueProg (M * N)) (5 * (M * N) + 3) (eHead mem acc)
    s'.halted = true ∧ ∀ m < M, ∀ n < N, s'.mem (base + m * ldC + n) = acc m n
```

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 23: assembling the tiles

`Intel/GemmAssembly.lean` puts the tiles back together.

- `gemmTile_end_to_end_ld`: one tile's DPAS mainloop plus strided epilogue
  leaves `dotMat` in memory at the tile's block.
- `gemmSpecW_of_tilesExecuted`: if every scheduled tile's block holds `dotMat`,
  the stitched matrix `fun x y => memOf (x / BM) (y / BN) (base + x * ldC + y)`
  satisfies `GemmSpecW`. Each element is read from the memory of its owning
  tile, which the stage-15 scheduler shows exists.
- `tlaXeF16_gemm_executed`: the same statement at the SYCL-TLA `256 x 256`
  workgroup shape.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 24: operand staging into SLM

`Intel/Staging.lean` produces the DPAS operands instead of assuming them. A
bulk copy moves an `M x d` A slab and an `N x d` B slab from global memory into
SLM in the row-major layout the operands need, then a barrier retires:

```lean
def copyN ...                       -- dstMem[dst + k] := srcMem[src + k]
theorem copyN_value ...             -- every copied word lands
theorem copyN_frame ...             -- words outside the range are untouched
def stageSlabProg ...               -- copy A, copy B, barrier
theorem stageSlab_correct ... :
    s.phase = 1 ∧
      (∀ k < d, ∀ m < M, s.slm (m * d + k) = mem (aBase + m * d + k)) ∧
      (∀ k < d, ∀ n < N, s.slm (M * d + n * d + k) = mem (bBase + n * d + k))
theorem dpas_from_staged ...        -- the staged tile is the DPAS operand slab
```

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 25: the composed mainloop

`Intel/Mainloop.lean` runs staging and DPAS as one loop, which is the shape of
the SYCL-TLA mainloop:

```
for t in 0 .. T:
  stage A slab t   (strided copy, global -> SLM)
  stage B slab t   (strided copy, global -> SLM)
  barrier
  dpas             (accumulate the slab into the C tile)
```

- `copyStrided` / `copyStrided_value` / `copyStrided_frame`: strided copies with
  the value and frame laws.
- `dpasSlab_congr`: the slab only reads its own operand row/column, so
  pointwise agreement on depth slots is enough.
- `staged_A` / `staged_B`: after staging, the SLM tiles are exactly the A and B
  slabs at the right offsets.
- `mainloop_correct`: `8 * T + 3` steps halt with `phase = T` and
  `acc = dotMat` at depth `T * d`.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 26: one tile, fully executed

`Intel/TilePipeline.lean` runs the stage-25 mainloop and the stage-22 epilogue
back to back, so a single output tile goes from global memory to its C block in
one executed pipeline.

- `mainloop_epilogue`: `T` staged slabs, `T` barriers, `T` DPAS steps, then the
  strided epilogue — halting with `dotMat` in the tile's C block.
- `tileSpec_of_mainloop`: the same fact as `TileSpec`, so the stage-15/23
  assembly applies to the executed pipeline.

`#print axioms` on `mainloop_epilogue` reports only `[propext, Quot.sound]`;
`tileSpec_of_mainloop` uses no axioms.

## Stage 27: rounding contract and accumulation error

Everything through stage 26 is exact integer arithmetic, which is the wrong
shape for a real fp16/bf16 kernel. `Intel/Numeric.lean` supplies the standard
shape: a per-step contract plus an accumulation bound.

```lean
def accDot ...                      -- exact, depth-ordered accumulation
def maccDot ...                     -- the same accumulation on the machine
theorem maccDot_error ... :         -- n steps are within n * eps
    (maccDot step a b acc n - accDot a b acc n).natAbs ≤ n * eps
theorem maccDot_zero_error ...      -- no rounding error ⇒ exact result
theorem dpas_chain_error ... :      -- T slabs of depth d: error ≤ T * d * eps
    ... ≤ T * d * eps
def toInt (w : Word) : Int          -- signed reading of a 32-bit word
```

The bound grows with accumulation depth `T * d`, not with the number of tiles,
which is why a kernel splits K into slabs without changing the error class.

The contract

```lean
hstep : ∀ c x y, (step c x y - (c + x * y)).natAbs ≤ eps
```

is the hardware assumption: it says each machine multiply-add is within `eps`
units of the exact one. Deriving it needs bit-level fp16/fp32 semantics, which
is a separate development; stating it keeps the accumulation argument honest
and reusable.

`#print axioms` on these reports only `[propext, Quot.sound]` (`maccDot_zero_error`
uses no axioms).

## Stage 28: executed tail slab

The stage-25 mainloop needs `K = T * d`. `Intel/MainloopTail.lean` adds the
partial last slab, so the executed pipeline covers every depth `K`:

```lean
def tailProg (t r : Nat)          -- stage A tail, stage B tail, barrier, depth-r DPAS
theorem stagedTail_A ...          -- SLM holds A[i + m][t*d + k] in the tail layout
theorem stagedTail_B ...
theorem tail_correct ...          -- depth-r tail on top of a depth-t*d accumulator
theorem mainloop_tail_correct ... :
    T full slabs then a depth-r tail give dotMat at depth T * d + r
```

The tail keeps its own SLM layout (`m * r + k`, `M * r + k * N + n`), which is
the layout a depth-`r` DPAS reads.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 29: a concrete rounding and its derived contract

Stage 27 takes the per-step error `eps` as a hypothesis. `Intel/Rounding.lean`
supplies a concrete rounding and derives it.

```lean
def truncQ (q : Nat) (x : Int) : Int      -- truncate toward zero to a multiple of q
theorem truncQ_bound ... :                -- error strictly below q
    (truncQ q x - x).natAbs < q
theorem truncQ_one (z : Int) : truncQ 1 z = z
def stepTrunc (q : Nat) ...               -- machine multiply-add with truncation
theorem stepTrunc_contract ... :          -- meets the stage-27 contract, eps = q - 1
    (stepTrunc q c x y - (c + x * y)).natAbs ≤ q - 1
theorem truncDot_error ... :              -- accumulated bound
    ... ≤ n * (q - 1)
theorem truncDot_exact ...                -- q = 1 ⇒ exact
```

`#eval truncQ 8 37` is `32` and `#eval truncQ 8 (-37)` is `-32`, as a
toward-zero truncation should be.

The remaining assumption is now "the hardware truncates to the accumulator
quantum" instead of an abstract error bound. IEEE-754 subnormals, ties-to-even
and fp16 exponent range are still out of scope.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 30: round to nearest

`Intel/RoundingNearest.lean` halves the stage-29 bound by rounding instead of
truncating.

```lean
def roundQ (q : Nat) (x : Int) : Int     -- nearest multiple of q, ties toward zero
theorem roundQ_bound ... :               -- error at most q / 2
    (roundQ q x - x).natAbs ≤ q / 2
theorem roundQ_one (z : Int) : roundQ 1 z = z
def stepRound (q : Nat) ...              -- machine multiply-add with nearest rounding
theorem stepRound_contract ...           -- stage-27 contract with eps = q / 2
theorem roundDot_error ... :             -- n steps within n * (q / 2)
    ... ≤ n * (q / 2)
theorem roundDot_exact ...               -- q = 1 ⇒ exact
```

`#eval roundQ 8 36` is `40`, `#eval roundQ 8 33` is `32`, `#eval roundQ 8 35`
is `32` — a tie resolves toward zero, which the module documents. Real
hardware resolves ties to even; that is a refinement of the same bound
argument, not a different one.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 31: ties to even

`Intel/RoundingEven.lean` models the tie rule hardware actually uses.

```lean
def roundEvenNat (q n : Nat) : Nat   -- ties go to the multiple with even quotient
def roundEven (q : Nat) (x : Int) : Int
theorem roundEven_bound ... :        -- error at most q / 2
    (roundEven q x - x).natAbs ≤ q / 2
def stepEven (q : Nat) ...           -- machine multiply-add with ties-to-even
theorem stepEven_contract ...        -- stage-27 contract with eps = q / 2
theorem evenDot_error ... :          -- n steps within n * (q / 2)
    ... ≤ n * (q / 2)
example : roundEven 8 35 = 32        -- tie: quotient 4 is even
example : roundEven 8 45 = 48        -- tie: quotient 5 is odd
```

The bound is unchanged from stage 30 — the tie rule only changes *which* of the
two equidistant multiples is chosen — so the numeric theorems carry over
untouched.

`#print axioms` on `roundEven_bound` and `evenDot_error` reports only
`[propext, Quot.sound]`; the branch lemmas use no axioms at all.

## Stage 32: from word arithmetic to the numeric bound

Stages 27-31 bound an accumulation over `Int`; the machines compute over
`Word`. `Intel/NumericBridge.lean` connects them.

```lean
def wpDot ...                        -- depth-ordered accumulation over Word
theorem wpDot_toInt ... :            -- equality: the reading of the word run is
    toInt (wpDot step a b acc n) =   --   the stage-31 machine accumulation
      maccDot (stepEven q) ... n
theorem wpDot_error ... :            -- error at most n * (q / 2)
    ... ≤ n * (q / 2)
theorem dpasWord_error ... :         -- T slabs of depth d: T * d * (q / 2)
    ... ≤ T * d * (q / 2)
```

`wpDot_toInt` is an equality, not a bound: if the word step implements
ties-to-even rounding on the signed reading (`hstep`), the word accumulation
*is* the machine accumulation of stage 31, and the error bound follows. The
single hypothesis left is the fp32 accumulator contract, stated explicitly.

`#print axioms`: `wpDot_toInt` uses none; `wpDot_error` and `dpasWord_error`
use only `[propext, Quot.sound]`.

## Stage 33: executable smoke tests

Everything here is a `def`, so the machines run. `Intel/Smoke.lean` executes
the real definitions on tiny inputs and checks the arithmetic in the kernel
(`decide`, not `native_decide` — the repo forbids the latter):

```lean
example : (krun smokeGeom (mainloopProg 2) 19 (kHead smokeMem ...)).acc 0 0 = 39
example : (krun smokeGeom (tailProg 1 1) 4 ...).acc 0 0 = 39          -- full slab + tail
example : (lrun 0 1 1 (epilogueProg 1) 8 (eHead ...)).mem 0 = 39      -- epilogue store
example : truncQ 8 37 = 32
example : roundQ 8 37 = 40
example : roundEven 8 35 = 32                                          -- tie to even
```

with `A = [3, 4]`, `B = [5, 6]`, so the expected result is `3*5 + 4*6 = 39`.
These are evidence the model is not vacuous: staging, barrier, DPAS, the tail
path, the epilogue and the roundings all compute what the theorems say.

## Stage 34: exactness on a shared grid

The numeric layer bounds the error of a rounded accumulation. This stage gives
the case where there is no error: if the operands and the accumulator all sit
on the same quantum grid — the shared-exponent-window case — every product and
partial sum is exactly representable, so rounding is the identity.

```lean
theorem roundEvenNat_mul ...         -- rounding a multiple of q changes nothing
theorem roundEven_fixed ...          -- signed version, k * q
theorem stepEven_grid ...            -- a multiply-add of grid values is exact
theorem evenDot_exact_on_grid ... :  -- so is an n-deep accumulation
    maccDot (stepEven q) ... n = accDot ... n
```

This is the bridge back to stages 1-28: on the grid the machine accumulation
equals the exact integer dot, so the exact-integer theorems apply verbatim to
that input class. Off the grid, stage 31/32 bound the error by `n * (q / 2)`.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 35: executable checks for the workgroup stages

`Intel/SmokeSlm.lean` extends the smoke tests to the stage-16/17 machines:
two-lane SLM staging, the barrier, and the SLM compute loop, on the same tiny
GEMM.

```lean
example : (wrun smokeW (stageProg 2 ++ [.barrier])).slm 0 = 3   -- staging
example : (wrun smokeW (stageProg 2 ++ [.barrier])).phase = 1   -- barrier retired
example : (... computeProg 2 ...).w.lanes 0).regs 4 = 88        -- 3*12 + 4*13
example : (... computeProg 2 ...).w.lanes 1).regs 4 = 138       -- 5*12 + 6*13
example : (... computeProg 2 ...).halted = true
```

Lane 1 computing `138` rather than `88` is the model behaving correctly: each
lane reads its own staged row. I got that wrong when writing the test and
`#eval` corrected me, which is the point of having executable checks.

## Stage 36: an axiom audit over the whole stack

Every stage advertises an axiom footprint. `Tools/check_axioms.py` checks that
claim mechanically over one headline theorem per stage:

```bash
python3 Tools/check_axioms.py
# OK: 30 theorems, 1 documented exception(s), axioms within {Quot.sound, propext}
```

It writes a temporary Lean file per theorem and parses `#print axioms`, so a
regression shows up as a build-time failure rather than a stale claim. One
Lean run per theorem is deliberate: `Intel.GemmLoop` and
`Intel.GemmMemoryLoop` both define `dotRange`, so importing them into one
environment fails.

The audit found a real dependency the README had not recorded:
`IntelGpu.decode_gemmLoop` (stage 5) uses `Classical.choice`. The cause is
`String.toList` in Lean's core library, which is itself proved with
`Classical.choice`; nothing in the decoder reasons classically. It is listed as
a documented exception with that reason rather than silently allowed.

## Stage 37: distributed staging across lanes

`Intel/LaneStaging.lean` gives the workgroup copy a per-lane reading: lane `l`
moves the `c` words at `slm[dst + l * c]`, and the workgroup copy is the fold
over lanes.

The fold nests copies inside-out — lane 0 first, lane `l` last — which is
exactly `copyStrided` with row stride and row length `c`:

```lean
def laneBlockFold ...
theorem laneBlockFold_eq_copyStrided ...   -- no axioms: definitional
theorem laneBlock_value ...                -- lane j's word i comes from the same offset
theorem laneBlock_frame ...                -- nothing outside the slab moves
theorem laneBlock_disjoint ...             -- an earlier lane's chunk is never clobbered
```

So stage 25's value and frame laws carry over verbatim, and the "one bulk
copy" of stages 24/25 is now also a distribution with stated ownership. A fold
that applied lane `l` first would write the same memory but would not line up
with the strided copy's recursion — that ordering is what makes the
identification definitional, and it is noted in the module.

`#print axioms`: `laneBlockFold_eq_copyStrided` uses none; the rest only
`[propext, Quot.sound]`.

## Stage 38: fp16-shaped values on a shared grid

Stage 34 takes the shared grid as a hypothesis. `Intel/Fp16Shape.lean` supplies
it from an fp16-shaped value: `sign * mantissa * 2 ^ exponent` with an 11-bit
significand.

```lean
structure Fixed where           -- sign, mantissa, unbiased exponent
  sign : Bool
  mant : Nat
  exp : Nat
def Fixed.mag ...               -- mantissa * 2 ^ exponent
theorem Fixed.mag_eq ... :      -- an exponent >= e0 means a multiple of 2 ^ e0
    v.mag = v.mant * 2 ^ (v.exp - e0) * 2 ^ e0
theorem fp16_grid_exact ...     -- grid values accumulate exactly (stage 34)
theorem fp16_grid_exact_of_exp ... :
    -- every exponent >= e0 ⇒ maccDot (stepEven (2 ^ e0)) ... = accDot ...
    ... = accDot ...
```

So fp16 operands whose exponents share a floor `e0`, accumulated on the same
grid, compute the exact integer dot product with no rounding at all — the
stage-34 hypothesis is now derived, not assumed.

Out of scope, and said so in the module: negative exponents (subnormals and
fractional values), NaN/Inf, and exponent overflow.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 39: the epilogue is a frame-preserving write

Stage 22 proves what the epilogue writes; `Intel/EpilogueFrame.lean` proves what
it does not touch. That is what a shared output buffer needs — writing tile
after tile into one `C` cannot disturb a tile already written.

```lean
structure LInvF ...              -- the stage-22 invariant plus a frame field
theorem lstep_iter_frame ...     -- one iteration keeps the block and the frame
theorem epilogueLd_frame ... :
    -- a outside the M x N block ⇒ the epilogue leaves mem a alone
    ... .mem a = mem a
```

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 40: one output buffer for all tiles

`Intel/SharedBuffer.lean` starts the shared-buffer story now that the epilogue
has a frame law.

```lean
def sliceAddr ...        -- address of element (m, n) of tile p's block
def tileEpilogue ...     -- run tile p's epilogue on a memory
def writeTiles ...       -- fold the per-tile epilogues over a list of origins
def Separated ...        -- different origins never share a block address
theorem writeTiles_frame ... :
    -- a word outside every block is left alone by the whole fold
    ... a = mem a
```

So writing tiles in sequence cannot disturb any word outside their blocks. Two
things are deliberately **not** claimed yet, and the module says so: that
`Separated` follows from the tile arithmetic (it needs the matrix width,
`p.2 * BN + BN ≤ N ≤ ldC`), and that a word *inside* a block ends up holding
that tile's accumulator. Those are the remaining half.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 41: blocks are separated

Stage 40 left `Separated` as a hypothesis. This stage derives it.

```lean
theorem mul_add_inj ...          -- BM-ary carries are injective below BM
theorem addr_inj ...             -- row-major addresses injective when the column fits ldC
theorem separated_of_width ... :
    -- N ≤ ldC, and every origin's block fits N  ⇒  Separated base ldC BM BN origins
    Separated base ldC BM BN origins
```

Two different tile origins therefore never share a buffer address, given the
usual `N ≤ ldC` and that each tile block lies inside the matrix width. The
address arithmetic is the part stage 40 could not do with `BN ≤ ldC` alone:
global columns reach `p.2 * BN + n`, so the bound has to be the matrix width,
not the tile width.

Stage 42 finishes the story: `writeTiles_block` shows that a word *inside* a
block ends up holding that tile's accumulator, given separated blocks and
distinct origins.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 42: the shared buffer is complete

`writeTiles_block` closes the other half:

```lean
theorem writeTiles_block ... :
    -- separated blocks, distinct origins, p in the list
    writeTiles ... origins mem (sliceAddr ... p m n) = acc p.1 p.2 m n
```

Together with `writeTiles_frame`, writing the tiles in sequence into one `C`
gives every tile its own block and disturbs nothing outside the blocks — the
stage-23 functional stitching is now a special case rather than the only
option.

The proof is an induction on the origin list. For the head tile it uses the
epilogue's own correctness for its block and the frame law for the rest; for a
tile in the tail it uses the induction hypothesis directly, because the
separation law says the head cannot touch it.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 43: a bit-level fp16 encoding

Stage 38 models `sign * mantissa * 2 ^ exponent` and takes the shape on faith.
`Intel/Fp16Bits.lean` grounds it in the 16-bit layout: sign bit, 5-bit biased
exponent, 10-bit mantissa.

```lean
abbrev Fp16 := BitVec 16
def signBit / expField / mantField ...   -- the three fields
def decode (w : Fp16) : Option Fixed     -- none for the out-of-scope classes
theorem decode_some ...                  -- a successful decode pins the fields
theorem decode_exp_ne ...                -- a decoded word is never NaN/Inf
theorem fp16_bits_exact ...              -- decoded operands on a grid are exact
```

`decode` returns `none` for NaN, infinities, subnormals, and biased exponents
below the bias (fractional values) — everything the development does not model.
Everything else comes back with the implicit leading significand bit restored
(`mant = 1024 + mantField`).

`fp16_bits_exact` takes the exponent bound *at the bit level*
(`e0 ≤ expField w - 15`) and uses `decode_some` to turn it into the `Fixed`
bound stage 38 needs, so the hypotheses are load-bearing rather than decorative.

`#eval decode 0x3C00` is `some { sign := false, mant := 1024, exp := 0 }` (1.0),
`#eval decode 0x7C00` is `none` (+inf). `#print axioms` on each reports only
`[propext, Quot.sound]`.

## Stage 44: a value domain with NaN and infinities

Stage 43 decoded the finite fragment and returned `none` for everything else.
`Intel/Fp16Value.lean` gives those classes values and proves how they behave.

```lean
inductive Fval                    -- nan | inf sign | fin v
def vstep ...                     -- NaN absorbs, infinities follow sign rules
def foldVal / foldFixed ...       -- value-depth and finite accumulation
theorem foldVal_fin ... :         -- all-finite operands give exactly foldFixed
    foldVal ... (.fin acc) n = .fin (foldFixed ... acc n)
theorem vstep_ne_fin_acc ...      -- non-finite accumulator stays non-finite
theorem foldVal_ne_fin ...        -- so does the whole fold
```

So the finite fragment is *closed*: finite operands produce exactly the
fixed-point result, and a non-finite accumulator never becomes finite again.

Not modeled: NaN payloads and subnormal values. Those are classes here, not
numbers, and the README says so.

`#print axioms` on each reports only `[propext]`.

## Stage 46: values for every finite fp16

Stage 43 returned `none` below the bias. `Intel/Fp16Scaled.lean` fixes a global
scale so *every* finite word has a concrete integer value, in units of `2 ^ -24`:

```lean
def scaled (w : Fp16) : Nat        -- 2 ^ 24 * value
theorem scaled_normal ...          -- (1024 + mantissa) * 2 ^ (exp - 1)
theorem scaled_subnormal ...       -- mantissa
```

Known vectors are checked with `decide`, which is what catches an off-by-one in
the bias or in the implicit leading bit:

| value | bits | `scaled` |
|---|---|---|
| 1.0 | `0x3C00` | `2 ^ 24` |
| 2.0 | `0x4000` | `2 ^ 25` |
| 0.5 | `0x3800` | `2 ^ 23` |
| 65504 (max) | `0x7BFF` | `65504 * 2 ^ 24` |
| `2 ^ -14` (min normal) | `0x0400` | `2 ^ 10` |
| `2 ^ -24` (min subnormal) | `0x0001` | `1` |

So subnormals and fractions are now numbers rather than classes.

The relation to the numeric layer's scale shows up as an executable fact in
stage 47: every normal decodes to a multiple of `2 ^ 14` in scaled units (the
`Fixed` grid), while the smallest subnormal has residue `1` — which is exactly
why a subnormal cannot be a `Fixed`. The general gluing lemma
`scaled = mag * 2 ^ 14` is still not proved; two attempts died on `whnf`
heartbeats while rewriting through `decode`, and the exactness results are
stated separately for `Fixed` and for bits, so nothing depends on it.

`#print axioms` on each theorem reports only `[propext, Quot.sound]`.

## Stage 47: executable checks for the fp16 path

`Intel/SmokeFp16.lean` runs the decoder and `scaled` on real bit patterns, all
with kernel `decide`:

- sign does not change the magnitude (`0xBC00` vs `0x3C00`);
- a depth-2 dot of A = [1.0, 2.0] and B = [2.0, 1.0] gives `2 ^ 49 + 2 ^ 49`;
- `1.0` plus the smallest subnormal is `2 ^ 24 + 1` in scaled units;
- `65504 * 1.0` is `65504 * 2 ^ 48`;
- **every normal is `0 mod 2 ^ 14`** in scaled units — the `Fixed` grid —
  while the smallest subnormal has residue `1`.

The last pair is the executable form of the scale gap: a subnormal genuinely
cannot be a `Fixed`.

## Stage 49: DPAS at instruction granularity

Assumption 5 said DPAS is one tile operation. `Intel/DpasAtom.lean` refines it:

```lean
theorem dpasSlab_split (dA rest) :
    dpasSlab (dA + rest) A B m n =
      dpasSlab dA A B m n +
        dpasSlab rest (A shifted by dA) (B shifted by dA) m n
theorem dpasSlab_two_atoms :
    -- the SYCL-TLA K tile: depth 32 is two atom instructions of depth 16
    dpasSlab 32 A B m n = dpasSlab 16 A B m n + dpasSlab 16 (shift 16) m n
```

The operand shift is the content: after an atom, the next instruction reads the
operands `dA` columns further along — the register rotation the kernel does.
So a tile DPAS is a chain of atom instructions, not a primitive.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 50: interleaved copies

Stage 37's staging gives each lane a contiguous chunk. SYCL-TLA's copy atoms
interleave instead — lane `l` takes words `l, l + L, l + 2L, ...` — which needs
a copy whose *destination* is strided too:

```lean
def copyInterleaved (dstMem srcMem) (dst src stride) : Nat → Nat → Word
theorem copyInterleaved_value ...   -- every word comes from the matching offset
theorem copyInterleaved_frame ...   -- nothing else moves
```

Not done: composing the lanes into a workgroup copy and proving that the lanes
cover the slab. That needs the mod-`L` coverage argument, which is where the
earlier attempts stalled; this stage stops at the primitive rather than
overclaiming again.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 51: residue classes for interleaved lanes

```lean
theorem lane_mod (L : Nat) :
    ∀ l l' t t', l < L → l' < L → l + t * L = l' + t' * L → l = l'
def lanesInterleaved ...        -- the workgroup copy, folded over lanes
```

Two lanes below `L` write different residue classes, so an interleaved copy can
never have two lanes collide: every earlier attempt to prove slab coverage died
on exactly this step.

Not proved: that the fold covers the slab. The residue argument is in place and
the fold induction that consumes it is not, so the ledger records assumption 8
as discharged up to the residue argument and no further.

`#print axioms lane_mod` reports only `[propext, Quot.sound]`.

## Stage 52: the audit covers every theorem

Stage 36 audited one headline theorem per stage. This stage audits all of them:

```
$ python3 Tools/check_axioms.py --all
KNOWN: IntelGpu.decode_gemmLoop also depends on Classical.choice (documented)
OK: all 200 theorems, 1 documented exception(s)
```

Discovery walks `Intel/**/*.lean` and runs `#print axioms` once per module, so a
dirty lemma anywhere — not just at a headline — fails the gate. The workflow now
runs `--all`.

Two things this caught in itself: the first sweep silently skipped
`Intel/Examples/` (so the one known exception vanished from the report), and the
helper had a 105-column line. Both fixed before the run that produced the result
above.

## Stage 53: known-answer tests for an fp16 dot

`Intel/SmokeFp16Dot.lean` checks whole dot products over bit patterns, the shape
a real kernel has — decode, scale, accumulate — against hand-computed values:

- A = [1.0, 0.5, 65504] with B = [1.0, 2.0, 1.0] gives `65506 * 2 ^ 48`;
- `1.0` times the smallest subnormal gives `2 ^ 24`;
- an empty dot is zero.

One test I wrote was **wrong** and `decide` refused it: I expected
`0xBC00 * 0x4000` to be negative, but `scaled` is a magnitude-only function —
the sign lives in `Fixed.sign`, not in `scaled`. The test now records the
actual behaviour and says why. That is exactly what these tests are for.

## Stage 54: the headline table regenerates itself

The README now carries a table of the audited headline theorems with their axiom
footprints, and `python3 Tools/check_axioms.py --md` regenerates it:

```
| # | Module | Headline theorem | Axioms |
|---|---|---|---|
| 1 | `Intel.AddOne` | `core_correct` | Quot.sound, propext |
...
| 4 | `Intel.Examples.GemmLoopDecoded` | `decode_gemmLoop` | Classical.choice |
```

Every row is `[propext]`, `[propext, Quot.sound]`, or the one documented
`Classical.choice` exception. The table is a curated subset — one headline per
layer — and says so; the numbers are table entries, not stage numbers, which the
caption also says because my first version labelled them "Stage" and would have
misled a reader.

## Stage 55: why the barrier is necessary

Stages 13-17 model SLM writes as visible at retire, which makes the barrier an
ordering annotation. `Intel/SlmLatency.lean` adds the minimal hazard — a write
lands in a pending buffer, reads see the committed copy, the barrier commits —
and proves the two facts that earn the barrier:

```lean
theorem stale_without_barrier :   -- no axioms: definitional
    stagedRead (stagedWrite s a v) a = s.committed a
theorem fresh_with_barrier :
    stagedRead (stagedBarrier (stagedWrite s a v)) a = v
theorem cross_lane_after_barrier :
    -- the barrier commits every pending write, not just this lane's
    stagedRead (stagedBarrier (stagedWrite s a v)) b = s.pending b
```

Skipping the barrier is a correctness bug, not a style choice.

I first wrote the cross-lane statement as `= s.committed b` and `simp` refused
it: the barrier exposes the whole pending buffer, so a *different* address reads
its pending value. The module records both the statement and the mistake.

## Stage 56: the two scales agree

Stage 46 fixes a scale of `2 ^ -24`; the numeric layer works in units of `2 ^ -10`
(normal) with `Fixed.mag`. `Intel/Fp16Gluing.lean` proves the relation:

```lean
theorem scaled_eq_mag (hne : expField w ≠ 0) (hge : 15 ≤ expField w) :
    scaled w = v.mant * 2 ^ v.exp * 2 ^ 14
theorem scaled_eq_mag' ... :
    scaled w = v.mag * 2 ^ 14
```

So a decoded word's scaled value is the `Fixed` magnitude times `2 ^ 14`, and the
grid results of stages 34 and 38 apply to decoded operands directly.

The field conditions are hypotheses. Deriving them from `decode w = some v`
needs the decoder's branch structure, and two earlier attempts died in
elaboration there; the conditions are exactly what `decode`'s branches
guarantee, and the module says so rather than pretending they are free.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 57: interleaved staging, covered

The last blocked proof in the ledger. `Intel/InterleavedLanes.lean` now has:

```lean
theorem lanesInterleaved_frame ...   -- the fold leaves other words alone
theorem lanesInterleaved_value ...   -- lane l's word t comes from source t
theorem lanesInterleaved_covers ... :
    -- L lanes of n words at stride L fill [dst, dst + L * n)
    ∀ k < L * n, lanesInterleaved ... L (dst + k) = srcMem (src + k)
```

So assumption 8 is discharged in both shapes: contiguous chunks (stage 37) and
interleaved per-thread words (here), each with proven coverage.

It took six attempts. The fixes, in order of how much they mattered:

1. generalise the starting memory in the induction, as `laneBlockFold` needed;
2. apply the induction hypothesis with `exact ih …`, never `rw [ih …]`;
3. `simpa [Nat.add_assoc]` whenever the goal and lemma disagree on
   parenthesisation;
4. `Nat.div_lt_iff_lt_mul` wants `k < n * L`, not `L * n`;
5. `Nat.add_mul_mod_self_left` wants `l + L * t`, not `l + t * L` (stage 51).

Every failure was one of these five, and each cost an iteration because I fixed
it at the use site instead of understanding it first. `#eval` on the definition
(stage 55) ruled out the definition being wrong.

## Stage 58: what uniform control flow buys

Assumption 3 gives the workgroup one predicate, so lanes never diverge. This
stage states the hazard that rules out divergence:

```lean
def arrive (w : Parked) : Option Parked    -- retires only if all lanes parked
theorem barrier_needs_all_lanes :
    -- one lane missing ⇒ arrive w = none
theorem barrier_retires :
    -- every lane parked ⇒ the phase advances
```

A lane that took the other branch leaves the barrier stuck rather than letting
the workgroup proceed with a half-synchronised SLM. That is why the kernel's
control flow has to be uniform, and why stages 16/17 model it that way.

`#print axioms` on each reports only `[propext, Quot.sound]`.

## Stage 59: a SIMD lane dimension

Assumption 2 said there is one lane per step with no masks. `Intel/Simd.lean`
adds the lane dimension *on top of* the scalar core rather than rebuilding it:

```lean
structure Simd where            -- width, per-lane scalar states, mask
  width : Nat
  lanes : Nat → State
  mask : Nat → Bool
def simdRun ...                 -- active lanes run, masked lanes are untouched
theorem simdRun_active ...      -- an active lane is the scalar result
theorem simdRun_masked ...      -- a masked lane is unchanged
theorem add_one_simd ...        -- stage-1 correctness lifts to every active lane
```

Predication, not branching: `simdRun` runs the same instruction stream and
gates lanes by mask. So the scalar theorems apply per lane instead of being
re-derived — which is what the scalar model was for.

Still not modelled, and stated: GRF regions and sub-group packing.

`#print axioms`: the two `simdRun` lemmas use `[propext]`, `add_one_simd` uses
`[propext, Quot.sound]`.

## Stage 60: memory-model laws

Stage 1 defined `load32`/`store32` and proved only what `add_one` needed, so
every later frame argument re-derived the rest. `Intel/MemoryLaws.lean` collects
them once:

```lean
theorem store32_store32_same ...      -- last write wins at one address
theorem store32_store32_commute ...   -- stores at different words commute
theorem load32_store32_other ...      -- a load sees only its own address
theorem store32_eq_self ...           -- storing what is already there is a no-op
```

The abstraction stays what stage 1 said: one 32-bit word per aligned address,
word-addressed underneath. Alignment is an explicit precondition, not a silent
assumption.

`#print axioms`: `[propext]` or `[propext, Quot.sound]` throughout.

## Stage 61: NaN payloads

The last fully-open ledger item. `Fval.nan` now carries a payload, and the step
propagates it:

```lean
inductive Fval
  | nan (payload : Nat)
  | inf (neg : Bool)
  | fin (v : Fixed)
theorem vstep_nan_acc (pl) : vstep stepF (.nan pl) x y = .nan pl
theorem vstep_nan_left (pl) : (vstep stepF (.nan pl) x y).isNan = true
```

The rule is stated, not assumed: the accumulator's payload wins, then the first
operand's, then the second's. The isolation results of stage 44 are unchanged —
a non-finite accumulator still never becomes finite — so nothing downstream
moves.

`#print axioms` on each reports only `[propext]`.

## Stage 62: a real IGC kernel, imported

Issue #63's first P0 item: import unmodified compiler output and record its
provenance. `Intel/Examples/RealAddOne.lean` is the `_main_0` function IGC
emitted for a five-line SYCL `parallel_for` add-one, transcribed verbatim with
execution sizes intact:

```
mul  (M1_NM, 1) V0044 V0038 V0036     shl (M1, 32) V0051 V0048 0x2:q
mov  (M1, 32)   V0045 V0046           add (M1, 32) V0052 V0051 V0050
add3 (M1, 32)   V0047 V0044 V0045 V0037
lsc_load.ugm (M1, 32) V0054:d32 flat[V0053]:a64
add  (M1, 32)   V0055 V0054 0x1:w
lsc_store.ugm (M1, 32) flat[V0053]:a64 V0055:d32
```

Provenance (compiler version, `zeinfo` format, kernel attributes, dump hash) is
in the module. The dump's platform line and build-option string name a product
and are redacted, as the project's own rule requires.

## Stage 62b: the decoder's coverage, as a theorem

`Intel/RealCoverage.lean` answers the review's "reject unsupported instructions
explicitly" with proofs, not impressions:

```lean
theorem realAddOne_rejected :
    rejected realAddOne = ["or", "mul", "mov", "add3", "mov", "shl", "add",
                           "lsc_load.ugm", "add", "lsc_store.ugm", "ret"]
theorem realAddOne_unsupported : decodeProgram realAddOne = none
```

The stage-5 decoder reads **none** of the real kernel: region syntax, arity and
unknown opcodes all fail closed. That is the gap stages 63+ exist to close, and
it is now measured.

## Stage 63: decoding the real kernel, failing closed

`Intel/RealDecode.lean` decodes exactly the instruction forms the real add-one
kernel uses, and refuses everything else:

- `Grf` keeps the full region: register number, row and column offsets,
  vertical stride, region width and horizontal stride. IGC's `<v>` shorthand is
  normalised to `<v;1,0>`; any other spelling is refused.
- `parseExec` reads the execution size from after the comma, so `(M1, 32)` and
  `(M1_NM, 1)` both parse while `(M1, 32, 7)` does not.
- Typed suffixes are read literally after the colon (`d32`, `a64`, `q`, `w`,
  `ud`); immediates are parsed as hex or decimal (`0x2:q`, `0x1:w`).
- `lsc_load.ugm` and `lsc_store.ugm` name their payload as a bare register in
  IGC's output, so those operands are register numbers, not regions.

The correspondence is a set of kernel-checked theorems:

```lean
theorem realAddOne_decodes : (decodeRealProgram realAddOne).isSome = true
theorem realAddOne_decoded_length : ... = some 11
theorem realAddOne_load  : ... is[7]? = some (.load 32 54 .d32 53)
theorem realAddOne_addImm: ... is[8]? = some (.addImm 32 V55 V54 1 .w16)
theorem realAddOne_store : ... is[9]? = some (.store 32 53 .d32 55)
```

Negative tests pin the fail-closed behaviour: a malformed execution size, a
truncated instruction and a load payload written as a region all return `none`.

Parsing is structural on `List Char` (no `String.splitOn`), so the proofs
reduce in the kernel. The program-level proofs `unfold` the two decoder
definitions and then `decide`; the audit records the `Classical.choice`
dependency inherited from `String.toList`, as for the stage-5 decoder.

## Stage 64: executing the real kernel

`Intel/RealSemantics.lean` runs the decoded program. The dump's `.decl` table
answered the one question the listing left open: `V0053` is not an independent
register, it is `alias=<V0052, 0>`, the unsigned 64-bit view of the computed
address. The model therefore carries the dump's numeric aliases:

```
V0046 -> V0039     V0049 -> V0047     V0050 -> V0034     V0053 -> V0052
```

(`V0033` and `V0036` alias `%r0`; the kernel only reads them, so they are
independent inputs here.)

Registers are 64-bit element slots. The destination's declared type chooses a
32-bit operation with zero-extension (`d32`) or a full 64-bit operation (`q64`);
the types and element counts come from the dump's `.decl` lines. Source regions
are interpreted exactly as far as this kernel needs: `(0,0)<0;1,0>` broadcasts
element 0 and `(0,0)<1>`/`(0,0)<1;1,0>` is dense, lane `l` reading element `l`.
Two `decide` theorems pin the assumptions: every destination is `(0,0)`, width
1, horizontal stride 0 (`realAddOne_regions_simple`), and every destination
register's element count equals the execution size (`realAddOne_dst_counts`).

The `or` prologue writes `%cr0`, which no later instruction reads, and is a
no-op in the model. The address chain is proved end to end (the model is total,
so the identity is stated for every lane index; the effect theorem restricts to
the 32-lane launch):

```lean
theorem realAddOne_address_preamble :
    readSrc (runReal s realAddOnePreamble) ⟨53,0,0,1,1,0⟩ l =
      realAddress base (threadId localSize r0 localId globalOffset l)

realAddress base id = (zeroExtend id) <<< 2 + base
threadId ... l    = localSize * r0 + localId l + globalOffset
```

This is `%12 = (%9 << 2) + %10` from the dump's source IR, with `%8` computed in
32-bit arithmetic as the IGC `d32` sequence does. The memory half is
`realAddOne_effect`: the kernel halts, each of the 32 lanes gets an aligned
address, the word originally at each lane's address is incremented, and every
other word is unchanged. Distinct word addresses are the race-freedom
hypothesis. When addresses alias, `storeVec` uses `Classical.choose` to pick a
lane; that is why the stage-64 theorems carry the documented
`Classical.choice` exception.

Still trusted: that the hardware implements these instructions as modelled.
The alias table, types and element counts are transcribed from the dump, and
the assembly-to-program correspondence is `realAddOne_decoded_eq`.

## Stage 65: a real GEMM, imported

`Intel/Examples/RealGemm.lean` is the `_main_0` body IGC emitted for a
64x64x64 `int` GEMM, one work-item per output, generated directly from the
dump by `Tools/parse_igc.py`. Provenance is in the module: oneAPI 2026.1 IGC,
`zeinfo` 1.71, `SimdSize=32`, `PerThreadInputSize=128`, and the sha256 of the
unredacted dump `70d71a09…5368`; the platform line and build-option string are
redacted. The parser now keeps an execution size such as `(M1_NM, 1)` as one
operand, keeps a predicated `(!P1) goto` as one opcode, and skips directives and
`FILE`/`LOC` markers, so the statement list is machine-generated rather than
hand-transcribed.

`Intel/RealGemmCoverage.lean` measures the decoder against it:

```lean
theorem realGemm_accepted : acceptedReal realGemm = [27 opcodes]
theorem realGemm_rejectedOps :
    rejectedOps realGemm = ["mov", "mov", "or", "cmp.lt", "(!P1) goto", "goto"]
theorem realGemm_rejectedLabels :
    rejectedLabels realGemm = ["_main_0", "_0_004", "_0_006", "_0_005"]
theorem realGemm_not_decoded : decodeRealProgram realGemm = none
```

So the stage-63 decoder already reads 27 of the 33 instructions: the index
arithmetic, both `lsc_load.ugm`, the multiply-add, the store and `ret`. What it
refuses is exactly the control-flow shell: the two `mov 0x0:d` initialisers,
the loop `or`, `cmp.lt`, `goto`, the predicated exit, and labels. Those are the
next stage, not a surprise.

## Stage 66: the GEMM's control-flow shell

Stage 65 left six instructions and every label undecoded. This stage closes
that list:

- `RInstr` gains `label`, `movImm`, `or`, `cmpLt`, `goto` and `gotoIf`.
- `parseWidth` accepts IGC's `:d` dword suffix, which the two `mov 0x0:d`
  zero-initialisers use.
- `RealState` gains a uniform predicate file; `cmp.lt` writes lane 0's
  comparison. `runRealCF` is a fuel-based interpreter for labels, `goto` and
  the predicated `(!P1) goto`, so branch targets are resolved rather than
  dropped. The add-one proofs still use the straight-line `runReal`.

The coverage module now proves closure:

```lean
theorem realGemm_accepted : acceptedReal realGemm = [33 opcodes]
theorem realGemm_rejectedOps : rejectedOps realGemm = []
theorem realGemm_rejectedLabels : rejectedLabels realGemm = []
theorem realGemm_decodes : (decodeRealProgram realGemm).isSome = true
theorem realGemm_decoded_length : ... = some 37
```

The four branch targets also resolve in the decoded list:
`_main_0` at 0, `_0_004` at 11, `_0_006` at 27 and `_0_005` at 30. What remains
is the functional loop proof: the next GEMM stage connects this decoded loop
to the existing `sum += A[i*K+k] * B[k*N+j]` memory-loop invariant.

## Stage 67: byte-addressed memory

The word-addressed model is refined to bytes:

- `load32LE` / `store32LE` over `Nat → BitVec 8`, little-endian.
- `load32LE_store32LE_same`, `store32LE_frame`, and
  `load32LE_store32LE_other` for a disjoint four-byte range.
- `wordView_store32LE`: an aligned byte store is exactly a word store in the
  stage-1 view. `wordView` is the bridge between the two layers.
- `byteDisjoint` and `wordDisjoint_byteDisjoint`: distinct aligned word indices
  give disjoint byte ranges.
- `realAddOne_byteRangesDisjoint`: the real add-one kernel's 32 lane writes are
  pairwise byte-disjoint under the stage-64 distinctness hypothesis.
- `realAddOne_byte_word_increment`: the final word at each lane, read through
  the byte view, is the original little-endian word plus one.

Visibility, synchronization and a full hardware memory model remain open; this
stage covers byte-level accesses, alignment, aliasing and race freedom at byte
granularity.

## Stage 68: the GEMM's own tables and loop entry

The semantics is now parameterised rather than add-one-specific:
`stepWith alias typeOf` takes the register-alias and declared-type tables, and
`runRealWith` is the generic straight-line fold. `stepReal`/`runReal` are the
add-one instances, so all earlier proofs are unchanged.

`Intel/GemmReal.lean` instantiates both tables from the real GEMM dump:

```
gemmAlias    V0052 -> V0042   V0056 -> V0041   V0059 -> V0034   V0060 -> V0035
             V0065 -> V0063   V0068 -> V0067   V0073 -> V0071   V0076 -> V0075
             V0079 -> V0061   V0081 -> V0036   V0083 -> V0080   V0086 -> V0085
gemmRegType / gemmRegElems   the dump's `.decl` types and element counts
```

The first 11 statements are proved to be a prefix of the decoded program
(`realGemm_preamble_prefix`), and the preamble's executions are proved:

```lean
gemmI  = localSizeY * r0[6] + zeroExtend(localIdY) + globalOffset[1]
gemmJ0 = localSizeX * r0[1] + zeroExtend(localIdX)

theorem gemmPreamble_entry :
    V0058 = zeroExtend (gemmI <<< 6) ∧
    V0057 = zeroExtend gemmJ0 ∧
    V0061 = 0 ∧ V0062 = 0
```

`gemmPreamble_dst_counts` checks every preamble destination against its
declared type and element count, so whole-register writes stay exact. The next
GEMM stage is the loop body: the two address chains, the load/multiply/add and
the counter/branch, followed by the K-induction and the final store.

## Stage 69: GEMM loop-body indices

`GemmLoopInv` records the loop-head values: `V0058 = i << 6`, `V0057 = j0`,
`V0061 = k`, `V0062 = sum`, the three pointers, and `globalOffset[0]`.
`gemmIndexBlock` is the first half of the loop body: the `or`/moves/shifts for
the A address and the `shl`/`add3` for the B index.

The address step is a bitwise `or` used as an add: `V0063 = V0058 | V0061`.
`or_shift_six` proves `(i << 6) ||| k = i * 64 + k` for `i, k < 64`, checked
over `Fin 64` by kernel `decide`; `shl_six` records `k << 6 = k * 64`.

```lean
theorem gemmIndexA : V0063 = zeroExtend (i * 64 + k)
theorem gemmIndexB : V0071 = zeroExtend (k * 64 + j0 + globalOffset[0])
```

Next is the byte-address half: converting `A + 4 * index` to a word index,
the two loads, and the multiply-add.

## Stage 70: GEMM loop-body loads and accumulation

`gemmAddressBlock` extends the index block with the B move/shift/add, and the
byte addresses are proved:

```lean
theorem gemmAddressA : V0067 = (zeroExtend (i * 64 + k)) <<< 2 + aPtr
theorem gemmAddressB : V0075 = (zeroExtend (k * 64 + j0 + goX)) <<< 2 + bPtr
```

`wordOf_ptr_add_shift` (and its `Nat` form) converts an aligned pointer plus a
four-byte index to a word index. `gemmBodyBlock` is the complete memory half:
both address chains, `lsc_load` for A and B, the multiply and the accumulate.
`gemmBody` states all four results:

```lean
loadA   = mem (aPtr / 4 + i*64 + k)
loadB   = mem (bPtr / 4 + k*64 + j0 + goX)
product = loadA * loadB
sum'    = sum + loadA * loadB
```

The remaining loop proof is the `cmp.lt`/`goto` control flow, the counter
increment, the K-induction and the epilogue store.

## Stage 71: one real loop iteration

`gemmBodyStep` is the complete executed iteration: the body block, `cmp.lt`
against 63, and the counter increment. `gemmBodyStep_inv` is the inductive
step:

```lean
theorem gemmBodyStep_inv :
    GemmLoopInv (runGemm s gemmBodyStep) ... (k + 1)
      (sum + memA * memB) ∧
    (runGemm s gemmBodyStep).preds 1 = true ∧
    (runGemm s gemmBodyStep).mem = s.mem
```

The supporting lemmas isolate the tail: `gemmBodyStep_counter` gives
`V0061 = k + 1`, `gemmBodyStep_pred` gives `P1 = (k < 63)`, `gemmBodyStep_sum`
gives the new `V0062`, and `gemmBodyStep_frame` shows the row shift, column
base, pointers and memory are untouched.

What remains is the K-induction over repeated steps, the final body at
`k = 63` (where the predicate is false and the counter is not incremented),
and the epilogue store to `C`.

## Stage 72: the GEMM invariant is per-lane

`GemmLoopInv` now takes the lane:

```lean
structure GemmLoopInv (s : RealState) (aPtr bPtr cPtr : Addr) (l : Nat)
    (i j0 k sum goX : Word) : Prop where
  v58 : s.regs 58 l = zext (i <<< 6)
  v57 : s.regs 57 l = zext j0
  v61 : s.regs 61 0 = zext k
  v62 : s.regs 62 l = zext sum
  ...
```

This is what the launch supplies: each lane has its own row `i`, column base
`j0` and accumulator `sum`, while the K counter `V0061` is uniform. The earlier
`∀ l` fields forced one `i/j0/sum` across the whole warp, which no real launch
satisfies; this stage corrects that.

All stage 68-71 proofs were updated, and `gemmBodyStep_inv` is now a genuinely
per-lane inductive step. The distributed `setWidth` forms of the OR and address
expressions needed the 64-bit and `Nat` variants `or_shift_six_64`,
`nat_wordA`/`nat_wordB`/`nat_wordB_mod`.

Next is the K-induction over repeated per-lane steps and the epilogue store.

## Stage 73: the GEMM epilogue address

`gemmEpilogue` is the exit path: `add3` computes the C index `i*64 + j0 +
globalOffset[0]` in `V0080`, `mov`/`shl`/`add` turn it into the C byte address
`V0085`, then `lsc_store` writes `V0062` and the kernel returns.

```lean
theorem gemmEpilogue_address :
    (runGemm s gemmEpilogue).regs 85 l =
      (zext (i * 64 + j0 + goX)) <<< 2 + cPtr
```

The store itself writes the per-lane sum `V0062` at that address; its
word-level correctness needs the per-lane distinctness hypothesis and is the
next step, together with the K-induction over repeated loop steps.

## Stage 74: the GEMM K-induction

`Intel/GemmRealLoop.lean` iterates the one-step invariant without unfolding a
whole program. `gemmStepIter n s` applies `runGemm s gemmBodyStep` exactly `n`
times, and `gemmDot` accumulates one term per step:

```
gemmDot k 0       = 0
gemmDot k (n + 1) = gemmTerm k + gemmDot (k + 1) n
```

```lean
theorem gemmStepIter_inv :
    GemmLoopInv (gemmStepIter n s) ... l i j0 (k + n)
      (sum + gemmDot s.mem ... k n) goX ∧
    (gemmStepIter n s).mem = s.mem
```

This is the K-induction. Stating it as a recursion on states rather than a
list-append fold keeps the kernel obligations small; the earlier list-based
attempt timed out on whole-state unfolding.

The remaining GEMM pieces are the final body at `k = 63` (where `cmp.lt` is
false and the counter is not incremented), the sum `gemmDot 0 64`, and the
epilogue store at `C`.

## Stage 75: the final iteration and the total sum

`gemmFinalStep` is the `k = 63` iteration: the body plus `cmp.lt`, without the
counter increment. `gemmFinalStep_inv` proves the invariant at the same `k`
with `sum + gemmTerm k`, the exit predicate `P1 = (k < 63)`, and unchanged
memory.

`gemmDot_append` shows that the last term is appended at counter `k + n`, and
`gemmLoop_final` composes the whole loop:

```lean
theorem gemmLoop_final :
    GemmLoopInv (runGemm (gemmStepIter 63 s) gemmFinalStep) ... 63
      (gemmDot s.mem (aPtr/4) (bPtr/4) i j0 goX 0 64) goX ∧
    (runGemm (gemmStepIter 63 s) gemmFinalStep).preds 1 = false ∧
    (runGemm (gemmStepIter 63 s) gemmFinalStep).mem = s.mem
```

So 63 loop steps plus the final body accumulate all 64 terms and leave the
exit predicate false. The remaining piece is the epilogue store at `C` and the
final output statement.

## Stage 76: the epilogue store at C

`gemmEpilogue_mem` exposes the exact store vector of the epilogue:

```lean
theorem gemmEpilogue_mem :
    (runGemm s gemmEpilogue).mem =
      storeVec s.mem 32 ((runGemm s gemmEpilogue).regs 85)
        (fun l => low32 (s.regs 62 l))
```

At lane `l`, with a word index `w` equal to the C address divided by four and
the per-lane distinctness hypothesis, `gemmEpilogue_store_at` gives
`storeVec ... w = sum`, and `gemmEpilogue_store_mem` gives the final memory:

```lean
theorem gemmEpilogue_store_mem :
    (runGemm s gemmEpilogue).mem w = sum
```

The explicit `w` keeps the dependent index out of the statement; the final
output theorem will instantiate `w = cPtr/4 + (i*64+j0+goX).toNat`.

## Stage 77: the real GEMM's end-to-end output

`realGemm_output` composes the loop, the final body and the epilogue:

```lean
theorem realGemm_output :
    (runGemm (runGemm (gemmStepIter 63 s) gemmFinalStep) gemmEpilogue).mem w =
      gemmDot s.mem (aPtr/4) (bPtr/4) i j0 goX 0 64 ∧
    (runGemm (runGemm (gemmStepIter 63 s) gemmFinalStep) gemmEpilogue).halted = true
```

for a lane `l < 32`, an admitted launch (`GemmLoopInv` at `k = 0`, `sum = 0`,
plus the pointer/index bounds), aligned A/B/C pointers, and
`w = cPtr/4 + (i*64+j0+goX).toNat`.
`nat_wordC` turns the C byte address into that word index, and
`gemmEpilogue_halted` covers the return.

So one real, unmodified IGC `_main_0` integer GEMM is now decoded, executed,
and proved to write `C[i*64+j] = sum_k A[i*64+k] * B[k*64+j]`, under the
stated alignment, bounds and per-lane (race-freedom) hypotheses.

## Stage 78: SEND, SBID and the register scoreboard

`Intel/SendSbid.lean` models the SEND mechanism behind `lsc_load.ugm` and
`lsc_store.ugm`:

- `issueLoad` / `issueStore` assign a fresh token (an SBID), mark it pending,
  and capture the load's memory value or the store's value.
- `complete` marks a token done; `wait` succeeds only on a done token.
- `commitLoad` writes a completed load's captured value to its destination
  register; `commitStore` writes a completed store's value to memory.
- `loadPipeline`, `storePipeline` and `addOnePipeline` are the load-add-store
  shape of the real add-one kernel.

The proved part of the contract:

```lean
theorem wait_pending : ... -> wait s t = none
theorem wait_done    : ... -> wait s t = some s
theorem loadPipeline_value  : (loadPipeline s reg addr).regs reg = s.mem addr
theorem storePipeline_value : (storePipeline s addr val).mem addr = val
theorem addOnePipeline_value : (addOnePipeline s addr reg tmp).mem addr = s.mem addr + 1
```

`SendAssumptions` and the module header name the modelled-but-not-printed part:
fair completion, sample-at-issue memory, the register scoreboard as the wait,
and no token reuse while pending. The assembly text does not print SBIDs, so
those are assumptions, not facts read from the dump.

## Stage 79: a real DPAS instruction, decoded

The DPAS model's two-atom split (`dpasSlab_two_atoms`) is the 8x16x16
SYCL-TLA atom. A real compiled FMHA fp8 kernel uses a different shape:

```
dpas.8x8 (16|M0) r383:f null:f r39:hf8 r335.0:hf8 {Atomic,Fwd,$6.dst}
```

`Intel/RealDpas.lean` records the instruction with provenance (sha256
`b0449b8c…85a3`, platform/options redacted) and decodes it:

```lean
theorem realFmhaDpas_form :
    parseDpas "dpas.8x8" "(16|M0)" "r383:f" "r39:hf8" "r335.0:hf8" =
      some ⟨.m8n8, 16, .hf8, .f32⟩
theorem fmhaDpas_not_tlaAtom : DpasShape.m8n8 ≠ DpasShape.m8n16
theorem fmhaDpas_depth : DpasType.hf8.k = 32
```

So the compiled FMHA atom is 8x8x32 with an `f32` accumulator, not the
model's 8x16x16. The existing `dpasSlab_two_atoms` theorem stays scoped to the
SYCL-TLA fp16/fp32 configuration; the fp8 FMHA path needs its own 8x8x32 atom.
That is a mapping result the review asked for, and it is a negative one.

## Stage 80: zero times infinity is invalid

`Fp16Value.vstep` treats every finite operand times an infinity as an
infinity. IEEE-754 makes `0 * inf` an invalid operation. `Intel/Fp16Ieee.lean`
adds the refined step:

- `vstepIEEE`: NaN absorbs; `inf * inf` keeps the same sign and is NaN for
  opposite signs; zero times an infinity is NaN; a non-zero finite operand
  times an infinity is an infinity.
- `vstepIEEE_zero_left` / `vstepIEEE_zero_right`: the invalid cases, with
  payload `0`.
- `foldValIEEE_fin`: all-finite operands still compute exactly the machine
  accumulation.
- `foldValIEEE_ne_fin`: a non-finite accumulator never becomes finite.
- `vstep_zero_inf_old`: the old step returns an infinity there, so the
  refinement changes exactly the invalid operation.

The payload policy is explicit: an invalid operation produces `NaN` with
payload `0`; the stage-61 NaN-payload propagation rules are unchanged. This is
not yet a full IEEE FMA: subnormals, exponent overflow/underflow, signed zero
and rounding are still outside the class model.

## Stage 81: hardware conformance for the real GEMM

Issue #63's P1 conformance item: a differential test between actual Intel GPU
execution and the formal model.

- `Tools/conformance/gemm_conformance.cpp` runs the 64x64x64 integer GEMM with
  the dump's source shape and deterministic inputs, checks every output against
  a CPU reference, and prints a 32-bit checksum.
- `Tools/conformance/gemm_eval.lean` evaluates the Lean `gemmDot` on the same
  inputs.
- Recorded run: compiler oneAPI 2026.2.0, Level-Zero runtime 1.18.40867; the
  device is an Intel discrete GPU with product/PCI details withheld per policy.

Result: the GPU prints `C00=-2 C11=-5 C6363=4 checksum=4294967290 bad=0`; the
Lean model's unsigned forms are `4294967294 4294967291 4` and its full
4096-output checksum is `4294967290`. Both sides agree bit-for-bit.

This is a conformance test, not a proof; the end-to-end theorem remains
`realGemm_output`. The dump was compiled with oneAPI 2026.1 and this run with
2026.2, so it tests the source-level kernel semantics on the same GPU family,
not the exact binary.

## Stage 82: a real SIMD vector add, imported

A second real kernel, generated on the Intel GPU with IGC dumps:
`c[i] = a[i] + b[i]` over 1024 `int`s, oneAPI DPC++ 2026.2.0, `zeinfo` 1.74,
`SimdSize=32`, `PerThreadInputSize=64`, sha256 `9efa09a6…b928`; platform and
options redacted. `Intel/Examples/RealVectorAdd.lean` is generated by
`Tools/parse_igc.py`; predicated mnemonics such as `(!P3) goto` and `(P6) sel`
are kept as one opcode.

This dump introduces the SIMD forms the add-one/GEMM dumps did not use:

- masked `(M5, 16)` moves,
- `cmp` against a register, predicate `and`/`or`,
- `sel` under a predicate,
- scaled `flat(base)[0x4*index]` loads and stores.

The coverage module measures the gap: the decoder reads 18 of 41 instructions
and refuses 23 (`realVectorAdd_rejectedOps`). Labels decode.

It also exposed a fail-closed hole: `parseExec` used to ignore the mask, so
`(M5, 16)` would have been read as `(M1, 16)`. It now accepts only M1/M1_NM;
`masked_mov_rejected` proves the M5 form is refused. The hardware run of this
kernel printed `bad=0 sum=4294967289`.

Next: predicate/mask/`sel` semantics and scaled memory operands, then the
vector-add effect theorem.

## Stage 83: scaled memory and a straight-line vector add

The straight-line `nd_range` vector add introduces a scaled global operand:

```
lsc_load.ugm  V0057:d32  flat(V0056)[0x4*V0055]:a32u
lsc_store.ugm flat(V0061)[0x4*V0055]:a32u  V0060:d32
```

`loadScaled` / `storeScaled` now decode this form: a scalar base register plus
a per-lane 32-bit index at byte scale four. The semantics computes
`base + (index <<< 2)` and reads the base at element zero (`readScalarWith`).

`Intel/Examples/RealVectorAddFlat.lean` is generated from the real dump
(oneAPI DPC++ 2026.2.0, `zeinfo` 1.74, `SimdSize=32`,
`PerThreadInputSize=64`, sha256 `d05c6952…30d4`, platform/options redacted).
`Intel/VectorAdd.lean` adds the `.decl` tables and proves the index:

```lean
vaId = localSize * r0 + zeroExtend(localId) + globalOffset
theorem vaPreamble_id : V0055 = zeroExtend (vaId ...)
theorem realVectorAddFlat_decoded_length : ... = some 10
```

The whole straight-line kernel decodes, including the scaled loads and store.
The loop vector-add's coverage moves from 18/41 to 21/41; the remaining 20
refusals are the masked moves, predicate `cmp`/`and`/`or`, `sel` and the
predicated `goto`s. The hardware run of the `nd_range` source is `bad=0`.

Next: the load/add/store effect for this kernel, giving
`c[id] = a[id] + b[id]` per lane.

## Stage 84: the vector add's loads and sum

With the scaled address decoded, the straight-line vector add's data path is
proved:

```lean
theorem vaLoadA : V0057 = zeroExtend (mem (aWord + id))
theorem vaLoadB : V0059 = zeroExtend (mem (bWord + id))
theorem vaAdd   : V0060 = zeroExtend (mem (aWord + id) + mem (bWord + id))
theorem vaTail_halted : (runVA s (vaPreamble ++ vaTail)).halted = true
```

`vaWordNat` turns the scaled address `base + 4*index` into the word index
`base/4 + index`; `vaPreamble_pointers` and `vaPreamble_mem` carry the pointer
and memory frame through the preamble.

The remaining piece is the scaled store and its frame: `c[id] = a[id] + b[id]`
at each lane, with unrelated words unchanged.

## Stage 85: the real vector add, end to end

`vaMem` exposes the final memory as a store vector over the C addresses; then
`vaStore` and `vaFrame` give the effect:

```lean
theorem realVectorAdd_effect :
    (runVA s (vaPreamble ++ vaTail)).halted = true ∧
    (runVA ...).mem (cPtr/4 + id l) =
      s.mem (aPtr/4 + id l) + s.mem (bPtr/4 + id l) ∧
    (∀ w, (∀ l', l' < 32 -> w ≠ cPtr/4 + id l') ->
      (runVA ...).mem w = s.mem w)
```

So the real, straight-line `nd_range` SIMD vector add writes
`c[i] = a[i] + b[i]` at each lane, preserves every unrelated word, and halts,
under aligned A/B/C pointers, the index bounds and per-lane distinctness. The
hardware run of the same source is `bad=0`.

## Stage 86: DPAS atom shapes, quantified

The real FMHA form and the SYCL-TLA atom are now both recorded as data:

```lean
def tlaXeF16Atom : DpasAtomShape := ⟨8, 16, 16, .f16, .f32⟩
def fmhaFp8Atom  : DpasAtomShape := ⟨8, 8, 32, .hf8, .f32⟩
```

`realFmhaDpas_atom` ties the decoded `dpas.8x8` instruction to the FMHA atom;
`fmha_atom_not_tla` records the N difference. `atomsPerTile` quantifies the
consequence for a K=32 tile:

```lean
theorem fmha_fp8_k32_atoms : atomsPerTile fmhaFp8Atom.k 32 = 1
theorem tla_f16_k32_atoms  : atomsPerTile tlaXeF16Atom.k 32 = 2
```

So the compiled FMHA fp8 mainloop issues one 8x8x32 DPAS per K=32, while the
SYCL-TLA fp16 path issues two 8x16x16 DPAS instructions — the existing
`dpasSlab_two_atoms` split. The atom mapping is now explicit in both directions.

## Review #63 response

`Intel/REVIEW_63.md` maps every priority in the review to the stages and
artifacts that address it, lists the acceptance criteria, and separates the
trusted base from the remaining open work.

## Stage 88: the 8x8x32 atom's dataflow

`fmhaAtom` gives the decoded FMHA fp8 atom a mathematical operation: accumulate
a depth-32 dot into an 8x8 C tile at `(i, j)`.

```lean
theorem fmhaAtom_correct :
    fmhaAtom A B C i j m n =
      C (i + m) (j + n) + dotMatFrom A B (i + m) (j + n) 0 32
theorem fmhaAtom_shape : fmhaFp8Atom.m = 8 ∧ ... .n = 8 ∧ ... .k = 32
```

So the decoded 8x8x32 form is tied both to its operand types (stage 79/86)
and to the depth-32 matrix dot (via `dpasSlab_eq_dotMatFrom`). Register packing
and the operand layout of the real `r39:hf8`/`r335.0:hf8` pair, and the FMHA
kernel execution, remain open.

## Stage 89: negative tests for scale and wait

Two load-bearing negative results, complementing the decoder rejections:

```lean
theorem va_scale_load_bearing :
    ((0 + (zext 1 : Addr)) <<< 2).toNat / 4 = 1 ∧
    (0 + zext 1 : Addr).toNat / 4 = 0
theorem wait_issueLoad_stalls  : wait (issueLoad s reg addr) s.next = none
theorem wait_issueStore_stalls : wait (issueStore s addr val) s.next = none
theorem commitLoad_pending  : commitLoad s t reg = s   -- when t is pending
theorem commitStore_pending : commitStore s t addr = s -- when t is pending
```

The first shows a wrong address calculation (dropping the four-byte scale)
hits a different word. The SEND lemmas show that waiting or committing before
completion stalls or writes nothing, so the model cannot silently observe an
in-flight value.

## Stage 90: per-lane predicates

`RealState.preds` is now indexed by predicate and lane. `cmp.lt` writes the
comparison on every active lane; a different predicate or an inactive lane is
untouched:

```lean
theorem cmpLt_lane     : (cmpLt n p src imm w).preds p l = decide (low32 (src l) < imm)
theorem cmpLt_other    : p' ≠ p -> (cmpLt ...).preds p' l = s.preds p' l
theorem cmpLt_inactive : ¬ l < n -> (cmpLt ...).preds p l = s.preds p l
```

The GEMM's uniform branch reads lane 0 (`runRealCF`), so all its control-flow
proofs are unchanged; the vector-add loop's per-lane predicate logic now has a
model to build on. Execution masks `(M1, …, M5, …)`, `sel`, predicated `goto`
and the grid-stride loop remain.

## Stage 91: predicated select

The decoder now accepts the vector-add dump's `(P6) sel` form, and `stepWith`
selects each lane independently:

```lean
theorem sel_lane : (stepWith alias typeOf s (.sel n p dst a b)).regs (alias dst.num) l
  = if s.preds p l then readSrcWith alias s a l else readSrcWith alias s b l
```

Both the destination region check and the GEMM destination-count invariant cover
the new instruction. The vector-add decoder's accepted list therefore includes
the two selects; only the M5 masks, predicate `and`/`or` and predicated `goto`s
remain rejected in that dump.

## Stage 92: execution masks decoded

`parseExec` now returns an `Exec` record rather than a bare size:

```lean
structure Exec where
  size   : Nat
  offset : Nat
  noMask : Bool
```

The offset follows the vISA M1-M8 table (M1 = 0, M2 = 4, …, M5 = 16, M8 = 28),
and `_NM` is retained. `execMask_M5` checks the offset, `masked_mov_decodes`
shows that a real `(M5, 16)` move keeps its mask, and `parseExec_rejects_M9`
keeps the mask range closed. The vector-add decoder now accepts all six M5
moves; the remaining twelve refusals are the predicate `cmp`/`and`/`or` forms
and the two predicated `goto`s.

This stage is decoding only: `stepWith` still uses the execution size and does
not yet apply the mask offset to lane selection or partial-register writes.

## Stage 93: predicate `and` and `or`

The two predicate-logic forms in the vector-add loop now decode and execute:

```lean
theorem predAnd_lane : (stepWith ... (.predAnd e p a b)).preds p l =
  (s.preds a l && s.preds b l)
theorem predOr_lane  : (stepWith ... (.predOr e p a b)).preds p l =
  (s.preds a l || s.preds b l)
```

Both write only active lanes, preserve other predicates and preserve inactive
lanes; the six frame/lane theorems are in the axiom audit. The vector-add
decoder now accepts 33 of 41 instructions. The remaining eight refusals are the
four register `cmp.lt`s, two `cmp.eq`s and two predicated `goto`s.

## Stage 94: register comparisons

The vector-add loop's comparisons test two GRF regions rather than an
immediate. `cmpLtReg` and `cmpEqReg` decode and compare the low 32 bits per
lane, writing the destination predicate only on active lanes. `cmpLtReg_lane`,
`cmpEqReg_lane` and their predicate/lane frame lemmas are in the audit.

The decoder now accepts 39 of 41 vector-add instructions; only the two
predicated `goto`s remain.

## Stage 95: predicated gotos decoded

The predicated-branch mnemonic now parses any predicate and both polarities:
the literal `(!P1) goto` special case became `parsePredGoto`, with
`predicated_gotos_decode` checking the real `(!P3)` and `(!P6)` forms. All 41
vector-add instructions (46 statements including five labels) decode.

Control flow is still the documented uniform model: `runRealCF` reads lane 0.
This stage closes decoding, not divergent branch execution; per-lane branch
masks and re-convergence remain open.

## Stage 96: masked moves

Masked moves now have their own instruction, `movMasked`, rather than sharing
the total-write `mov` semantics. `writeMaskedWith` uses the mask's channel
offset and preserves destination elements outside the active window;
`srcIndexRegion` includes the source region's vertical and horizontal stride.

```lean
theorem maskedMov_unit_lane : (stepWith ... (.movMasked e dst src)).regs
  (alias dst.num) (dst.dstIndex (e.laneIndex l)) =
  readSrcIndexed alias s src (e.laneIndex l)   -- when lane l is active
```

The theorem is scoped to unit-stride destinations. The real dump also has two
stride-two destinations (`V0081(2,0)<2>` and `V0081(2,1)<2>`); their write
logic is present but their lane law is the next refinement. Other instructions
still use their pre-mask semantics, so this is the first partial execution of
`(M5, 16)`, not a complete SIMD mask model.

## Stage 97: stride-two masked destinations

`maskedMov_stride2_lane` closes the destination-shape gap:

```lean
theorem maskedMov_stride2_lane : (stepWith ... (.movMasked e dst src)).regs
  (alias dst.num) (dst.dstIndex (e.laneIndex l)) =
  readSrcIndexed alias s src (e.laneIndex l)   -- when dst.hstride = 2
```

An active lane writes `base + 2 * (lane - maskOffset)`, matching the real
`V0081(2,0)<2>` / `V0081(2,1)<2>` forms. The write helper already supported
this layout; the stage supplies the checked lane law. Masked execution is now
covered for all six real M5 moves. General mask application outside moves and
the loop effect remain open.

## Stage 98: masked-move frames and a negative mask test

The masked-move laws now compose:

```lean
theorem maskedMov_frame     : preds, mem and halted are unchanged
theorem maskedMov_other_reg : every other register is unchanged
theorem mask_offset_load_bearing :
  lane 0 is inactive under M5, lane 16 is active, but lane 16 is inactive if
  the same instruction is read as M1
```

The last theorem is the negative test for stage 92: a decoder that dropped the
mask would still pass syntax checks but would activate the wrong lane set.

## Stage 99: packed DPAS operands

The real FMHA instruction's operands are now given their ISA layouts:

- A (`r39:hf8`) and C (`r383:f`) are row-major register-file data;
- B (`r335.0:hf8`) is column-packed, with depth `k` in byte `k % 4` of dword
  `n` in GRF `k / 4` after the base;
- `fmhaRealPackedAtom_correct` connects those packed operands to
  `fmhaAtom_correct`;
- `fmhaRealB_address` checks one concrete B address.

The GRF width is parameterised (8 or 16 dwords); the real instance uses 16.
This models the documented layout, while the compiler's choice of operand
bases remains transcribed from the dump.

## Stage 100: packed addresses are collision-free

The layout maps are explicit and proved injective over their valid ranges:

```lean
theorem fmhaBAddr_injective    : distinct (k, n) -> distinct B addresses
theorem fmhaAAddr_injective16  : k < 32 -> distinct A addresses
theorem fmhaCAddr_injective16  : n < 8 -> distinct C addresses
```

Thus two different logical A, B or C elements cannot alias the same register
byte in the modelled 16-dword layout. This is a property of the layout, not a
statement about the compiler's chosen operands or values.

## Stage 101: DPAS register bases from the dump

`parseDpasRegs` reads the register number and optional subregister from each
DPAS operand. `realFmhaDpas_regs` proves the real line decodes to
`C = r383, B = r335.0, A = r39`, and
`fmhaReal_uses_decoded_bases` proves those are exactly the bases used by the
packed layout. The operand bases are no longer bare numbers in the packing
module; they are tied back to the instruction text.

## Stage 102: a packed DPAS known-answer test

`fmhaRealPackedAtom_ones` executes the modelled atom on a concrete register
file whose packed A and B bytes are all one and whose C region is zero. The
32-deep fp8 dot yields exactly 32:

```lean
theorem fmhaRealPackedAtom_ones :
  fmhaAtom (fmhaRealA fmhaOnesRegs) (fmhaRealB fmhaOnesRegs)
    (fmhaRealC fmhaOnesRegs) 0 0 0 0 = 32
```

The proof rewrites with `fmhaRealPackedAtom_correct` and kernel-evaluates the
32-step accumulation. This is a model-level smoke test for the packing and
atom, not a hardware conformance run.

## Stage 103: destination regions use `<hstride>`

The parser had been reading every one-field region as the source shorthand
`<vstride;1,0>`. For a destination, the field is a horizontal stride:

```
mov (M5, 16) V0081(2,0)<2> V0082(1,0)<1;1,0>
```

must decode to destination `row = 2, vstride = 1, hstride = 2`, not
`vstride = 2, hstride = 0`. `parseDstGrf` now handles destinations separately;
`masked_stride2_decodes` pins the real form, and all explicit instruction lists
were updated. `Grf.dstSimple` now means a unit-stride destination.

This was a real correctness bug: the old decoded M5 stride-two moves would
have fallen through the masked-write helper without writing their destination.

## Stage 104: the loop vector add's real tables and index

The original dump behind `Intel/Examples/RealVectorAdd.lean` was located
locally, including its `.decl` table. `Intel/VectorAddLoop.lean` now transcribes
the aliases, register types and element counts and proves the exact preamble:

```lean
theorem vaLoopPreamble_id :
  (runVAL s vaLoopPreamble).regs 59 l =
    zext localSize * zext r0 + (localId l).zeroExtend 64 + zext globalOffset
```

The result is the real 64-bit loop index. `vaLoopPreamble_mem` shows the
preamble changes registers only.

This also exposes the next model boundary: `V0059` is a qword-per-lane
register and `V0061` is its dword view. The current `RealState` stores one
64-bit slot per element and models register-number aliases, not bitwise
dword/qword views, so the pack/select loop body still needs a dword-level
register model before its effect can be claimed.

## Stage 105: dword storage and qword views

`Intel/DwordView.lean` supplies the missing storage layer:

```lean
abbrev DRegs := Nat → Word
def qwordOf (r : DRegs) (i : Nat) : Addr
def setQword (r : DRegs) (i : Nat) (v : Addr) : DRegs
```

It proves dword write/read laws, that `setQword` splits into low and high
dwords, that the qword round trip is exact (`qwordOf_setQword`), and that
writing an unrelated dword preserves the qword. This is the foundation needed
to model `V0061` as a dword view over the qword-per-lane `V0059`.

## Stage 106: the real loop body's memory effect

`Intel/VectorAddLoopBody.lean` proves the exact four instructions at
`_0_009`:

```lean
theorem vaLoopBody_store_at :
  (runVAL s vaLoopBody).mem (cPtr.toNat / 4 + idx l) =
    s.mem (aPtr.toNat / 4 + idx l) + s.mem (bPtr.toNat / 4 + idx l)
```

`realVectorAdd_body_prefix` checks the decoded prefix, `vaLoopBody_sum`
proves the add result, and `vaLoopBody_mem` gives the store-vector form. The
proofs use the real pointer/index aliases and the per-lane 64-bit index.

This is one loop-body memory step, not the whole loop: the qword/dword
pack/select update of `V0059` remains the next stage.

## Stage 107: the 24-lane pack layout

The native assembly resolves the M5 destination question:

```
mov (16|M0)  r20.0<1>:d  r15.0<2;1,0>:d
mov (16|M16) r21.0<1>:d  r17.0<2;1,0>:d
```

The M5 destination is the relative row window (`r21.0`, dwords 8..23), not a
channel-shifted out-of-range address. The overlap dwords 8..15 receive the
same values, so the combined two-move result is `dst[j] = src[2*j]` for
`j < 24`. The same pattern holds for the odd-dword high half and the final
writeback into `V0059`.

`Intel/LoopPack.lean` formalizes this as `packEven24`, `packOdd24` and
`writeId24`, proving the 24-lane values and the qword writeback
(`writeId24_qword`). This is the pack/writeback layout; composing it with the
actual `sel`/branch instructions remains.

## Stage 108: loop-carried ID selection

The continuation decision is now expressed as a per-lane selection:

```lean
def selectId (old new : Nat → Addr) (takeNew : Nat → Bool) : Nat → Addr :=
  fun l => if takeNew l then new l else old l

theorem writeId24_selected_qword :
  qwordOf (writeId24 r (low of selected) (high of selected)) l =
    selectId old new takeNew l
```

The low/high pack and writeback reconstruct the selected 64-bit index exactly
for every active lane. This isolates the data-update law from the remaining
instruction-level `sel` and branch composition.

## Stage 109: end-to-end loop-body effect

The real index preamble and the real load/add/store body are composed:

```lean
theorem realVectorAdd_loop_effect :
  (runVAL (runVAL s vaLoopPreamble) vaLoopBody).mem
    (cPtr / 4 + id l) = s.mem (aPtr / 4 + id l) + s.mem (bPtr / 4 + id l)
```

for an active lane `l < 24`, where `id l` is the exact 64-bit index computed by
the preamble. `vaLoopPreamble_frame` records that the preamble preserves the
three pointers and memory, and `vaLoopPreamble_bodyPre` builds the body
precondition.

For this range kernel the index stride is `globalSize`, so after one body
`id + globalSize ≥ globalSize`; the next continuation test is false and the
loop exits. The instruction-level branch/termination proof is the remaining
step; the per-lane output effect itself is now proved.

## Stage 110: loop termination arithmetic

`vaLoopNext_not_lt` proves that after adding `globalSize` (with no 64-bit
overflow) the next index cannot satisfy `next < globalSize`. Thus this range
kernel executes at most one body per lane. The result is the arithmetic side
of termination; the remaining work is to connect it to the decoded predicated
branch sequence.

## Stage 111: global-size guard

`VaLoopSizePre` records the two dwords of the 64-bit global size.
`vaLoopPreamble_size` proves the preamble copies them into `V0049`; the loop
uses `V0065` as their alias. `vaLoopSize` assembles the 64-bit value,
`vaLoopGuard` is the continuation predicate, and `vaLoopNext_guard_false`
proves the guard is false after one stride. This connects the size constant to
the termination arithmetic; the decoded compare/branch sequence remains.

## Stage 112: per-lane control flow

`runRealCFLaneWith` extends the control-flow interpreter with an explicit lane:
`gotoIf` reads that lane's predicate instead of the uniform lane-0 bit.
`runRealCFLaneWith_zero` proves it agrees with the existing interpreter at lane
0, and `runRealCFLane_gotoIf_taken` / `_not_taken` expose the two branch cases.

This is the control-flow piece needed to connect the loop guard and
termination facts to the decoded `sel`/branch sequence without assuming
uniformity across all lanes.

## Stage 113: the decoded loop and its real branch sites

`Intel/VectorAddLoopProgram.lean` materializes all 46 decoded statements and
proves `realVectorAdd_decoded_eq`. It exposes the exact label indices and both
real predicated branch sites:

```lean
theorem vaLoop_first_body  : P3 lane = true  -> pc 17 falls through to 18
theorem vaLoop_first_exit  : P3 lane = false -> pc 17 jumps to 44
theorem vaLoop_second_select : P6 lane = true  -> pc 35 falls through to 36
theorem vaLoop_second_exit   : P6 lane = false -> pc 35 jumps to 44
```

These are the decoded per-lane branch paths. The remaining composition is to
show the predicates are the proved guard/termination values.

## Stage 114: the first guard predicate

`Intel/LoopGuard.lean` proves that the five instructions at PCs 12-16 compute
the 64-bit guard from the packed low/high halves:

```lean
theorem vaLoopP3_guard :
  (runVAL s vaGuardBlock).preds 3 lane =
    vaLoopGuard (vaLoopSize lo hi) (vaLoopSize sizeLo sizeHi)
```

The proof reduces the compare/and/compare/or sequence and uses a bitvector
lemma equating the lexicographic low/high comparison with the assembled
64-bit comparison. The remaining connection is to derive the low/high
register facts from the pack moves.

## Stage 115: the second guard predicate

`vaGuardBlock2` covers the symmetric five instructions at PCs 30-34.
`vaLoopP6` and `vaLoopP6_guard` prove that the second continuation predicate
is the same lexicographic/64-bit guard, now from the increment's packed halves
in `V0075`/`V0076`. Both real guard blocks are therefore covered.

## Stage 116: packed halves of a qword ID array

`idDwords` is the dword view of a qword-per-lane ID array. `packLow_dword` and
`packHigh_dword` prove the 24-lane even/odd packs select exactly the low and
high dwords of each qword. This connects the pack layout to the register-halves
premises used by the guard predicates.

## Stage 117: the native M1/M5 windows

`m1Pack` and `m5Pack` encode the two native move windows. `m5_m1_even` and
`m5_m1_odd` prove the M5 row-1 move overwrites the overlap with identical
values, so the pair is exactly the 24-lane even/odd pack. This closes the
move-window dataflow at the dword-model level.

## Stage 118: the loop's dword-view step

`stepLoop` gives `mov`/`movMasked` the correct dword view for the two packed
source registers `V0061` and `V0074`; other instructions delegate to the
unified `stepVAL`. `stepLoop_mov61_unit` and `stepLoop_mov74_unit` prove the
active-lane destination value for both dword-view sources.

This bridges the dword-pack model to an executable step over the real program.

## Stage 119: masked dword-view moves

`writeMaskedWith_other_reg` proves a masked write cannot disturb another
register. `stepLoop_movMasked61_unit` and `stepLoop_movMasked74_unit` extend the
dword-view lane laws to the masked move form used by the M5 pack. These are
the lemmas needed to compose the actual two-move pack.

## Stage 120: executing the real low pack

`vaPackLow_value` executes the actual M1+M5 low pack through `stepLoop`:

```lean
theorem vaPackLow_value :
  low32 ((runRealWith stepLoop s vaPackLow).regs 62 j) =
    (ids j).truncate 32   -- for j < 24, when V0059 holds ids
```

This proves the real two-instruction sequence produces the low halves used by
the first guard comparison.

## Stage 121: executing the real high pack

`vaPackHigh_value` is the high-half counterpart:

```lean
theorem vaPackHigh_value :
  low32 ((runRealWith stepLoop s vaPackHigh).regs 63 j) =
    ((ids j) >>> 32).truncate 32   -- for j < 24
```

Both real M1+M5 packs now execute through the dword-view step and produce the
register halves consumed by the guard comparisons.

## Stage 122: both packs in one state

`vaPackBoth_value` composes the low and high packs:

```lean
theorem vaPackBoth_value :
  low32 result.regs 62 j = (ids j).truncate 32 ∧
  low32 result.regs 63 j = ((ids j) >>> 32).truncate 32
```

The proof also shows the high pack preserves `V0062` and the low pack
preserves `V0059`, so both halves remain valid after sequential execution.

## Stage 123: the first guard from executed packs

`vaLoopP3_packed` instantiates the guard theorem with the executed low/high
packs. For every active lane it yields

```lean
theorem vaLoopP3_packed :
  P3 = vaLoopGuard (ids j) (vaLoopSize sizeLo sizeHi)
```

from the packed register halves and the two size-dword facts. The remaining
work is proving those size-register facts survive the packs.

## Stage 124: P3 with preserved size dwords

The four pack moves preserve `V0049`, and `vaPackBoth_preserves49` lifts that
to the composed pack. `vaLoopP3_packed_full` uses those facts to derive
`P3 = id < globalSize` directly from the launch size dwords, with no remaining
size assumption about the post-pack state.

## Stage 125: the increment's low pack

`vaPackIncLow_value` executes the M1+M5 low pack from `V0074` into `V0075`
through `stepLoop`, proving the register contains the low dwords of the next
IDs for lanes 0..23.

## Stage 126: the increment's high pack

`vaPackIncHigh_value` is the high-half counterpart: the M1+M5 moves from
`V0074` into `V0076` produce the high dwords of the next IDs for lanes 0..23.

## Stage 127: both increment packs

`vaPackIncBoth_value` composes the increment low/high packs and proves
`V0075`/`V0076` simultaneously contain the next ID halves. The high pack
preserves `V0075`, and the low pack preserves the `V0074` source register.

## Stage 128: increment packs preserve the size dwords

`vaPackIncBoth_preserves49` proves all four increment-pack moves leave
`V0049` untouched; `vaPackIncBoth_preserves49_low32` exposes the form used by
the second guard. The P6 path therefore does not need a post-pack size
assumption.

## Stage 129: full P6 from executed increment packs

`vaLoopP6_packed_full` composes the executed increment packs, preserved size
dwords and the second guard:

```lean
theorem vaLoopP6_packed_full :
  P6 = vaLoopGuard nextId globalSize
```

Both continuation predicates are now derived from the actual executed packs
and launch size facts.

## Stage 130: decoded branch composition

`Intel/LoopControl.lean` composes the decoded branch sites with the proved
guard values:

- `vaLoopP3_branch_exit` / `_fallthrough` at PC 17;
- `vaLoopP6_branch_exit` / `_fallthrough` at PC 35;
- `vaLoop_branch_paths` packages both decisions.

## Stage 131: the increment add

At PC 25, `vaLoopIncAdd_value` proves the loop computes
`V0072[l] = V0059[l] + V0067[0]`, the next ID per lane, and
`vaLoopIncAdd_preserves49` keeps the size dwords available for P6.

## Stage 132: executing the decoded P3 prefix

`Intel/LoopP3Exec.lean` proves the decoded PC 8..16 slice is exactly the pack
plus first guard and that running it sets `P3` to the proved guard on every
active lane.

## Stage 133: executing the decoded P6 prefix

`Intel/LoopP6Exec.lean` proves the decoded PC 26..34 slice is exactly the
increment packs plus second guard and that running it sets `P6` to the proved
next-ID guard.

## Stage 134: executing the decoded body slice

`Intel/LoopBodyExec.lean` proves PC 21..24 is exactly `vaLoopBody` and that
`stepLoop` agrees with `stepVAL` there, transferring the proved
`C[index] = A[index] + B[index]` effect to the actual decoded slice.

## Stage 135: executing the decoded entry slice

`Intel/LoopEntryExec.lean` proves the decoded PCs 18--20 are the two labels
and the stride move, preserving memory, predicates and `V0059` while writing
`V0067[0]` from `V0068`/`V0037`.

## Stage 136: per-lane end-to-end control path

`Intel/LoopEndToEnd.lean` composes the decoded entry, body, increment and
second-guard slices with the per-lane interpreter. `vaLoop_lane_body_exit`
proves that a lane entering at PC 17 with `P3 = true` reaches the exit branch
at PC 44 when `P6 = false`; `vaLoopP6_false_of_range` derives that exit from
the range-completion fact.

The body's store effect is proved in `Intel/LoopBodyExec.lean`, but transporting
it through the remaining slices is still open.

## Stage 137: per-lane memory effect on the decoded path

`Intel/LoopMemoryTransport.lean` proves the post-body increment/guard slices
preserve memory, transports the entry state into `VaLoopBodyPre`, and connects
the decoded body store to the full path. `vaLoop_lane_body_exit_mem` and
`vaLoop_lane_body_exit_with_guard_mem` state the resulting
`C[id] = A[id] + B[id]` effect on the PC 44 target state.

## Stage 138: deriving the path guards from the decoded prefix

`Intel/LoopGuardPath.lean` removes the abstract `P3`/`P6` hypotheses from the
stage-137 path. `vaLoopCFP3` executes the nine decoded instructions at PC 8--16
and lands at PC 17. `vaLoopP3Prefix_preserves_reg` and
`vaLoopBodySlice_preserves_reg` are the prefix/body frames, `vaLoopPreP6_regs72`
computes the pre-guard index as `V59 + V37`, and `vaLoopPreP6_preserves49`
keeps the bound registers intact. `vaLoop_lane_body_exit_pc8_mem` then starts
at PC 8 and needs only the real P3 guard, the range bound, and the body's
memory-safety hypotheses.

## Stage 139: per-location visibility and release/acquire

`Intel/MemoryVisibility.lean` adds a small memory model: each location has a
store log with a visible prefix, plain writes stay pending, a release fence
publishes the whole log, and an acquire fence is identity in the cacheless
model. `read_write_same`, `write_write_order` and `read_never_unwritten` state
the coherence laws; `release_acquire_message_passing` proves that observing a
released flag returns the published data, and `without_release_stale_observable`
shows the release is load-bearing. The module docstring lists the model
assumptions and the parts that remain outside it.

## Stage 140: the decoded kernel entry from PC 0

`Intel/LoopKernelEntry.lean` runs the eight decoded instructions at PC 0--7
(the label, the prologue and the six index operations) and proves the register
facts needed at PC 8: the size dwords, the per-lane index and the pointer
frames. `vaLoop_kernel_pc0_mem` composes those facts with stage 138, so the
kernel's `C[id] = A[id] + B[id]` effect now starts at PC 0 with the launch
registers, the size constant and the three pointers.

## Stage 141: generic execution-mask laws

`Intel/MaskExec.lean` supplies the reusable laws behind masked execution:
`Exec.laneActive_not_noMask` and `Exec.laneActive_noMask` characterize the
active window, `Exec.laneIndex_lt_size` and `Exec.laneIndex_injective_on_active`
cover operand indices, and `writeMaskedWith_unit_coverage` states that a
unit-stride masked write touches exactly the destination images of its active
lanes and fixes every other element. `writeMaskedWith_commute_unit` gives the
footprint condition under which two masked writes commute, and the `_NM` laws
record that `_NM` means "no channel mask" rather than an empty mask.

## Stage 142: FMHA atom value refinement and tile composition

`Intel/FmhaAtomTile.lean` refines the coded FMHA 8x8x32 atom at the value
level. `fmhaAtom_eq_slab` and `fmhaAtom_eq_dpas` identify it with one depth-32
`dpas` at the same origin, `fmhaAtom_eq_sum_halves` and `fmhaAtom_eq_two_dpas`
split that step into two K=16 halves, and the `fmhaGrid2x1`/`fmhaGrid2x2`
lemmas show that atoms over disjoint 8x8 accumulator blocks compose into the
pointwise sum of their depth-32 deltas. The fp8 element encoding remains the
assumption recorded in `Intel.RealDpas`.

## Stage 143: predicated lanes write nothing

`Intel/LoopKernelInactive.lean` covers the false side of the decoded `gotoIf`
at PC 17. `vaLoopP3Prefix_mem` shows the pack/guard prefix is memory-only
neutral, and `vaLoop_lane_inactive_mem` proves that a lane whose real P3 guard
is false runs from PC 0 to the PC 44 exit with memory exactly unchanged. No
pointer or aliasing hypothesis is needed: the lane never reaches the body.

## Stage 144: reaching `ret`

`Intel/LoopKernelExit.lean` runs the PC 44 exit label and the decoded `ret`.
`vaLoopCFLane_exit_halted` proves the halt flag, `vaLoop_pc8_exit_halted`
carries that through the PC 8 path, and `vaLoop_kernel_pc0_effect` combines
the halt with the stage-140 memory effect: from PC 0, an active lane halts at
`ret` with `C[id] = A[id] + B[id]`.

## Stage 145: global/SLM disjointness and workgroup barriers

`Intel/SlmAliasing.lean` refines the immediate-visibility SLM model with the
stage-139 visibility model. `MixedState` keeps global and workgroup-private SLM
in separate address spaces, so `gstore_slm_frame`, `sstore_global_frame`,
`sload_gstore` and `gload_sstore` give the aliasing frames. A workgroup barrier
is a full release/acquire fence: `wgBarrier_slmInvariant` publishes every
pre-barrier SLM log, `sload_wgBarrier_sstore` reads the stored tile back, and
the producer/consumer theorems include a negative test showing the barrier is
load-bearing.

## Stage 146: grid-stride indices and store composition

`Intel/GridStride.lean` isolates the value-level grid-stride loop.
`strideId start stride k = start + k * stride`, `strideId_guard_true_before`
and `strideId_guard_false_at_bound` give the two guard sides under the exact
in-range boundary, and `strideId_pairwise_distinct` proves positive strides
produce distinct addresses under the no-wrap bound. `gridStore_correct`
composes `C[id_k] = A[id_k] + B[id_k]` over `n` iterations and keeps every
other word at its initial value. The module notes the literal "`start < size`
implies all `k < n` are in range" statement is false and uses the correct
boundary instead.

## Stage 147: SBID fields in an encoded SEND descriptor

`Intel/SbidEncoding.lean` makes the abstract `Token := Nat` of the SEND model
concrete. It documents one transcribed descriptor layout (SBID at bits
`[8, 16)`), defines `sbidOf`/`mkDesc`, and proves `sbidOf_mk`,
`distinct_sbids_distinct_tokens`, the two-SBID pending/all-done progression,
and that waiting on or committing one token does not consume the other.
`loadPipelineSbid_value` reuses the pipeline facts on an encoded descriptor.
Out-of-range SBID fields are rejected. The layout is a model assumption, not
a binary reading: the dumps do not print SBIDs.

## Stage 148: fp8 E4M3 decode for the FMHA atom

`Intel/Fp8Decode.lean` models the low-precision element path of the coded FMHA
atom. It decodes E4M3FN (bias 7, subnormals, `S.1111.111` as NaN, no infinity)
into an exact fixed-point value, proves the exact values of `1.0`, `1.5`,
`2.0`, `0.5`, zero, the minimum subnormal and the maximum finite, and defines
`fmhaAtomFp8` over fp8 tiles. `fmhaAtomFp8_eq_fmhaAtom` connects it to the
existing atom when every read element is non-NaN, and the concrete all-ones and
unit-tile theorems check the 32-term atom by computation.

## Stage 149: IEEE fp16 addition rounding

`Intel/IeeeFp16Add.lean` proves a restricted IEEE-754 fp16 addition result.
`fp16_add_single_rounding` states that an exact-grid sum needs no rounding;
`fp16_add_halfway_even` and `fp16_add_halfway_even_mantissa` prove the
tie-to-even rule; and `fp16_add_no_double_rounding` proves that the
decode/add/encode path performs exactly one rounding. The module also records
that a general nested-rounding identity is false
(`double_rounding_counterexample`) and documents the proved class: normalized
finite operands, a supplied destination exponent, no subnormals, signed zeros,
NaN payloads, overflow to infinity or FMA. It is not a full IEEE FMA.

## Stage 150: register-level FMHA DPAS execution

`Intel/FmhaExec.lean` executes the decoded FMHA DPAS on a register file.
`fmhaDpasStep_c` / `fmhaDpasStep_atom` show the C block at the decoded base is
`fmhaAtom` over the register-file tiles, `fmhaDpasStep_frame` fixes everything
outside the C block, and `fmhaDpasStep_decoded` specializes to the decoded
`⟨383, 335, 0, 39⟩` bases. The two-atom theorems on C bases 383 and 391 show
disjoint updates commute and sum pointwise. The logical tile addressing is a
documented model assumption; the dump gives bases, not the full physical
layout.

## Stage 151: mask-aware execution for the loop body

`Intel/MaskedBody.lean` gives non-mov instructions their execution masks.
`stepMasked` applies `Exec.laneActive`/`Exec.laneIndex` to `add`, `add3`,
loads and stores: inactive destination lanes keep their prior values and
inactive store lanes emit no write. `stepMasked_*_reg_full` and the store
agreement lemmas show that full 32-lane controls reproduce `stepWith`, and the
`vaLoopBody_runMasked_*` theorems transfer the body's
`C[id] = A[id] + B[id]` effect to the masked semantics. The module also
records the footprint caveats: an inactive-store frame needs address
disjointness, and offset masks compress destinations by lane index.

## Stage 152: cross-lane race freedom

`Intel/KernelRaceFree.lean` proves that the kernel's lane writes are disjoint
when the launch ids are distinct. `vaLoopId_injective` and
`vaLoopId_pairwise_distinct` follow from `BitVec` addition cancellation,
`vaLoopKernel_cAddress_ne` and `vaLoopKernel_writes_disjoint` give the C-word
addresses, and `vaLoop_kernel_pc0_mem_of_laneDistinct` discharges the stage-140
`hdistinct` hypothesis from lane injectivity. The counterexample theorems show
that injectivity is load-bearing: a constant `localId` makes two lanes alias.

## Stage 153: composing the 32 lane stores

`Intel/WorkgroupEffect.lean` composes the per-lane stores into one workgroup
result. `laneStoresAt_correct` proves that after applying one
`C[id] = A[id] + B[id]` store per id, every written word holds its sum and
every other word keeps its initial value. `laneIds_nodup` derives the required
duplicate-freedom from launch-id injectivity, and `vaLoop_workgroup_correct`
instantiates the result to the 32 `vaLoopId` lanes. This is the observable
workgroup memory once race freedom (stage 152) is known, not a new concurrent
semantics.

## Stage 154: write-through cache coherence

`Intel/CacheCoherence.lean` adds one workgroup cache over the visibility model.
`CacheState` pairs the shared `VisState` with per-location cache lines;
`load` hits the cache or fills from global, `store` is write-through,
`invalidate` drops lines, and `flush`/release fences publish pending writes.
`load_store_same`, `invalidate_load_global` and `flush_publishes` are the core
laws; `cache_message_passing` proves the producer/consumer pattern with
invalidate, and the negative test shows a stale line is observable without it.
The docstring lists the assumptions: write-through, no write-allocate, one
cache per workgroup, no coherence traffic, full-barrier fences.

## Stage 155: register-level FMHA mainloop

`Intel/FmhaMainloop.lean` iterates stage 150's DPAS step over T depth slabs.
`fmhaMainloopStepAt_zero` and `_succ` are the recurrence,
`fmhaMainloopStepAt_c` states the C-block result as `dpasRun`,
`fmhaMainloopStepAt_c_dotMat` gives the K = T*32 dot product, and
`fmhaMainloopStepAt_frame` fixes everything outside the C block. The T=2
specializations match the two-atom and K=16-half decompositions, and the pair
theorems show disjoint C blocks compose. The logical packing is the same model
assumption as stage 150; tail/partial K and hardware layout remain open.

## Stage 156: fp16 special values and overflow

`Intel/IeeeFp16Special.lean` extends stage 149 to the special-value cases.
`decodeFull` covers all 65536 words (finite subnormals at `2^-24`, distinct
signed zeros, tagged NaN/Inf), and `decodeFull_of_decode` agrees with the
normalized decoder. The module proves signed-zero rules, exact subnormal and
subnormal-to-normal crossings, ties-to-even bit examples, the exact overflow
threshold `65520`, NaN/Inf propagation with a documented left-NaN payload
convention, and counterexamples showing flush-to-zero and verbatim sNaN
preservation are not IEEE behavior. It is still not a full IEEE FMA: general
round-to-nearest for every binade, exception flags and fused multiply-add
remain outside it.

## Stage 157: coherence traffic between two caches

`Intel/CacheTraffic.lean` models two workgroup caches over one shared
visibility state. `TwoCache` has producer and consumer caches;
`writeThroughBroadcast` stores and synchronously invalidates the other cache,
and `TwoCacheCoherent` states that every valid line equals the visible global
value. `producer_write_broadcast_consumer_observes` proves the fresh read, the
negative tests show the stale line without the broadcast, and
`producerPublishBroadcast_message_passing` covers the data-then-flag pattern.
Assumptions: write-through, no write-allocate, one line per address per cache,
synchronous broadcast invalidation, no directory/ownership protocol or relaxed
atomics.

## Stage 158: the decoded loop-back block

`Intel/LoopGridStrideControl.lean` executes PCs 36--43: the `_0_010` label,
the two `sel` instructions and the four 16-lane writeback packs, then the
`goto` back to `_0_009` at PC 20. `vaLoop_loopBack_id` proves the qword view of
`V0059` becomes `selectId old (old + stride) takeNew` for lanes below 24, and
`vaLoop_loopBack_is_strideId` identifies this as one `strideId` step.
`vaLoop_lane_second_body` proves the intended second-iteration store on the
value-level reentry state.

The module also records an open modeling gap: after the decoded dword-view
writeback, `regs 59 l` for `l < 24` holds dword slot `l`, while the PC 21 load
reads `regs 59 l` as a qword lane. `vaLoopLoopBack_dword_counterexample`
proves the naive all-lane reconstruction is false, so a fully literal second
iteration needs a dword/qword coalescing step in the existing semantics.

## Stage 159: directed fp16 rounding

`Intel/IeeeFp16Directed.lean` adds round-toward-zero, round-down and round-up
for the fp16 value model. It proves the directed bounds, exact-grid fixed
points, that ties-to-even always lies between down and up, and subnormal /
first-normal-binade results under every mode. The overflow table is exact:
toward zero saturates at signed `65504`, up-positive and down-negative go to
infinity above `65504`, and the other directions saturate. Bit-level examples
and counterexamples show where the modes differ. General per-binade RNE,
exception flags and FMA remain open.

## Stage 160: dword/qword coalescing adapter

`Intel/DwordCoalesce.lean` supplies the adapter for the stage-158 gap.
`coalesceDword` merges the two dword slots of a qword lane, `coalesceReg59`
rewrites only `V0059`, and `coalesce_writeback` proves the coalesced loop-back
value is `selectId old (old + stride) takeNew` for `l < 24`.
`coalesced_bodyPre` gives the body preconditions and
`vaLoop_lane_second_body_literal` proves the literal second-iteration store
`C[idx] = A[idx] + B[idx]`. The raw model still has the dword/qword gap
(`coalesce_raw_counterexample`); coalescing is the explicit hardware
interpretation.

## Stage 161: n-iteration grid-stride induction

`Intel/LoopMultiIteration.lean` lifts stage 160 to `n` iterations.
`vaLoop_coalesced_iteration_step` is the exact PC 21 to PC 21 iteration with
coalesced re-entry and `id + stride`; `vaLoop_coalesced_iteration` is the
guard-shaped induction concluding index `strideId id stride n` and every prior
`C[id_k] = A[id_k] + B[id_k]`, under `VaLoopIterMemorySafe`;
`vaLoop_coalesced_iteration_two_literal` matches stage 160, and
`vaLoop_coalesced_iteration_branch`/`_exit` connect the loop to the stage-136
exit. The lane bound remains `l < 24`; lanes 24--31 keep the raw dword slots.

## Stage 162: directory/ownership coherence

`Intel/CacheDirectory.lean` adds a synchronous directory with per-location
ownership and sharer sets. `readRequest` shares a line, `writeRequest` and
`writeWithOwnership` acquire exclusive ownership and invalidate sharers, and
`DirectoryInvariant` states owner uniqueness, read-only sharers and fresh valid
lines. `writeWithOwnership_invalidates_sharers`, `readAfterWrite_fresh` and
`no_stale_after_ownership_transfer` are the core laws;
`writeWithOwnership_message_passing` covers data-then-flag. Negative tests show
a write without ownership transfer and a read that ignores the directory can
both observe stale data. Request queues, write-back dirty lines and relaxed
atomics remain outside the model.

## Stage 163: FMHA tail and partial K

`Intel/FmhaTail.lean` models `K = T*32 + r` with `0 < r < 32` by zero-padding
the operand depth beyond `K`. `tailSlab_eq_dotMatFrom` proves the padded tail
slab equals the partial dot product over `[T*32, T*32+r)`, and
`fmhaMainloopTail_c` gives the T full slabs plus tail as `C + dotMat ... K`.
The `r = 0` and `T = 0` specializations reduce to stage 155 and to a short K;
the frame law fixes everything outside C. Zero-padding is a value-level
idealization; masked/partial DPAS hardware behavior is not modeled.

## Stage 164: general fp16 round-to-nearest-even

`Intel/IeeeFp16GeneralRne.lean` selects the destination binade for a finite
exact sum (`destExp`, `destQuantum`, `destMant`), proves the quantum bounds and
that `roundScaled` is IEEE round-to-nearest-even at that quantum with
ties-to-even inherited from `roundEvenNat`. `addGeneral_fin` covers every
finite exact sum below the stage-156 overflow threshold, across all subnormal
and normal binades through exponent 30, and agrees with `addFull` on the
previously covered classes. The overflow branch stays with stage 156;
exception flags and FMA remain outside the model.

## Stage 166: fp exception flags

`Intel/FpExceptionFlags.lean` adds a sticky flag set (`invalid`, `divByZero`,
`overflow`, `underflow`, `inexact`) with union algebra and fold monotonicity.
`addFlags` classifies fp16 addition: NaN operands and opposite infinities are
invalid, at/above the stage-156 threshold is overflow, a rounded value that
differs from the exact sum is inexact, and underflow is tiny-after-rounding
plus inexact. `addFlags_exact_none`, `addFlags_inexact_iff`,
`addFlags_overflow` and the invalid cases are proved.
`finAddFlags_underflow_false` shows a decoded fp16 addition never raises
underflow (tiny sums are exact on the `2^-24` grid); a finer-grid witness
exercises the rule. Hardware traps, sticky lane state and FTZ/DAZ are not
modeled.

## Stage 167: relaxed atomics and store buffers

`Intel/RelaxedAtomics.lean` models `relaxed`, `release`, `acquire`, `acqRel`
and `seqCst` over a per-location store buffer. `later_store_observed_earlier_
pending` and `relaxed_message_passing_stale` show the relaxed reordering gap;
`releaseAcquire_message_passing` and `releaseAcquire_no_stale` prove the
release/acquire invariant; `seqCstProgram_eq_releaseAcquireProgram` and
`seqCst_outcomes_subset_releaseAcquire` state the seq_cst relation. Fences
drain the buffer (`sbReleaseFence_published`, `sbReleaseFence_idem`), and
visibility is monotone. Assumptions: per-location FIFO, cacheless global
memory, no store-to-load forwarding, fences as full barriers.

## Stage 168: write-back caches and request queues

`Intel/CacheWriteBack.lean` adds dirty lines, eviction and FIFO request queues.
`writeBack` marks a line dirty, `evict`/`flushLine`/`flushAll` publish it, and
`queue_drain_preserves` proves that draining a queue equals the direct
sequential execution. `WBCoherent` (clean lines equal global, dirty lines are
owned) is preserved by every operation; `dirty_only_divergence` isolates the
divergence. The negative tests show that dropping a dirty line loses the write
and that a flush ignoring dirty lines leaves global stale. Assumptions:
write-back, write-allocate, one line per address, synchronous eviction; no
directory traffic, bank conflicts or hardware aliasing in this module.

## Stage 169: SLM banks and swizzling

`Intel/SlmBanks.lean` models 32 word-addressed SLM banks. `bankOf`, `banksOf`,
`maxConflict` and `transactionCount` give the conflict/cost model;
`consecutive_conflictFree` shows a warp's consecutive words are conflict-free,
`maxConflict_stride2_zero` gives the 2-way stride-2 conflict, and
`broadcast_transactionCount` covers broadcast. The XOR swizzle
`swizzleRow_conflictFree`/`swizzleColumn_conflictFree` removes both row and
column conflicts, with exact bank sets and costs; `maxConflict_naiveColumn`
and `naiveColumn_transactionCount` are the negative baseline. Assumptions: 32
banks, one request per lane group, no dual-porting, bank-width or arbitration
effects.

## Stage 170: fp16 fused multiply-add

`Intel/IeeeFp16Fma.lean` models a fused multiply-add. `productScaled_spec`
gives the exact signed product at `2^-48`; `fmaScaled` adds the third operand
before any rounding; `fmaDestExp`/`fmaDestQuantum` select the destination
binade. `fmaScaled_eq_rne` proves one round-to-nearest-even at that quantum
with ties-to-even, and `fma_fin` covers finite operands below
`4095 * 2^52`. `fma_double_rounding_counterexample` shows product-first
rounding differs from the fused result. `fmaFlags_*` covers NaN quieting,
`0 * inf` invalid, infinity, overflow and inexact. Traps, sticky lane state,
FTZ/DAZ, directed rounding and hardware FMA timing are not modeled.

## Stage 171: sticky per-lane flags

`Intel/FpFlagLanes.lean` models architectural sticky per-lane flags.
`LaneFlags` has `getLane`/`setLane`/`orLane`; `sticky_set` and `sticky_monotone`
prove flags never clear. `warpFlags` folds a lane group,
`warpFlags_projects_lane` gives the per-lane projection, and
`warpFlags_iterate`/`kernelFlags_eq_iteration_union` commute the lane and
iteration folds. Concrete overflow/inexact and invalid examples are included;
`lastWrite_loses_earlier_inexact` shows a non-sticky state loses a flag.
Trap/mask behavior, trap delivery and physical flag registers are not modeled.

## Stage 172: directed-rounding FMA

`Intel/IeeeFp16FmaDirected.lean` adds round-down, round-up and round-toward-
zero to the fused multiply-add. It proves the directed bounds and fixed
points, brackets stage 170's RNE result between down and up, gives
tie-to-even down/up bit examples and the exact overflow table per direction
(toward zero saturates at signed 65504; up-positive/down-negative go to
infinity above 65504; the other directions saturate). Product-zero reduces to
stage 159's directed add. `fmaDirected_up_ne_split` shows directed FMA is not
directed-product-then-directed-add. Traps, FTZ/DAZ, tininess-before-rounding
and hardware timing are not modeled.

## Stage 165: review stage map

`Intel/REVIEW_63.md` now carries a single stage index for stages 137--164
with their PR numbers and one-line results, and the stack range is updated to
`#64-#166`. No Lean declarations change in this stage.

## Stage 551: the block-106 PV schedule instance

`Intel/FmhaPvBlock106.lean` instantiates the rolling-error law at the
recorded block-106 schedule — rescale at PC 1502 (`r106 *= r7.0`), then
the atoms at 1579 (`B46/A26`) and 1585 (`B30/A18`). The run is
`((x * r7.0) + slab1) * 1 + slab2`, the spec steps are `(s, d1)` and
`(1, d2)`, and the error budget evaluates to `e0 * |s| + (b1 + b2)`.

Gates: `lake build Intel`; audit **4766 theorems, 2611 documented exceptions, 0 native-certificate theorems**.

## Stage 550: per-register coverage of the PV rescales

`Intel/FmhaPvRescaleCover.lean` proves the 96 rescale destinations cover
`r106..r201` exactly: every register in the range is scaled by its
recorded `r7` element (`pvRescale_reg`), and every register below `r106`
— in particular the first four accumulator blocks `r74..r98` — is framed
by the rescale run (`pvRescale_reg_low`).

Gates: `lake build Intel`; audit **4759 theorems, 2606 documented exceptions, 0 native-certificate theorems**.

## Stage 549: the base-30 B tile for the eight-deep read

`Intel/FmhaQkB30Tile.lean` pins the base-30 B tile for the eight-deep
BF16 read (`k < 8`): a single `r30:8` load (PC 1026) covers it, since
`n + k/8 = n < 8` throughout. The coverage gap recorded at stage 548
therefore concerns only the sixteen-deep flat read (`k >= 8`).

Gates: `lake build Intel`; audit **4755 theorems, 2602 documented exceptions, 0 native-certificate theorems**.

## Stage 548: the base-22 B tile and the base-30 gap

`Intel/FmhaQkB22Tile.lean` covers the base-22 BF16 B tile with the
`r30:8` load (PC 1026) and the `r22:8` load (PC 1027) — interior and
boundary — and records an explicit coverage gap for the base-30 tile:
its boundary register `r38` lies outside every recorded QK load window.

Gates: `lake build Intel`; audit **4752 theorems, 2600 documented exceptions, 0 native-certificate theorems**.

## Stage 547: the QK B-window tiling

`Intel/FmhaQkB10Tile.lean` covers the base-10 BF16 B tile: after the
`r18:4` load (PC 1023) and the `r10:8` load (PC 1024), every depth
`k < 16` and column `n < 8` reads a memory tile — the `r10:8` tile while
`n + k/8 < 8` and the `r18:4` tile at the boundary `n + k/8 = 8`.

Gates: `lake build Intel`; audit **4743 theorems, 2595 documented exceptions, 0 native-certificate theorems**.

## Stage 546: the QK A-window tiling

`Intel/FmhaQkTile.lean` proves how the four Q-side four-register loads
fill the base-10 A tile: after PCs 1011, 1012, 1023 and 1010, every
depth `k < 16` of `r10` reads the memory tile of the covering load, with
the offset lane (`qkA10_tiled_0` through `qkA10_tiled_3`). The window
frame and load-step lemmas that make the composition work are part of
the module.

Gates: `lake build Intel`; audit **4739 theorems, 2592 documented exceptions, 0 native-certificate theorems**.

## Stage 545: count-generic load windows

`Intel/FmhaLoadWindowGen.lean` generalizes the load-to-tile bridges from
the fixed 16- and 31-register windows to an arbitrary window
`⟨base, c⟩`, with explicit side conditions that the read lane lies
inside the window, and instantiates them on the QK^T reloads: PC 1024
(the eight-register `r10:8` B load) and PC 1010 (the four-register
`r22:4` A load).

Gates: `lake build Intel`; audit **4725 theorems, 2584 documented exceptions, 0 native-certificate theorems**.

## Stage 544: the P chains with their registers

`Intel/FmhaPChainsFull.lean` carries the sixteen recorded chains with
their exp/add/move PCs and the three register fields, proves they run in
program order and cover `r14..r29`, and applies the stage-543 flat view
to every chain: each chain's moved word is the half-up BF16 rounding of
its exponential on every flat lane.

Gates: `lake build Intel`; audit **4713 theorems, 2576 documented exceptions, 0 native-certificate theorems**.

## Stage 543: the P chain in the flat view

`Intel/FmhaPChainView.lean` transports the P chain through `flatView`:
the moved word is the high half of the flat source lane
(`gWordAt_pMoveReg_flatView`), so the chain law becomes a flat-lane
statement — the high half of the added exponential's flat lane is the
half-up BF16 rounding (`pChain_flatView`).

Gates: `lake build Intel`; audit **4707 theorems, 2570 documented exceptions, 0 native-certificate theorems**.

## Stage 542: the per-block atom program counters

`Intel/FmhaBlockPcs.lean` unifies the PV atom PC lists
(`pvDpasPcs = pvInterleavePcs`), pins the atom PCs of every block (two
per PV block, eight per QK^T block), and rewrites the QK^T phase sum per
block as its initial value plus an eight-element slab sum.

Gates: `lake build Intel`; audit **4704 theorems, 2567 documented exceptions, 0 native-certificate theorems**.

## Stage 541: the per-block slab structure

`Intel/FmhaBlockSums.lean` pins the slab counts: every PV accumulator
block is its initial value plus exactly two recorded slabs, and every
QK^T block plus exactly eight. The PV phase sum is rewritten per block as
`init + s1 + s2`.

Gates: `lake build Intel`; audit **4696 theorems, 2559 documented exceptions, 0 native-certificate theorems**.

## Stage 540: verification status refresh

`Intel/FMHA_PREFILL_STATUS.md` and `Intel/FP32_MODEL_STATUS.md` are
refreshed to cover stages 516-539: the epilogue error chain, the
interleaving censuses, the P provenance and pipeline indexes, the P
chains, the layout reconciliation, the PV rescales and the scaled
accumulation. The open list is rewritten around the current gaps (QK
reload windows, P-chain transport, PV schedule instantiation, epilogue
gluing, hardware conformance, MUFU budgets).

Gates: no Lean changes; the stage-539 audit stands (4690 theorems, 2553 documented exceptions, 0 native-certificate theorems).

## Stage 539: the remaining V-tile reloads

`Intel/FmhaVReload.lean` extends the load-to-BF16 bridge from PC 1543 to
the other five V reloads: PCs 1545, 1606 and 1636 feed the `r30` BF16 B
tile, and PCs 1609 and 1624 feed `r46`. Each load is parsed
(`parseLoad…`), its lanes are shown active, and `load…_feeds_bf16B`
identifies the loaded window with the memory tile at the effective
address. All six recorded V reloads now have load semantics.

Gates: `lake build Intel`; audit **4690 theorems, 2553 documented exceptions, 0 native-certificate theorems**.

## Stage 538: the flat view of the split encoding

`Intel/FmhaLayoutView.lean` completes the layout bridge at the lane level.
`flatView` reads a split register file as 16-element registers (elements
`0..7` of `r`, then elements `0..7` of `r + 1`); under it the split lane
laws for the exp, add and mul steps coincide with the flat
`writeTlaMasked` lane law, and `split_flat_agree` shows both encodings
compute the same word on every lane. The epilogue chain and the
exp/repack chain therefore describe the same lanes.

Gates: `lake build Intel`; audit **4669 theorems, 2542 documented exceptions, 0 native-certificate theorems**.

## Stage 537: the error-bounded rolling accumulator

`Intel/ScAccError.lean` lifts the closed form to the machine steps. The
per-step law bounds `|acc' - (a*s + d)|` by `|acc - a| * |s|` plus the
mul/add rounding budgets, and the run law inducts to the closed-form
budget `e0 * Π|s| + Σ b_i * Π_{j>i}|s_j|` (the stage-536 fold at the
absolute scales). The bit-level multiply and add stay behind the
irreducible wrappers `scMul`/`scAdd`, bridged to `fp32Mul`/`f32AddNormal`.

Gates: `lake build Intel`; audit **4662 theorems, 2537 documented exceptions, 0 native-certificate theorems**.

## Stage 536: the scaled-accumulation closed form

`Intel/ScAcc.lean` defines the rolling accumulator `acc := acc * s + d`
and proves its closed form — `init * (s1*...*sn)` plus the scale-weighted
slab sum — with the append laws (products multiply, terms add weighted).
This is the numeric target of the PV rescale schedule once composed with
the slab independence of stage 535.

Gates: `lake build Intel`; audit **4650 theorems, 2529 documented exceptions, 0 native-certificate theorems**.

## Stage 535: the PV slabs survive the rescales

`Intel/FmhaScaledPv.lean` proves that the interleaved PV rescale run never
disturbs a DPAS slab: every atom reads its A slab below `srcA + 8 ≤ 74`
and its B slab below `srcB + 8 ≤ 74`, all under `r106` where the rescales
live. Each slab is therefore unchanged by the run (`pvSlab_of_frame`,
`pvRescaleRun_slab`), and so is every block's slab sum
(`pvRescaleSlabSum`), which composes with `pvPhase_sums`.

Gates: `lake build Intel`; audit **4645 theorems, 2524 documented exceptions, 0 native-certificate theorems**.

## Stage 534: the flat bridge and the r4 correction

The split-window modules are corrected: the epilogue muls scale by the
reciprocal in `r4` (produced by `math.inv r4` at PC 1774), not `r7`, and
their statements now use `r4.j`. New `Intel/FmhaLayoutFlat.lean` closes
the flat end of the bridge for the stored tile: for `k < 8` the flat
epilogue step `writeTlaMasked` and the split step `splitMul` compute the
same word. The upper flat lanes (`k = 8..15`) read elements `8..15` of
the flat source register while the split upper half reads `s + 1`; that
seam is recorded in the layout issue and does not affect the stored 8x8
tile.

Gates: `lake build Intel`; audit **4638 theorems, 2520 documented exceptions, 0 native-certificate theorems**.

## Stage 533: the split convention on every epilogue window

`Intel/FmhaLayoutWindows.lean` generalizes the stage-532 law: for any
window with destination base `d` and source base `s` whose spans are
disjoint and below the scalar register, running the eight split muls
`(d+j, s+j, j)` leaves GRF `d + k` as the source row `s + k` times
`r4.k` on elements `0..7`. The stage-532 first-window law is re-derived
from the general one, so all sixteen epilogue windows are covered by a
single theorem.

Gates: `lake build Intel`; audit **4636 theorems, 2518 documented exceptions, 0 native-certificate theorems**.

## Stage 532: the split convention on the epilogue window

`Intel/FmhaLayoutWindow.lean` proves the hardware-convention run law of
the first epilogue window. In the split encoding each `(16|M0)` mul writes
`d` and `d + 1`, so the high half of each mul is overwritten by the next
one: the stored tile `r218:8` is exactly the low halves — GRF `r(218+j)`
is the source row `r(74+j)` times `r4.j` on elements `0..7`. This resolves
the epilogue half of the layout issue.

Gates: `lake build Intel`; audit **4627 theorems, 2514 documented exceptions, 0 native-certificate theorems**.

## Stage 531: the window views of the 16 lanes

`Intel/FmhaLayout.lean` makes the relationship between the stack's two
16-lane encodings explicit. The split encoding of `pExpStep`/`pAddStep`
places lane `k` at register `d + k/8`, element `k % 8`; the flat encoding
of the epilogue muls places lane `k` in element `k` of register `d`. The
module proves the window view `flatLane`, the exp/add lane laws and the
two-register frames, and records that the encodings are not interchangeable
by a register-file relabelling (tracked as the open layout issue).

Gates: `lake build Intel`; audit **4613 theorems, 2511 documented exceptions, 0 native-certificate theorems**.

## Stage 530: the recorded P chains

`Intel/FmhaPChains.lean` pins the sixteen repack word moves and the
sixteen `(exp, add, move)` chains that feed them. Every chain runs in
program order, and the chain move destinations are exactly the P window
`r14..r29`. Together with the general chain law this covers the whole P
window by recorded exponentials.

Gates: `lake build Intel`; audit **4608 theorems, 2508 documented exceptions, 0 native-certificate theorems**.

## Stage 529: the P value chain

`Intel/FmhaPChain.lean` proves the general `exp -> add 0x8000 -> word
move` chain law: the moved word is the half-up BF16 rounding of the
exponential. It instantiates at the recorded `r41 -> r29 -> r30 -> r14`
chain, whose three instructions are pinned by the exp, half-up and
repack tables.

Gates: `lake build Intel`; audit **4601 theorems, 2501 documented exceptions, 0 native-certificate theorems**.

## Stage 528: the masked-score select block

`Intel/FmhaSelBlock.lean` pins the 63 `sel` instructions that mask the
QK^T scores at the start of the transition: their `(pc, dst)` table, the
fifteen that write the P window `r13..r29`, the uniform `(16|M0)`
execution, and the per-select value law.

Gates: `lake build Intel`; audit **4597 theorems, 2497 documented exceptions, 0 native-certificate theorems**.

## Stage 527: the half-up add block

`Intel/FmhaHalfUpBlock.lean` pins the 32 `rD = rS + 0x8000` half-up adds
of the transition: the exact `(pc, dst, src)` table, distinct
destinations, the 23 add-to-add dataflow edges (including the in-place
adds), and the lane value and half-up BF16 rounding law at every entry.

Gates: `lake build Intel`; audit **4589 theorems, 2489 documented exceptions, 0 native-certificate theorems**.

## Stage 526: the exp block's operand index

`Intel/FmhaExpBlock.lean` pins all 33 exponentials of the kernel as
`(pc, dst, src)` triples, identifies the eleven that write the P window
`r13..r29`, and carries the exp value law at the parsed entries.

Gates: `lake build Intel`; audit **4582 theorems, 2482 documented exceptions, 0 native-certificate theorems**.

## Stage 525: the PV rescale run

`Intel/FmhaPvRescaleRun.lean` executes the 96 recorded rescale muls in
program order. Each register `r106..r201` ends up multiplied by its
broadcast `r7` element taken from the pre-run state, and every register
outside the range is framed. This is the schedule half of the PV
scaled-accumulation model.

Gates: `lake build Intel`; audit **4575 theorems, 2475 documented exceptions, 0 native-certificate theorems**.

## Stage 524: the PV rescale table

`Intel/FmhaPvRescale.lean` records the interleaved accumulator rescales of
the PV phase: all 96 plain multiplies are in-place scales of `r106..r201`
by a broadcast scalar from `r7`, with register `r` scaled by
`r7.((r + 6) % 16)`. The table is complete (every PV multiply is one of
the rescales) and each register is scaled exactly once.

Gates: `lake build Intel`; audit **4571 theorems, 2471 documented exceptions, 0 native-certificate theorems**.

## Stage 523: the P window's source provenance

`Intel/FmhaPvProvenance.lean` tracks the 272-word repack trace back to its
26 source registers. Every source register is written inside the QK-to-PV
transition — by the exponent block, the offset mads, the address moves,
the repack moves and the `r30:16` scratch tile load — and the last writer
of each is recorded, so no P input word is stale. The high sources
`r31..r43` are last written by the `r30:16` load.

Gates: `lake build Intel`; audit **4563 theorems, 2463 documented exceptions, 0 native-certificate theorems**.

## Stage 522: the QK-to-PV transition

`Intel/FmhaTransition.lean` censuses the 293 instructions between the last
QK atom and the first PV atom. The P-window writes are pinned exactly:
masked-score selects, exponent offsets, the exponentials, the half-up adds
and the sixteen repack word moves. Every P register's final transition
write is a recorded repack move, and no instruction from the first PV atom
through the last PV atom writes `r14..r29`, so the PV A operands are fixed
for the whole phase.

Gates: `lake build Intel`; audit **4556 theorems, 2459 documented exceptions, 0 native-certificate theorems**.

## Stage 521: the QK phase's interleaved schedule

`Intel/FmhaQkInterleave.lean` records the QK counterpart of the PV
interleaving census. Between the 32 QK atoms the Q/K data-window writes
into `r14..r37` are exactly the 27 recorded loads and element writes, the
accumulator span `r38..r73` is written only by the DPAS atoms, and the
high operand windows `r202..r249` are never touched. The QK phase sum
therefore lifts to the raw stream unchanged; only the PV phase rescales
accumulators in place.

Gates: `lake build Intel`; audit **4547 theorems, 2450 documented exceptions, 0 native-certificate theorems**.

## Stage 520: the PV phase's interleaved schedule

`Intel/FmhaPvInterleave.lean` records the operand-write census of the 32 PV
DPAS atoms. Between consecutive atoms the only writes into the operand
windows are six `load_block2d` V-tile loads (`r30:16` and `r46:16`, three
each, at PCs 1543, 1545, 1606, 1609, 1624 and 1636): the repacked P window
`r14..r29` is stable across the whole PV phase and every V refresh is one
of the recorded loads. All other interleaved writes stay below `r14`
(scalar address arithmetic) or at or above `r106` (accumulator rescales).

Gates: `lake build Intel`; audit **4539 theorems, 2442 documented exceptions, 0 native-certificate theorems**.

## Stage 519: the full normalization run's lane error

`Intel/FmhaEpilogueFirstWindowError.lean` lifts `fmhaNormAllRun` to
`fmhaNormAllRun_error`: executing all 128 normalization muls in PC order,
every destination register's lanes are within half an ulp of the exact
product, under per-entry lane side conditions. This closes the epilogue
error chain end to end, from the sixteen window runs to the single
`fmhaNormMulOps` program.

Gates: `lake build Intel`; audit **4531 theorems, 2434 documented exceptions, 0 native-certificate theorems**.

## Stage 518: the remaining epilogue windows' value errors

`Intel/FmhaEpilogueFirstWindowError.lean` extends the window error
composition to the remaining fourteen normalization windows (windows 3-16,
PCs 1796-1953): every destination register's lanes are within half an ulp
of the exact product under per-lane side conditions, and
`FmhaEpilogueRemainingWindowErrorSummary` gathers the fourteen runs.

Gates: `lake build Intel`; audit **4529 theorems, 2432 documented exceptions, 0 native-certificate theorems**.

## Stage 517: the second epilogue window's value error

`Intel/FmhaEpilogueFirstWindowError.lean` extends the window error
composition to the second normalization window (`r210..r217`, PCs
1785-1793): all eight destination registers' lanes are within half an
ulp under per-lane side conditions.

Gates: `lake build Intel`; audit **4514 theorems, 2417 documented exceptions, 0 native-certificate theorems**.

## Stage 516: the first epilogue window's value error

`Intel/FmhaEpilogueFirstWindowError.lean` lifts the per-entry half-ulp
law to the first normalization window: under per-lane product side
conditions, all eight destination registers' lanes are within half an
ulp of the exact products.

Gates: `lake build Intel`; audit **4512 theorems, 2415 documented exceptions, 0 native-certificate theorems**.

## Stage 515: completing the text-check cleanup

Five more files carried extra final newlines flagged by
`Tools/check_lean_text.py` (`IeeeFp16FmaDirected.lean`,
`GemmRealLoop.lean`, `FmhaLseHorner.lean`,
`FmhaEpilogueOrderAll.lean`, `DwordCoalesce.lean`). This stage cleans
them; the whole tree now passes the text checker. No Lean declarations
change.

Gates: `lake build Intel`; audit **4509 theorems, 2412 documented
exceptions, 0 native-certificate theorems** (unchanged).

## Stage 514: whitespace maintenance for the text checks

`Tools/check_lean_text.py` flagged pre-existing trailing whitespace and
extra final newlines in five files (`TlaFmhaPhys.lean`,
`TlaOperandWindow.lean`, `TlaPExpChain.lean`, `Fp32Encode.lean`,
`Fp32Value.lean`). This stage cleans them; the checker and the build
are green. No Lean declarations change.

Gates: `lake build Intel`; audit **4509 theorems, 2412 documented
exceptions, 0 native-certificate theorems** (unchanged).

## Stage 513: the exp-chain moves are prefill repack moves

`Intel/Fp32ExpFootprint.lean` checks that the four recorded
exp -> add -> repack chain moves (`⟨17,7⟩`, `⟨14,30⟩`, `⟨21,14⟩`,
`⟨25,18⟩`) are actual moves of the prefill word-repack list.

Gates: `lake build Intel`; audit **4509 theorems, 2412 documented exceptions, 0 native-certificate theorems**.

## Stage 512: the `r14` exp-chain readers among the PV atoms

`Intel/Fp32ExpFootprint.lean` records that eight PV atoms read the `r14`
repack window — the destination of the recorded exp -> add -> repack
chain (`exp1318_add1388_mov1394`) — and lists them in program order.

Gates: `lake build Intel`; audit **4508 theorems, 2412 documented exceptions, 0 native-certificate theorems**.

## Stage 511: the exp block's register footprint

`Intel/Fp32ExpFootprint.lean` parses the 33 `math.exp` instructions and
their 32 distinct destination registers. The 16-lane windows cover the
whole `r42` QK^T block in place, while `r58` is untouched — so the PV
atoms overlapping `r42` are fed by the exp block and those overlapping
`r58` by operand loads.

Gates: `lake build Intel`; audit **4506 theorems, 2410 documented exceptions, 0 native-certificate theorems**.

## Stage 510: FMHA prefill verification status report

`Intel/FMHA_PREFILL_STATUS.md` documents the prefill pipeline (QK^T
DPAS, the exp block, PV DPAS, `inv`, epilogue), the covering theorem
families, and the precise open items (load/exp composition,
schedule-local reloads, epilogue gluing, hardware conformance, MUFU
budgets). No Lean declarations change.

Gates: `lake build Intel`; audit **4501 theorems, 2405 documented
exceptions, 0 native-certificate theorems** (unchanged).

## Stage 509: schedule-gap censuses between the QK^T and PV phases

`Intel/Fp32DpasPhaseSum.lean` records the inter-phase register facts:
QK^T reads never touch the PV accumulator blocks, PV reads are separated
from `r66`, and 16, 8 and 0 PV atoms read registers overlapping `r42`,
`r58` and `r66` respectively — the exp block rewrites those registers in
place, so composing the phases must go through the exp runner.

Gates: `lake build Intel`; audit **4501 theorems, 2405 documented exceptions, 0 native-certificate theorems**.

## Stage 508: the PV phase instantiation

`Intel/Fp32DpasPhaseSum.lean` instantiates the multi-block chain on the
whole PV phase: the sixteen accumulator blocks (74 to 194), 32 atoms in
program order, each block at its initial value plus the ordered slabs of
its own atoms. The block coverage, pair separation, block separation and
disjointness censuses are decided.

Gates: `lake build Intel`; audit **4496 theorems, 2400 documented exceptions, 0 native-certificate theorems**.

## Stage 507: the QK phase instantiation

`Intel/Fp32DpasPhaseSum.lean` instantiates the multi-block chain on the
whole QK^T phase: for each of the four accumulator blocks, running all
32 atoms in program order leaves the block at its initial value plus the
ordered slabs of its own eight atoms. The eight per-block separation
and disjointness censuses are decided.

Gates: `lake build Intel`; audit **4491 theorems, 2395 documented exceptions, 0 native-certificate theorems**.

## Stage 506: phase-interleaved DPAS sums

`Intel/Fp32DpasPhaseSum.lean` proves the general multi-block chain:
running a phase in program order, each block is its initial value plus
the ordered slabs of its own atoms, given block disjointness and per-atom
source separation. The QK^T separation censuses (pair, block, disjoint
blocks, block coverage) are decided. The phase instantiation follows.

`Fp32DpasPhaseSumSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4482 theorems, 2385 documented exceptions, 0 native-certificate theorems**.

## Stage 505: the phase runner meets the general DPAS chain

The general above-or-below slab chain already exists as
`fmhaAtomRun_fixed_acc` (`Intel/TlaFmhaPv.lean`). `Intel/Fp32DpasSum.lean`
bridges the stage-503 runner to it (`runFmhaDpas_eq_fmhaAtomRun`) and
re-exposes the disjunctive chain as `runFmhaDpas_acc0_sum_general`. The
DPAS-only caveat from `TlaFmhaPv` stands: composing the chains with the
load schedule is still open.

Gates: `lake build Intel`; audit **4475 theorems, 2381 documented exceptions, 0 native-certificate theorems**.

## Stage 504: the FMHA DPAS slab-value chain

`Intel/Fp32DpasSum.lean` proves the slab-value chain for FMHA atoms
writing one accumulator block: the final tile is the initial tile plus
the ordered BF16 slab sum, with the source-framing hypotheses. This
mirrors `tlaBf16Run_acc0_sum` for the parsed FMHA atoms.

`Fp32DpasSumSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4473 theorems, 2381 documented exceptions, 0 native-certificate theorems**.

## Stage 503: the FMHA DPAS phase chain

`Intel/Fp32DpasPhase.lean` runs the 64 prefill DPAS atoms in program
order: `runFmhaDpas`, the phase frame theorem for registers outside
every accumulator block, and the accumulator census (20 blocks; 4 QK^T,
16 PV). The slab-value chain follows in a later stage.

`Fp32DpasPhaseSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4470 theorems, 2381 documented exceptions, 0 native-certificate theorems**.

## Stage 502: epilogue reciprocal gluing

`Intel/Fp32EpilogueGlue.lean` glues the epilogue reciprocal to the PV
row bound: one MUFU reciprocal budget plus the PV row budget compose
into the epilogue output error via the product-of-approximations lemma.

`Fp32EpilogueGlueSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4464 theorems, 2376 documented exceptions, 0 native-certificate theorems**.

## Stage 501: FP32 model status report

`Intel/FP32_MODEL_STATUS.md` documents the completed FP32 model: the
proved theorem families, the trusted base (Classical.choice only, with
the `MufuModel` contract and the `ExpLip` constant as documented
hypotheses), and the remaining gaps (hardware conformance reference run,
concrete MUFU budgets, epilogue gluing). No Lean declarations change in
this stage.

Gates: `lake build Intel`; audit **4462 theorems, 2374 documented exceptions, 0 native-certificate theorems** (unchanged).

## Stage 500: the sub-subnormal product half-ulp value bound

`Intel/Fp32SubnormalSub.lean` completes the subnormal-times-subnormal
value bound: the word and exact product are compared on the `2^299` grid
through the fraction identity, and the encoded result is within `2^-150`
of the exact product. This closes the subnormal product family.

`Fp32SubnormalSubHalfSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4462 theorems, 2374 documented exceptions, 0 native-certificate theorems**.

## Stage 499: sub-subnormal product value scaling identities

`Intel/Fp32SubnormalSub.lean` gains the value scaling identities for the
subnormal-times-subnormal product: the `2^299` split, the inverse-pair
collapse, the scaled exact product, and the slack rate. The final
half-ulp assembly is deferred (the `2^299`-scaled unification exceeds
the elaborator budget); the identity set is complete for it.

`Fp32SubnormalSubValueSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4456 theorems, 2368 documented exceptions, 0 native-certificate theorems**.

## Stage 498: the subnormal-times-subnormal product

`Intel/Fp32SubnormalSub.lean` adds the last subnormal shape: two
subnormal fractions multiply on the `2^-149` grid with the constant shift
150. The scaled fraction is within `2^149` of `2 * f32Frac a * f32Frac b`,
and the subnormal value scaled by `2^299` reads the fraction over `2^150`.

`Fp32SubnormalSubSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4451 theorems, 2363 documented exceptions, 0 native-certificate theorems**.

## Stage 497: normal multiply flags

`Intel/Fp32MulFlags.lean` completes the multiply flag vocabulary: the
normal-multiply inexact flag is set exactly off the rounding grid, and an
overflowed product reads as zero in the class-aware value domain.

`Fp32MulFlagSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4447 theorems, 2360 documented exceptions, 0 native-certificate theorems**.

## Stage 496: the mixed product half-ulp value bound

`Intel/Fp32SubnormalMixedHalf.lean` divides the scaled-double grid bound
back into values: the encoded mixed product is within `2^-150` of the
exact subnormal-times-normal product.

`Fp32SubnormalMixedHalfSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4443 theorems, 2358 documented exceptions, 0 native-certificate theorems**.

## Stage 495: mixed product value scaling identities

`Intel/Fp32SubnormalMixedValue.lean` adds the scaled identities for the
mixed product: the subnormal value times `2^149`, the `2^150/2^149`
ratio, the AC swap, and the `2^300`-scaled exact product
`f32Frac a * f32Scaled b * 2`.

`Fp32SubnormalMixedValueSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4439 theorems, 2355 documented exceptions, 0 native-certificate theorems**.

## Stage 494: the mixed subnormal-times-normal product

`Intel/Fp32SubnormalMixed.lean` adds the remaining subnormal product
shape: a subnormal fraction times a normal significand on the `2^-149`
grid. The scaled fraction stays within `2^149` of the exact product, and
the encoded word carries the fraction over `2^149`.

`Fp32SubnormalMixedSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4433 theorems, 2349 documented exceptions, 0 native-certificate theorems**.

## Stage 493: end-to-end PV row bound

`Intel/Fp32PVRow.lean` lifts the PV term bound to a row: each term
carries its exp input, exact score, score budget and PV word pair, and
the per-term bounds sum into the row budget for the signed PV output.

`Fp32PVRowSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4427 theorems, 2347 documented exceptions, 0 native-certificate theorems**.

## Stage 492: end-to-end PV term bound

`Intel/Fp32PVTotal.lean` bounds one PV term from the score to the signed
product: the stored weight word represents the model weight, the weight
error carries the chain budget `(expErr + L*dsig)*B + A*invErr`, the PV
product carries its own budget, and the total term error is the sum of
the two.

`Fp32PVTotalSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4425 theorems, 2345 documented exceptions, 0 native-certificate theorems**.

## Stage 491: signed weighted-sum error

`Intel/Fp32SignedSum.lean` handles signed PV values:
`rat_mul_le_abs_mul_abs` gives the per-term magnitude bound, and the
quadruple termwise budgets sum into a magnitude-weighted budget for the
signed weighted sums.

`Fp32SignedSumSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4423 theorems, 2343 documented exceptions, 0 native-certificate theorems**.

## Stage 490: QK-fed attention row bound

`Intel/Fp32QKRow.lean` feeds the concrete QK dot-product budgets into the
row assembly: each key's score word is the modelled dot-product sum, the
per-key budget is the summed half-ulps of its operand pairs, and the row
output bound follows with those budgets.

`Fp32QKRowSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4420 theorems, 2340 documented exceptions, 0 native-certificate theorems**.

## Stage 489: end-to-end attention row output bound

`Intel/Fp32RowOutput.lean` assembles the chain: the termwise bridge to
the weighted predicate, the row weight budgets
`(expErr + L*dsig)*B + A*invErr`, and the final row output theorem — the
model and exp-exact weighted sums differ by at most the budget-weighted
sum.

`Fp32RowOutputSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4414 theorems, 2334 documented exceptions, 0 native-certificate theorems**.

## Stage 488: score-to-exp error propagation

`Intel/Fp32ScoreExp.lean` propagates the QK score budgets through the
MUFU exp: a score within `dsig` of the exact score produces an exp within
`expErr + L*dsig`, with `L` an explicit Lipschitz constant supplied by
the caller.

`Fp32ScoreExpSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4410 theorems, 2330 documented exceptions, 0 native-certificate theorems**.

## Stage 487: weighted-sum error composition

`Intel/Fp32WeightedSum.lean` multiplies the per-term weight budgets by
nonnegative value magnitudes: the weighted sums with the model and exact
weights differ by at most the budget-weighted sum — the bridge between
the softmax row bound and the PV dot-product bound.

`Fp32WeightedSumSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4405 theorems, 2325 documented exceptions, 0 native-certificate theorems**.

## Stage 486: softmax normalization bound

`Intel/Fp32Softmax.lean` instantiates the product-error lemma on the
softmax weight: under the `MufuModel` contract the weight error is
`expErr * |r| + |p| * invErr`, and a row of `n` weights sums the budgets
into `n * (expErr * B + A * invErr)`.

`Fp32SoftmaxSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4402 theorems, 2322 documented exceptions, 0 native-certificate theorems**.

## Stage 485: rational absolute-value bounds

`Intel/RatAbs.lean` adds the triangle inequality, `|x*y| = |x|*|y|`, and
the product-of-approximations error lemma
`|a*b - a0*b0| <= |a-a0|*|b0| + |a|*|b-b0|` with its bounded form
`da*B + A*db` — the error composition needed by the softmax
normalization.

`RatAbsSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4397 theorems, 2317 documented exceptions, 0 native-certificate theorems**.

## Stage 484: PV dot-product bound with FTZ weights

`Intel/Fp32PV.lean` composes the PV product with the class value: normal
weights use the signed half-ulp product budget, FTZ subnormal weights
contribute exact zero terms, and the PV dot-product sum is within the
summed budgets of the exact sum.

`Fp32PVSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4387 theorems, 2307 documented exceptions, 0 native-certificate theorems**.

## Stage 483: the class-aware FP32 value

`Intel/Fp32ClassValue.lean` adds `f32ClassValue`: normal words read as the
signed value, subnormals as the signed subnormal value, and zeros,
infinities and NaNs as zero. Under FTZ a flushed subnormal operand makes a
product's class value zero.

`Fp32ClassValueSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4382 theorems, 2302 documented exceptions, 0 native-certificate theorems**.

## Stage 482: dot-product half-ulp bound

`Intel/Fp32Dot.lean` instantiates the accumulation on the product model:
`fp32DotSignal`, `fp32DotExact`, `fp32DotBudget` and `WordPairOk`. Under
the per-term normal-product side conditions, the signal dot-product sum
is within the summed half-ulps of the exact sum — the QK dot-product
bound.

`Fp32DotSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4371 theorems, 2291 documented exceptions, 0 native-certificate theorems**.

## Stage 481: rational sum error accumulation

`Intel/Fp32SumError.lean` adds `ratSum` and the termwise budget predicate
`RatTermwise`: if every approximate term is within its budget of the exact
term, the approximate sum is within the summed budgets of the exact sum.
This is the reusable composition step for the QK and PV dot products.

`Fp32SumErrorSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4368 theorems, 2288 documented exceptions, 0 native-certificate theorems**.

## Stage 480: the FTZ-flushed subnormal multiply result

`Intel/Fp32SubnormalFTZ.lean` applies the flush to the stage-475 model
word: `f32SubMulWordFTZ` is the signed zero of the product sign, decodes
as `.zero`, and carries zero subnormal value.

`Fp32SubnormalFTZSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4364 theorems, 2284 documented exceptions, 0 native-certificate theorems**.

## Stage 479: DAZ operand composition

`Intel/Fp32DAZ.lean` composes the flush layer with the class multiply:
flushing is transparent on normal operand pairs, and a flushed subnormal
operand makes `fp32MulFull` return signed zero with the xor sign.

`Fp32DAZSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4360 theorems, 2280 documented exceptions, 0 native-certificate theorems**.

## Stage 478: flags of the subnormal multiply

`Intel/Fp32SubnormalFlags.lean` adds the inexact and underflow predicates.
The rounding is exact exactly on grid multiples, and an exact model result
reproduces the exact product value with zero error.

`Fp32SubnormalFlagSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4354 theorems, 2275 documented exceptions, 0 native-certificate theorems**.

## Stage 477: the FTZ flush layer

`Intel/Fp32Flush.lean` adds `f32IsSubnormal` and `f32FlushSub`: flushing
replaces a subnormal word with signed zero. The layer is idempotent,
transparent on normals and zeros, zero-valued on subnormals, and flushes
the subnormal multiply word to the signed zero of its sign.

`Fp32FlushSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4349 theorems, 2273 documented exceptions, 0 native-certificate theorems**.

## Stage 476: the subnormal multiply value bound

`Intel/Fp32SubnormalValue.lean` divides the stage-475 grid bound back into
the value domain: the encoded subnormal word is within half a subnormal ulp
(`2^-150`) of the exact product. The model also recovers the stage-471
exact product `2^-64 * 2^-64 = 2^-128` as a concrete check.

`Fp32SubnormalValueSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4338 theorems, 2266 documented exceptions, 0 native-certificate theorems**.

## Stage 475: the subnormal multiply result on the 2^-149 grid

`Intel/Fp32SubnormalMul.lean` defines the subnormal result model:
`f32SubMulShift`, `f32SubMulFrac` (the `roundShiftEven` grid rounding) and
`f32SubMulWord`. The scaled fraction times `2^151` stays within `2^150` of
the exact significand product, and the encoded word carries the fraction
over `2^149`.

`Fp32SubnormalMulSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4330 theorems, 2258 documented exceptions, 0 native-certificate theorems**.

## Stage 474: half-quantum error of the subnormal rounding

`Intel/Fp32SubnormalHalf.lean` proves `roundShiftEven` stays within half a
shift quantum of the exact quotient, the nearest-even property needed to
bound the subnormal result value.

`Fp32SubnormalHalfSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4324 theorems, 2256 documented exceptions, 0 native-certificate theorems**.

## Stage 473: exactness and bracketing for the subnormal rounding

`Intel/Fp32SubnormalBounds.lean` proves `roundShiftEven` is exact on
multiples of the shift quantum and always lies in
`[p / 2^s, p / 2^s + 1]` — the bracketing needed for the subnormal
result-value bounds.

`Fp32SubnormalBoundsSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4320 theorems, 2256 documented exceptions, 0 native-certificate theorems**.

## Stage 472: variable-shift round-to-nearest-even

`Intel/Fp32SubnormalRound.lean` adds `roundShiftEven`, the variable-shift
round-to-nearest-even core of subnormal-result rounding: zero, zero-shift,
exact multiples, and both tie directions (even stays, odd rounds up) are
proved.

`Fp32SubnormalRoundSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4315 theorems, 2256 documented exceptions, 0 native-certificate theorems**.

## Stage 471: subnormal-value arithmetic

`Intel/Fp32Subnormal.lean` starts the subnormal result model: `f32SubValue`
is the value of a subnormal word (`frac * 2^-149`), the encoded subnormal
value and power-of-two operand values are proved, and the exact subnormal
product `2^-64 * 2^-64 = 2^-128` matches the subnormal encoding
(`encode false 0 (2^21)`).

`Fp32SubnormalSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4309 theorems, 2254 documented exceptions, 0 native-certificate theorems**.

## Stage 470: run existence for the true-prefix window stores

`Intel/FmhaEpilogueRunExists.lean` proves every true prefix executes from
any machine: the per-PC total predicate is census-checked per piece
(prefixes, housekeeping groups, interleaved muls, store PCs), preserved by
store insertion, and lifted by `runPcs_totalB` to `*TrueRunExists` for all
16 windows.

`FmhaEpilogueRunExistsSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4301 theorems, 2247 documented exceptions, 0 native-certificate theorems**.

## Stage 469: range-level totality of the epilogue step

`Intel/FmhaEpilogueRangeTotal.lean` adds `FmhaStepTotal`, the per-PC
executability predicate (ALU parses, stores with parsed addresses, and the
housekeeping classes), and `runPcs_total`: any epilogue PC list whose
instructions are all total executes successfully from any machine.

`FmhaEpilogueRangeTotalSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4188 theorems, 2134 documented exceptions, 0 native-certificate theorems**.

## Stage 468: per-class totality of the epilogue step

`Intel/FmhaEpilogueStepTotal.lean` proves every epilogue instruction class
executes successfully from any machine: table ALU steps via the FP32 model,
block2d stores when the address parses, and the housekeeping classes
directly.

`FmhaEpilogueStepTotalSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4185 theorems, 2131 documented exceptions, 0 native-certificate theorems**.

## Stage 467: epilogue verification status report

`Intel/EPILOGUE_STATUS.md` consolidates the verified SYCL-TLA FMHA prefill
epilogue pipeline: instruction stream, numeric model, normalization table
and runs, program order and memory bounds, and the LSE output path, with
the theorem pointers for each layer. No Lean declarations change in this
stage.

## Stage 466: totality of the state-threaded ALU steps

`Intel/TlaAluStepTotal.lean` proves both `tlaAluStateStep?` and
`tlaAluFloatStateStep?` succeed on every instruction and every state: the
opcode tables are total and every destination bank has a defined write.

`TlaAluStepTotalSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4177 theorems, 2123 documented exceptions, 0 native-certificate theorems**.

## Stage 465: totality of the ALU opcode tables

`Intel/TlaAluTotal.lean` proves every integer and float ALU opcode has a
defined result: `tlaAluFun` and `tlaAluFloatFun` return `some` for all
operands. These are the base facts for step totality over the epilogue
range.

`TlaAluTotalSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **4174 theorems, 2121 documented exceptions, 0 native-certificate theorems**.

## Stage 464: the true-prefix window stores

`Intel/FmhaEpilogueTruePrefix.lean` closes the epilogue program-order story:
every window store is reached from the literal PC range prefix, including
the earlier stores. Each true prefix is built from the store-erased prefix
by insertion, filtered back with `filter_insertAt`, and the store erasure
identifies the run states, so `*TrueProgramStore` proves the half-ulp tile
bound for the literal range run.

`FmhaEpilogueTruePrefixSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4171 theorems, 2119 documented exceptions, 0 native-certificate theorems**.

## Stage 463: insertion and filter machinery for the true prefix

`Intel/FmhaEpilogueInsert.lean` adds `insertAt` for building the store-
interleaved prefix from the store-erased one: filtering the store PCs back
out returns the erased list and the state-only census is preserved. The
piece not-store censuses show the erased pieces contain no store PCs.

`FmhaEpilogueInsertSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **4033 theorems, 1997 documented exceptions, 0 native-certificate theorems**.

## Stage 462: piece-level state-only censuses

`Intel/FmhaEpiloguePieces.lean` reduces the state-only census of a
flattened piece list to per-piece censuses (`flatten_all`). Every mul
block, housekeeping group and store PC is state-only, giving cheap
compositional censuses for the epilogue prefix without parsing the whole
list.

`FmhaEpiloguePiecesSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3997 theorems, 1964 documented exceptions, 0 native-certificate theorems**.

## Stage 461: store erasure for the epilogue run

`Intel/FmhaEpilogueErase.lean` proves that running an epilogue PC list
minus its store PCs yields the same final state as the full list: stores
leave the register state unchanged and the surrounding steps are
state-only, so the state congruence applies to the erased suffix. This
connects the store-erased full prefix to the literal PC range.

`FmhaEpilogueEraseSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3948 theorems, 1916 documented exceptions, 0 native-certificate theorems**.

## Stage 460: state congruence for state-only steps

`Intel/FmhaEpilogueStateCongr.lean` proves machines with equal register
state behave identically on every state-only instruction: the step succeeds
with the same resulting state. `runPcs_state_only_congr` lifts this to a PC
list, which is the core of the store-erasure bridge.

`FmhaEpilogueStateCongrSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3945 theorems, 1914 documented exceptions, 0 native-certificate theorems**.

## Stage 459: state effects of the epilogue instruction classes

`Intel/FmhaEpilogueStateOnly.lean` adds `fmhaStepStateOnly`, flagging the
instruction classes whose state update depends only on the incoming state.
Extraction lemmas state the exact state effect for each class: the FP32
model step for table muls, the integer ALU step for the `or`s, the move
step, and identity for send, label and sync. These are the ingredients of
the store-erasure bridge.

`FmhaEpilogueStateOnlySummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3942 theorems, 1911 documented exceptions, 0 native-certificate theorems**.

## Stage 458: finite-product overflow in the class multiply

`Intel/Fp32MulOverflow.lean` closes the finite-product overflow hole:
`fp32MulFull` returns the signed infinity when the normal-product exponent
exceeds 254, agrees with `fp32Mul` on `f32MulOk` inputs, and with
`fp32MulClass` on non-normal operand pairs. The overflow result decodes as
infinity with the xor sign.

`Fp32MulOverflowSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3935 theorems, 1904 documented exceptions, 0 native-certificate theorems**.

## Stage 457: full-prefix window stores

`Intel/FmhaEpilogueFullRange.lean` lifts every window store to the full
store-erased epilogue prefix: earlier windows' mul blocks and their
housekeeping groups are framed away by `runPcs_pieces_frame`, so the
stage-455 store theorem applies at the prefix end state and each store
still writes tile values within half an ulp of the verified products of the
original state.

`FmhaEpilogueFullRangeSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3930 theorems, 1902 documented exceptions, 0 native-certificate theorems**.

## Stage 456: the invalid flag of the class multiply

`Intel/Fp32MulClassFlag.lean` adds `fp32MulClassInvalid`, the IEEE
invalid-operation predicate for the class multiply: NaN operands and the
`inf * 0` forms. `fp32MulClassInvalid_sound` proves any flagged multiply
returns the canonical quiet NaN, with per-case introduction lemmas.

`Fp32MulClassFlagSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3895 theorems, 1869 documented exceptions, 0 native-certificate theorems**.

## Stage 455: all window stores in program order

`Intel/FmhaEpilogueOrderAll.lean` generalizes the stage-454 result to every
window: each window's muls, the housekeeping operations that follow them,
the next window's first two muls, and then the store. Per-window frames
`*Prefix_frame`/`*Inter_frame` remove the interleaved steps, so each
`*WindowProgramStore` proves the actual store instruction writes tile
values within half an ulp of the verified `fp32Mul` products.

`FmhaEpilogueOrderAllSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3889 theorems, 1869 documented exceptions, 0 native-certificate theorems**.

## Stage 454: the first window store in program order

`Intel/FmhaEpilogueOrderStore.lean` proves the first fully program-order,
instruction-anchored store result: the actual order (muls 1777-1784, the
second window's muls 1785-1786, store 1787) still leaves the verified
`fp32Mul` values in `r218..r225` (`firstWindowProgramRun`), and the store
at PC 1787 writes tile values within half an ulp of those products
(`firstWindowProgramStore`).

`FmhaEpilogueOrderStoreSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3813 theorems, 1808 documented exceptions, 0 native-certificate theorems**.

## Stage 453: window frames for the program-order run

`Intel/FmhaEpilogueWindowRun.lean` gives the per-instruction window frames
needed to assemble program-order stores: a mul whose destination is outside
the window, any store, and any safe housekeeping instruction all leave the
window `base..base+7` untouched. `runPcs_frame` lifts them to a PC list.

`FmhaEpilogueWindowRunSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3805 theorems, 1802 documented exceptions, 0 native-certificate theorems**.

## Stage 452: window store bounds at the actual instructions

`Intel/FmhaEpilogueStoreAsm.lean` instantiates every window store theorem
at the parsed `store_block2d.ugm.d32.a64 [r1:1]` instruction of its PC,
with the store hypothesis stated through `TlaBlock2d.loadStoreStep` (the
machine semantics). `loadStoreStep_store` bridges that to the window store
function. The sixteen `*WindowStoreAsm` theorems give the half-ulp memory
bound directly for the dump's instructions.

`FmhaEpilogueStoreAsmSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3799 theorems, 1796 documented exceptions, 0 native-certificate theorems**.

## Stage 451: protected-register frames and table-order facts

`Intel/FmhaEpilogueOrder.lean` strengthens the housekeeping frame to the
protected set `r4` and `r7..r225` (normalization destinations, sources and
the reciprocal register) and packages the table-order facts needed by the
program-order invariant: destination uniqueness, `dst ≠ 4`, every source
and destination protected, and the later-writer form of read-before-write.

`FmhaEpilogueProtectedSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3781 theorems, 1778 documented exceptions, 0 native-certificate theorems**.

## Stage 450: housekeeping preserves the data registers

`Intel/FmhaEpilogueSafe.lean` proves that every housekeeping instruction
of the epilogue range leaves the data registers `r7..r110` and `r202..r225`
untouched: movs and `or`s write only `r1`, `r240` or `null`, sends touch
only the log, and labels/syncs change nothing. `fmhaEpilogueStep_safe` is
the per-instruction frame, `fmhaEpilogueOther_safe` the decide-checked
census over the 44 housekeeping PCs, and `fmhaEpilogueStep_otherPc_safe`
the packaged per-PC law.

`FmhaEpilogueSafeSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3766 theorems, 1770 documented exceptions, 0 native-certificate theorems**.

## Stage 449: the mul-PC program-order run

`Intel/FmhaEpilogueMulRun.lean` proves that running the normalization
table's PCs in program order through the float-aware epilogue step gives
exactly the model state of `fmhaNormMulOps` (`runPcs_aluPcs`). Consequently
every data register after the program-order mul run carries the verified
`fp32Mul` value of the original source and reciprocal
(`runPcs_aluPcs_values`).

`FmhaEpilogueMulRunSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3757 theorems, 1762 documented exceptions, 0 native-certificate theorems**.

## Stage 448: the PC-ordered epilogue runner

`Intel/FmhaEpilogueRun.lean` adds `runPcs`, which executes a PC list through
`fmhaEpilogueStep`, with an append law. The generic
`fmhaEpilogueStep_store_state` and its sixteen per-PC corollaries prove
every O-store leaves the register state unchanged, and
`fmhaEpilogueStep_mulState` states the mul step as the FP32 model step.

`FmhaEpilogueRunSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3753 theorems, 1758 documented exceptions, 0 native-certificate theorems**.

## Stage 447: the float-aware epilogue step

`Intel/FmhaEpilogueStep.lean` adds `fmhaEpilogueStep`: table ALU
instructions run through the verified FP32 model, plain block2d stores run
through the store semantics, and everything else falls back to the FMHA
dispatcher. Bridge lemmas connect the step to every mul PC of the
normalization table (`fmhaEpilogueStep_mulPC`), every store PC
(`fmhaEpilogueStep_store*`), and every housekeeping PC
(`fmhaEpilogueStep_otherPC`).

`FmhaEpilogueStepSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3733 theorems, 1738 documented exceptions, 0 native-certificate theorems**.

## Stage 446: frames for the epilogue housekeeping instructions

`Intel/FmhaEpilogueFrames.lean` proves what the housekeeping instructions
of the epilogue range can change: integer and float ALU writes touch only
their destination register, `send` changes only the machine log, labels and
syncs change nothing. The concrete EOT send at PC 1959 and the labels at
PC 1957 and 1960 are classified for the FMHA dispatcher.

`FmhaEpilogueFramesSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3709 theorems, 1714 documented exceptions, 0 native-certificate theorems**.

## Stage 445: the IEEE-class FP32 multiply

`Intel/Fp32MulClass.lean` puts a class dispatch around the finite-normal
`fp32Mul`: NaN propagates as the canonical quiet NaN, infinities and zeros
follow the sign rules, `inf * 0` is invalid and yields the canonical NaN,
and normal operands fall back to `fp32Mul`. Subnormal operands are
documented as out of scope and also fall back to the normal model.

`Fp32MulClassSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3695 theorems, 1701 documented exceptions, 0 native-certificate theorems**.

## Stage 444: the epilogue PC-range census

`Intel/FmhaEpilogueCensus.lean` accounts for every instruction in PCs
1777-1964: 188 total = 128 normalization muls + 16 O-stores + 42
housekeeping operations (35 `mov`, 6 `or`, 1 `send.gtwy`) + 2 labels.
`fmhaEpilogueAluPcs_eq` pins the ALU subset to `fmhaNormPcsAll` and
`fmhaEpilogueStorePcs_eq` pins the store subset to `fmhaOStorePcs`. The 42
housekeeping destinations are only `r1.5`, `r1.6`, `r1.10`, `r1.11`,
`r240`, `null` — outside the data windows `r7..r110` and `r202..r225`.

`FmhaEpilogueCensusSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3671 theorems, 1689 documented exceptions, 0 native-certificate theorems**.

## Stage 443: the sixteen epilogue store PCs

`Intel/FmhaOStorePcs.lean` pins the 16 O-store PCs of the epilogue
(1787, 1798, 1809, ..., 1956), proves the parsed instruction at each PC, and
shows the store windows are exactly the normalization windows in order,
`r218:8` through `r103:8`, all `store_block2d.ugm.d32.a64 [r1:1]`. The
`fmhaOStoreTable` pairing ties every PC to its parsed `TlaBlock2d`.

`FmhaOStorePcsSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3655 theorems, 1673 documented exceptions, 0 native-certificate theorems**.

## Stage 442: epilogue store windows, from registers to memory

`Intel/FmhaEpilogueStoreWindow.lean` runs each window and then its
`rBASE:8` O-store. `storeWindow_fp32_value_lane` generalizes the stage-432
store bound to a per-row reciprocal lane, and `fmhaNormWindowAux` packages
the decide-checked window hypotheses for the stage-441 induction. The 16
`*WindowStore` theorems prove every active stored tile value is within half
an ulp of `fp32Mul` of the pre-window source and reciprocal.

`FmhaEpilogueStoreSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3633 theorems, 1651 documented exceptions, 0 native-certificate theorems**.

## Stage 441: the full 128-mul normalization run, end to end

`Intel/FmhaEpilogueFullRun.lean` runs `fmhaNormMulOps` (all 128 muls, PCs
1777-1965) from any state. The support lemmas are a `writeTlaMasked`
frame/value pair, `fmhaNormMulStep` for one table entry, and
`fmhaNormMulRunAux`, an induction over an abstract entry list carrying a
frame condition. `fmhaNormAllRun` proves every destination register holds
`fp32Mul` of the original source and reciprocal across all 16 lanes,
consuming the destination uniqueness, destination range, read-before-write
and PC-order facts from stages 436-437.

`FmhaNormAllRunSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3614 theorems, 1632 documented exceptions, 0 native-certificate theorems**.

## Stage 440: the remaining fourteen epilogue windows, end to end

`Intel/FmhaEpilogueRemainingWindows.lean` executes windows 3-16 of the
epilogue normalization (PCs 1796-1953) in PC order, eight muls each. Every
window carries a slice-equality lemma against the parser-derived table, and
each run proves its eight destination registers equal `fp32Mul` of the
original sources and reciprocals across all 16 lanes: `r202..r209`,
`r7..r14`, ..., `r103..r110`.

`FmhaRemainingWindowsSummary` is wired into `Fp32ModelSummary` and the
headline. With stages 438-439 this covers all 16 windows and all 128 table
entries. Gates: `lake build Intel`; audit **3606 theorems, 1628 documented
exceptions, 0 native-certificate theorems**.

## Stage 439: the second epilogue window, end to end

`Intel/FmhaEpilogueSecondWindow.lean` executes the eight normalization muls
at PCs 1785-1793 in PC order. `secondNormEntries_eq_table` pins the window
to the second eight-entry slice of the parser-derived table, and
`secondNormRun` proves the final state has `r210..r217` equal to `fp32Mul`
of the original sources `r82..r89` and the reciprocals `r4.8..r4.15`,
across all 16 lanes.

`Fp32OStoreSecondWindowSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3577 theorems, 1613 documented
exceptions, 0 native-certificate theorems**.

## Stage 438: the first epilogue window, end to end

`Intel/FmhaEpilogueFirstWindow.lean` executes the eight normalization muls
at PCs 1777-1784 in PC order. `firstNormRun` proves the final state has
`r218..r225` equal to `fp32Mul` of the original sources `r74..r81` and the
reciprocals `r4.0..r4.7`, across all 16 lanes.

`Fp32OStoreFirstWindowSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3574 theorems, 1611 documented
exceptions, 0 native-certificate theorems**.

## Stage 437: the normalization execution list

`Intel/FmhaEpilogueNormOps.lean` builds `fmhaNormMulOps`, the 128-entry ALU
execution list for the epilogue normalization muls. The table has 128
entries, strictly increasing PCs (`fmhaNormPcsAll_sorted`) and distinct PCs
(`fmhaNormPcsAll_nodup`), so it is a valid PC-order schedule.

`Fp32OStoreNormOpsSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3572 theorems, 1609 documented
exceptions, 0 native-certificate theorems**.

## Stage 436: normalization mul ordering

`Intel/FmhaEpilogueNormOrder.lean` proves the dependency facts needed to
run the 128 normalization muls in PC order:

* destination registers are unique;
* destinations lie in `r7..r110` or `r202..r225`;
* every read of a source register happens before any write to it.

`Fp32OStoreNormOrderSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3568 theorems, 1609 documented
exceptions, 0 native-certificate theorems**.

## Stage 435: per-entry FP32 value laws for all 128 muls

`Intel/FmhaEpilogueNormAllValue.lean` gives every entry of the complete
normalization table a concrete FP32 value law:

* `fmhaNormMulEntryAlu` reconstructs the `mul` instruction from the table;
* `fmhaNormMulEntriesAll_alu_spec` proves every entry parses to it;
* `fmhaNormMulEntryAlu_float_value` proves the lane write is `fp32Mul` of
  the source and reciprocal, with the half-ulp bound.

`Fp32OStoreNormAllValueSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3564 theorems, 1609 documented
exceptions, 0 native-certificate theorems**.

## Stage 434: the complete epilogue normalization table

The stage-433 gap was a window-truncation bug in the census: the epilogue
normalization muls run through PC 1965, not PC 1880. `Intel/FmhaEpilogueNormAll.lean`
records all **128** muls (PCs 1777-1965), exactly one per O-store row. The
table matches the parser-derived list, has 128 entries, parses correctly,
and covers every one of the 16 `rBASE:8` windows with 8/8 rows: total 128,
missing 0. The 52-row gap is closed.

`Fp32OStoreCoverageAllSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3560 theorems, 1605 documented
exceptions, 0 native-certificate theorems**.

## Stage 433: epilogue O-store normalization coverage

`Intel/FmhaOStoreCoverage.lean` checks which O-store rows the 76
normalization muls actually cover. The census is exact: 9 full windows
(`r218`, `r210`, `r202`, `r7`, `r15`, `r23`, `r31`, `r39`, `r47`),
`r55:8` half covered (`r55..r58`), and `r63`, `r71`, `r79`, `r87`, `r95`,
`r103` uncovered. The total is 76 covered rows and a 52-row gap.

The generic `storeWindow_fp32_value` applies exactly to the 76 covered
rows. The remaining 52 rows need the missing normalization pass; this stage
records the gap instead of claiming all 16 stores. `Fp32OStoreCoverageSummary`
is wired into `Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3552 theorems, 1602 documented
exceptions, 0 native-certificate theorems**.

## Stage 432: generic O-store FP32 value bound

`Intel/FmhaOStoreWindow.lean` specializes the generic `rBASE:8` store law to
an `fp32Mul` normalization: `storeWindow_fp32_value` bounds the stored tile
by half an ulp of the source-times-reciprocal product. The source and
reciprocal indices are functions, so the same theorem covers every
epilogue store window. `Fp32OStoreWindowSummary` is wired into
`Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3547 theorems, 1597 documented
exceptions, 0 native-certificate theorems**.

## Stage 431: the single-run LSE chain

`Intel/FmhaLseFullRunChain.lean` packages the branch, select prefix, ALU
segment and output ops into one runner result. The op list is abstract with
an equality to the segment composition, which keeps the kernel from reducing
the full instruction list. `Fp32LseFullRunChainSummary` is wired into
`Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3545 theorems, 1595 documented
exceptions, 0 native-certificate theorems**.

## Stage 430: generic full-run composition

`Intel/FmhaLseFullRun.lean` adds the two composition laws needed for the
single-run 1940-1979 chain:

* `lseFullRunCompose` composes the branch, select prefix and an abstract
  tail;
* `lseTailCompose` composes the ALU segment with an abstract tail.

Keeping the tails abstract avoids kernel reductions over the full
instruction list. `Fp32LseFullRunSummary` is wired into `Fp32ModelSummary`
and the headline. Gates: `lake build Intel`; audit **3543 theorems, 1593
documented exceptions, 0 native-certificate theorems**.

## Stage 429: model-aware LSE runner composition

`Intel/FmhaLseRunCompose.lean` adds the reusable bridge between the
model-aware `runLseOpsM` and the model-free `runLseOps`:

* `runLseOpsM_op` embeds a model-free op list;
* `runLseOpsM_append` splits a run at a list boundary;
* `lsePrefixRun` runs the 1950-1953 select prefix;
* `lsePrefixRun_append` appends any tail to that prefix without unfolding
  the full ALU list.

`Fp32LseRunComposeSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3540 theorems, 1590 documented
exceptions, 0 native-certificate theorems**.

## Stage 428: the LSE inv/branch prefix, PC 1940-1944

`Intel/FmhaLseInvBranch.lean` extends the runner with `math` instructions
(`LseOpM`/`runLseOpsM`). `lseBranchOps` executes PC 1940 `inv`, the
1941/1943 comparisons and the 1942 sign mask; `lseInvBranchPrefix` proves
the `inv` MUFU budget and that the positive-finite branch to `_0_136` is
taken. `Fp32LseInvBranchSummary` is wired into `Fp32ModelSummary` and the
headline.

Gates: `lake build Intel`; audit **3535 theorems, 1585 documented
exceptions, 0 native-certificate theorems**.

## Stage 427: the full LSE chain, PC 1940-1979

`Intel/FmhaLseFullChain.lean` composes the complete software-log2 LSE path
for a positive finite input:

* PC 1940 `inv` with its `MufuModel.Spec` error budget;
* PCs 1941-1944, proving the `_0_136` jump is taken;
* PCs 1950-1953, exposing the selected exponent and mantissa;
* PCs 1954-1972, the state-threaded `lseAluWord` result;
* PCs 1975-1979, the concrete `mad`, move and store.

The theorem carries the remaining step equalities, the final `f32FmaOk`, and
the store data. `Fp32LseFullChainSummary` is wired into `Fp32ModelSummary`
and the headline. Gates: `lake build Intel`; audit **3532 theorems, 1583
documented exceptions, 0 native-certificate theorems**.

## Stage 426: the LSE output chain

`Intel/FmhaLseOutputChain.lean` composes the software-log2 result through
PC 1975 (`mad`), PC 1977 (move) and PC 1979 (store):

* `lseOutputChain` proves the stored tile is
  `fmaResultWord (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2)`;
* `lseOutputChain_ofAlu` specializes `st4.regs 2 4` to `lseAluWord st3`;
* `lseOutputChain_error` bounds the stored tile by half an ulp of the fused
  result.

The final store is exact; PC 1975 is the only rounding in this segment.
`Fp32LseOutputSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3530 theorems, 1581 documented
exceptions, 0 native-certificate theorems**.

## Stage 425: the state-threaded LSE software-log2 chain

`Intel/FmhaLseChain.lean` adds a uniform `LseOp` runner for ALU, integer
ALU, select and move instructions. `lseAluOps` covers PCs 1954-1972 and
`lseAluChain` proves the final `r2.4` is `lseAluWord`.
`lseSoftwareChain` prepends the 1950-1953 select chain, so PC 1950 through
PC 1972 is one state-threaded theorem.

The chain also records a real modeling distinction: PCs 1954/1956 are
integer `:d` adds and use `.aluInt`; treating them as FP32 adds would be
wrong. `Fp32LseChainSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3526 theorems, 1577 documented
exceptions, 0 native-certificate theorems**.

## Stage 424: the LSE exponent select chain

`Intel/FmhaLseSelectChain.lean` models PC 1950 (`r2.1 = -23.0`) and composes
the 1950-1953 data path with the two selects:

* `lseLogSel7` writes `0` for subnormals and `-23.0` otherwise into `r2.7`;
* `lseLogSel1` writes the scaled mantissa `r2.3` for subnormals and `r2.2`
  otherwise into `r2.1`;
* `lseLogSelectChain` threads the move and both selects.

`Fp32LseSelectChainSummary` is wired into `Fp32ModelSummary` and the
headline. Gates: `lake build Intel`; audit **3522 theorems, 1573 documented
exceptions, 0 native-certificate theorems**.

## Stage 423: LSE control predicates and data sites

`Intel/FmhaLseControl.lean` closes the software-log2 entry decision and the
remaining data sites:

* PCs 1941/1943 set `f3.0` from `0 < r2.2` and the masked finite check;
* PC 1942 masks the sign bit, and PC 1944 jumps to `_0_136` (PC 1948);
* `lseSoftwarePath` composes those steps and proves the jump is taken for a
  positive finite input;
* PCs 1949/1952/1953 cover the subnormal comparison and the two selects;
* PCs 1954/1956 are the integer bias adds, and PC 1959 is a self move.

`Fp32LseControlSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3508 theorems, 1562 documented
exceptions, 0 native-certificate theorems**.

## Stage 422: the software-log2 float path and immediate parsing

The dump exposed a parser bug: hex ALU immediates such as `0x4B000000:f`
were parsed as register `r0.4` because register shorthand took precedence.
`parseTlaSrc` now tries integer literals first; the regression theorems
`parseTlaSrc_hex_float`, `parseTlaSrc_hex_neg` and `parseTlaSrc_reg_still`
pin the fix, and the full Intel build is unchanged.

`Intel/FmhaLseLogPath.lean` models the seven float arithmetic sites of the
software log2 path:

* 1951 `mul r2.3 = r2.2 * 2^23`;
* 1958 `add r2.2 = r2.6 - 1`, 1960 `add r2.3 = r2.7 + r2.1`;
* 1961 initial `mad`, 1969 `mul`, 1970 `mad`, 1971 final `mad`.

Each site has its parse theorem and concrete `fp32Mul`/`f32AddNormal`/
`fmaResultWord` half-ulp law. `Fp32LseLogPathSummary` is wired into
`Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3470 theorems, 1533 documented
exceptions, 0 native-certificate theorems**.

## Stage 421: the accumulated LSE Horner error

`Intel/FmhaLseHornerError.lean` closes the numerical Horner chain. The exact
rational fold is affine in its initial accumulator
(`hornerEvalRat_eq_const_add`), so the chain error is the sum of per-step
half-ulps rather than an amplified recurrence. `hornerErrBound` sums the
`f32HalfUlp` budgets along the concrete run, `HornerOK` carries the per-step
`f32FmaOk` conditions, and `runHornerStepsFloat_error` proves the accumulated
bound. `lseHornerChain_error` instantiates PCs 1962-1968.

`Fp32LseHornerErrSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3452 theorems, 1515 documented
exceptions, 0 native-certificate theorems**.

## Stage 420: the LSE Horner chain under the concrete model

`Intel/FmhaLseHornerFloat.lean` runs the seven Horner steps through
`tlaAluFloatStateStep? fp32AluModel`:

* `fmhaHornerStep_float_value` gives the concrete `fmaResultWord` and its
  per-step half-ulp budget;
* `runHornerStepsFloat_value` folds the coefficient list into
  `hornerEvalConcrete`;
* `lseHornerChain_float_value` instantiates PCs 1962-1968.

The accumulated chain-error bound is left to the next stage.
`Fp32LseHornerSummary` is wired into `Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3444 theorems, 1508 documented
exceptions, 0 native-certificate theorems**.

## Stage 419: the LSE mad-move-store composition

`Intel/FmhaLseFloat.lean` now composes the LSE output path:
`lseMad_float_word` gives the concrete fused word in `r2.1`;
`lseMad_mov_store5_concrete` threads the move to `r5` and the store at
PC 1979, proving the stored lane is exactly `fmaResultWord` of the three
source words under `f32FmaOk`. `Fp32LseStoreSummary` is wired into
`Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3437 theorems, 1501 documented
exceptions, 0 native-certificate theorems**.

## Stage 418: LSE MUFU specs and log2 anchors

`Intel/FmhaLseFloat.lean` now carries the LSE MUFU contracts and the software
log2 anchors:

* `lseInv_spec` and `lseLog_spec` discharge the `invErr`/`logErr` budgets
  from `MufuModel.Spec`;
* `lseLogMant_float_value` and `lseLogExp_float_value` cover the integer
  mantissa/exponent extraction under the float step;
* `lseLogFinal_float_value` evaluates PC 1972 with `fmaResultWord` and its
  half-ulp budget.

The concrete model moved to `Intel/Fp32AluConcreteBase.lean` so the LSE
modules can consume it without a dependency cycle. `Fp32LseLogSummary` is
wired into `Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3434 theorems, 1498 documented
exceptions, 0 native-certificate theorems**.

## Stage 417: all 76 epilogue normalization muls

`Intel/FmhaEpilogueAllFloat.lean` records every normalization mul in PCs
1777-1880 as `(pc, dstReg, src1Reg, src1Sub, src2Sub)`. It proves the table
equals the parser-derived list, has 76 entries, parses as the recorded
`mul r4.j` shape, and that every `r4.j` is below 16. The generic
`fp32AluMul_lane_value` gives each active unit-stride destination lane the
concrete `fp32Mul` word and its half-ulp signed bound under `f32MulOk`.

`FmhaNormAllFloatSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3428 theorems, 1492 documented
exceptions, 0 native-certificate theorems**.

## Stage 416: the softmax denominator add

`Intel/FmhaSumFloat.lean` executes PC 1773 (`add r4 = r7 + r4`) through
`tlaAluFloatStateStep? fp32AluModel`. `fmhaSumFinal_float_value` gives the
per-lane destination value within the concrete `f32AddNormal` half-ulp
budget under `f32AddOk`. `FmhaSumFloatSummary` is wired into
`Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3422 theorems, 1488 documented
exceptions, 0 native-certificate theorems**.

## Stage 415: finite-normal FP32 FMA and the concrete ALU model

`Intel/Fp32Fma.lean` models `a * b + c` at the common scale `2^300`:
`fmaScaledInt` is the exact signed product plus addend, `fmaDestExp`/
`fmaDestQuantum` select the destination binade with `Nat.log2`,
`fmaRoundedFine` applies one `roundEvenNat`, and `fmaResultWord` encodes the
normal result. `fmaScaledInt_value` proves the exact value identity;
`fmaResult_halfUlp` bounds the signed error by `f32HalfUlp`.

`Intel/Fp32AluConcrete.lean` instantiates the stage-413 contract:
`fp32AluModel` uses `fp32Mul`, `f32AddNormal` and `fmaResultWord` with their
proved half-ulp budgets. `fmhaNormMul_value_concrete` and
`lseMad_value_concrete` are PC 1777 and PC 1975 with concrete budgets.

The proved FMA class requires normal inputs, exact fused magnitude at least
`2^174`, and rounded fine magnitude below `2^428`; subnormal/zero results,
overflow, NaN/infinity and flags are out of scope. `Fp32FmaSummary` and
`Fp32AluConcreteSummary` are wired into `Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3420 theorems, 1486 documented
exceptions, 0 native-certificate theorems**.

## Stage 414: finite-normal FP32 addition

`Intel/Fp32Add.lean` models one-rounding addition for normal finite words:

* `f32AddExactScaled` is the exact signed alignment at scale `2^-300`;
* `f32AddDestExp`/`f32AddQuantum` select the destination binade and quantum
  with `Nat.log2`;
* `f32AddRounded` applies one `roundEvenNat`;
* `f32AddNormal` encodes the normal result, including the `2^24` carry;
* `f32AddNormal_scaled300` proves the encoded word has exactly the rounded
  numerator;
* `f32AddNormal_halfUlp` bounds the signed value error by `f32HalfUlp`.

The proved class requires normal operands, exact magnitude at least
`2^174`, and selected result exponent at most `254`; zero/cancellation,
subnormal results and overflow are out of scope. `Fp32AddSummary` is wired
into `Fp32ModelSummary` and the headline.

Gates: `lake build Intel`; audit **3378 theorems, 1465 documented
exceptions, 0 native-certificate theorems**.

## Stage 413: the FP32 scalar ALU model

`Intel/Fp32AluModel.lean` separates the word-level `TlaAlu` from the FP32
reading. `Fp32MulModel` carries a modeled multiply, an error budget and its
applicability condition; `fp32MulModel` instantiates it with `fp32Mul` and
the stage-412 signed half-ulp bound. `Fp32AluModel` extends the contract with
`add` and `mad` error budgets. `tlaAluFloatStateStep?` executes float `mul`,
`add` and `mad` through the model and keeps integer semantics for the other
operations.

`Intel/FmhaEpilogueFloat.lean` and `Intel/FmhaLseFloat.lean` apply the model
to PC 1777 (normalization `mul`) and PC 1975 (LSE `mad`), carrying
`M.mulErr`/`M.madErr` in the statements. The concrete FP32 add and FMA
models still need to discharge the `add`/`mad` contracts.

`Fp32AluModelSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3341 theorems, 1445 documented
exceptions, 0 native-certificate theorems**.

## Stage 412: the signed FP32 value

`Intel/Fp32SignedValue.lean` adds the signed rational reading of a normal
word: `f32SignedValue x = -f32Value x` for a negative sign and `f32Value x`
otherwise. `f32SignedValue_abs` recovers the magnitude, and
`f32SignedValue_fp32Mul_halfUlp` lifts the stage-411 bound to signed
products:
`|signed(mul a b) - signed a * signed b| <= f32HalfUlp (mul a b)`.
The concrete `-1.0 x 2.0` check reads `-2`. This is the value domain the
epilogue and LSE laws consume; the FMA model is still open.

`Fp32SignedValueSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3335 theorems, 1439 documented
exceptions, 0 native-certificate theorems**.

## Stage 411: the FP32 value error

`Intel/Fp32ValueError.lean` translates the 24-bit rounding bound into the
value domain. `fp32MulExp_add` factors `E + 150` as
`ea + eb + shift + carry`; `fp32Scaled300_fp32Mul_error` proves the
two-sided integer bound
`|f32Scaled300 (mul) - f32Scaled a * f32Scaled b| ≤ 2^(E+149)`;
`f32Value_fp32Mul_error` divides it back by `2^300`; and
`f32Value_fp32Mul_halfUlp` states the result as
`|value mul - value a * value b| ≤ f32HalfUlp (mul a b)`.
The theorem requires `127 <= exp a + exp b` and a normal finite result
(`1 <= fp32MulExp a b <= 254`); subnormal/underflow results stay out of
scope.

`Fp32ValueErrorSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3322 theorems, 1428 documented
exceptions, 0 native-certificate theorems**.

## Stage 410: the FP32 value-level checks

`Intel/Fp32ValueAlg.lean` reads the value domain back as a scaled integer:
`f32Scaled x = f32Sig x * 2^f32Exp x`, with
`f32Value_eq_scaled_div : f32Value x = f32Scaled x / 2^150`.
`f32Value_of_scaled_eq` turns an exact scaled identity into a rational value.
The concrete products now have rational values: 1.0 x 2.0 = 2,
1.5 x 2.0 = 3, 3.0 x 3.0 = 9 (the stage-409 regression), and -1.0 x 2.0 has
magnitude 2. The bridge stays inside core Lean (`Rat.natCast_mul`,
`Rat.natCast_pow`, `Rat.mul_div_cancel`); the `Intel` library still does not
import Mathlib.

`Fp32ValueAlgSummary` is wired into `Fp32ModelSummary` and the headline.
Gates: `lake build Intel`; audit **3306 theorems, 1415 documented
exceptions, 0 native-certificate theorems**.

## Stage 409: the 24-bit shift exponent fix

The 3.0 x 3.0 check exposed a model bug: `fp32MulExp` added only the
rounding carry, but a 48-bit product (shift 24) also needs the
renormalization +1. Without it 3.0 x 3.0 decoded as 4.5 (exponent 129).
The exponent is now
`ea + eb - 127 + (shift = 24) + carry`; the 3.0 x 3.0 regression yields
exponent 130 and fraction `2^20` (9.0 = 1.125 * 2^3).

`Fp32ValueSummary` carries the regression. Gates: `lake build Intel`;
audit **3294 theorems, 1408 documented exceptions, 0 native-certificate
theorems**.

## Stage 408: binade and sign checks

Two more concrete products validate the exponent and sign paths:

* 3.0 x 0.5 gives exponent 127 and fraction `2^22` (binade crossing);
* -1.0 x 2.0 gives sign true, exponent 128 and zero fraction.

`Fp32ValueSummary` now carries both checks. Gates: `lake build Intel`;
audit **3292 theorems, 1408 documented exceptions, 0 native-certificate
theorems**.

## Stage 407: the 1.5 x 2.0 rounding check

`f32OneHalf` adds a non-trivial fraction case:

* `f32Frac_mul_onehalf_two`: the product keeps fraction `2^22`;
* `f32Exp_mul_onehalf_two`: biased exponent 128;
* `f32Sig_mul_onehalf_two`: significand `2^23 + 2^22`.

`Fp32ValueSummary` now carries the checks. Gates: `lake build Intel`;
audit **3287 theorems, 1408 documented exceptions, 0 native-certificate
theorems**.

## Stage 406: the FP32 half-ulp bound and concrete tests

* `fpMulRoundNat_error`: the rounded product is within `2^(shift-1)` of the
  exact integer product (the half-ulp bound);
* `f32One`/`f32Two` and the concrete 1.0 x 2.0 checks: the significand
  product is `2^46`, the encoded product has exponent 128, zero fraction
  and positive sign.

`Fp32ValueSummary` now carries the bound and the tests. Gates:
`lake build Intel`; audit **3284 theorems, 1408 documented exceptions,
0 native-certificate theorems**.

## Stage 405: the FP32 value domain

`f32Value x = f32Sig x * 2^exp / 2^150` reads a normal word as a rational.
The encoder and the rounded product become monomials:
`f32Value_encodeF32Normal` and `f32Value_fp32Mul`. This is the base for
translating the half-ulp significand bound to a value-level error.

`Fp32ValueSummary` is wired into the consolidated summary and headline.
Gates: `lake build Intel`; audit **3279 theorems, 1408 documented
exceptions, 0 native-certificate theorems**.

## Stage 404: consolidated FP32 multiply phase

`Fp32ModelSummary` conjoins the completed FP32 multiply model — decode,
significand, shift, rounded multiply, encoder, result composition and the
product decode — as one audited structure. `Intel/FP32_ALU_PLAN.md` records
the status and what remains (FMA, value-level error translation, model
contract and `TlaAlu` integration).

Gates: `lake build Intel`; audit **3276 theorems, 1404 documented
exceptions, 0 native-certificate theorems**.

## Stage 403: the FP32 product decode

The rounded multiply is now an encoded word:

* `fp32MulExp` adds the biased exponents and the binade carry;
* `fp32Mul` encodes the xor sign, exponent and final fraction;
* `decodeF32_fp32Mul` proves the result decodes back to those fields for
  normal operands whose product exponent stays in range.

`Fp32MulSummary` is wired into the consolidated summary and headline.
Gates: `lake build Intel`; audit **3275 theorems, 1404 documented
exceptions, 0 native-certificate theorems**.

## Stage 402: the FP32 multiply result composition

The product's sign, carry and final significand are composed:

* `fpMulSign` is the xor of the operand signs;
* `fpMulCarry` is one when the rounded significand reaches `2^24`;
* `fpMulSigFinal` renormalizes on a carry, and its range and fraction fit
  the encoder (`[2^23, 2^24)` and `frac < 2^23`).

`Fp32MulResultSummary` is wired into the consolidated summary and headline.
Gates: `lake build Intel`; audit **3273 theorems, 1402 documented
exceptions, 0 native-certificate theorems**.

## Stage 401: the FP32 encoder roundtrip

The normal encoder is complete:

* `f32Sign_encodeF32Normal`: the sign roundtrips;
* `f32Exp_encodeF32Normal`: the biased exponent roundtrips;
* with the stage-400 fraction law, all three fields roundtrip.

`Fp32EncodeSummary` now carries the three laws; next is the multiply
result encoding and the FMA. Gates: `lake build Intel`; audit **3269
theorems, 1402 documented exceptions, 0 native-certificate theorems**.

## Stage 400: the FP32 normal encoder

The encoder packs sign, exponent and fraction by adding disjoint fields:

* `encodeF32Normal_toNat`: the packed word's value is
  `sign*2^31 + e*2^23 + f`;
* `f32Frac_encodeF32Normal`: the fraction roundtrips.

Remaining for the multiply result: the sign/exponent roundtrip and the
FMA/contract. `Fp32EncodeSummary` is wired into the consolidated summary
and headline.

Gates: `lake build Intel`; audit **3267 theorems, 1400 documented
exceptions, 0 native-certificate theorems**.

## Stage 399: the FP32 significand range

`fpMulRoundSig_range`: for every exact product in `[2^46, 2^48)`, the
rounded significand lies in `[2^23, 2^24]`. The upper end is the carry to
the next binade. The proof uses the grid representation and the half-quantum
bounds, split on the 47-bit product threshold.

`Fp32MulRoundSummary` now includes the range; no new module.

Gates: `lake build Intel`; audit **3264 theorems, 1398 documented
exceptions, 0 native-certificate theorems**.

## Stage 398: the FP32 rounded multiply core

The rounded multiply is now anchored:

* `fpMulRoundNat p = roundEvenNat (2^shift) p` is a significand-grid
  multiple within half a quantum (`fpMulRoundNat_dvd`, `_half`);
* exact grid multiples are unchanged and their significand is the quotient
  (`fpMulRoundNat_exact`, `fpMulRoundSig_exact`).

Remaining: the `[2^23, 2^24]` significand-range proof for non-multiples, the
FMA, and the `Fp32AluModel` contract. `Fp32MulRoundSummary` is wired into
the consolidated summary and headline.

Gates: `lake build Intel`; audit **3263 theorems, 1398 documented
exceptions, 0 native-certificate theorems**.

## Stage 397: the FP32 multiply significand

The multiply base of the FP32 ALU plan:

* `f32Sig x = 2^23 + frac` lies in `[2^23, 2^24)`;
* the exact product `f32Sig a * f32Sig b` lies in `[2^46, 2^48)`;
* `fpMulShift` picks 23 or 24 so the shifted product lies in
  `[2^23, 2^25)`, ready for round-to-nearest-even.

`Fp32MulBaseSummary` is wired into the consolidated summary and headline.

Gates: `lake build Intel`; audit **3257 theorems, 1398 documented
exceptions, 0 native-certificate theorems**.

## Stage 396: the FP32 decode classes

First step of the FP32 ALU plan:

* `F32Class` partitions the 32-bit word into NaN, infinity, zero,
  subnormal and normal (with sign, biased exponent and 23-bit fraction);
* `f32Exp ≤ 255` and `f32Frac < 2^23` bound the fields;
* `decodeF32_*` classify the five cases.

`Fp32DecodeSummary` is wired into the consolidated summary and headline.

Gates: `lake build Intel`; audit **3253 theorems, 1395 documented
exceptions, 0 native-certificate theorems**.

## Stage 395: the FP32 scalar ALU plan

`Intel/FP32_ALU_PLAN.md` scopes the model needed to upgrade the word-level
`.mul`/`.mad` laws to hardware `:f` semantics: decode/encode, exact
product/sum, round-to-nearest-even, overflow/FTZ/NaN rules, and an
`Fp32AluModel` contract mirroring `MufuModel`. It lists the reusable pieces
(`Fp32Rounding`, the FP16 IEEE developments, `FmhaHalfUlp`) and the staged
upgrade path. No Lean declarations change in this stage.

## Stage 394: scalar float ALU scope correction

The recent epilogue and LSE stages use `TlaAlu` `.mul`/`.mad` value laws.
`TlaAlu` is the word-level algebraic model: it multiplies the 32-bit words
as integers, so those laws verify register/dataflow structure, not the
hardware `:f` FP32 rounding. The limitation is now stated in the module
docs of `FmhaEpilogueNorm`, `FmhaLseMad`, `FmhaLseHorner` and
`FmhaLseLog2Model`; `LseLog2Model.Spec` is likewise word-level, with the
measured LSE budget as end-to-end evidence.

An FP32 mul/add/mad rounding model is the prerequisite for upgrading those
value laws to float semantics. No Lean declarations change in this stage.

## Stage 393: the software log2 contract boundary

The software log2 polynomial's numerical accuracy is now an explicit
contract, mirroring `MufuModel`:

* `LseLog2Model` carries the bit-level coefficient words, a rational
  reader and the error;
* `Spec` bounds the bit-level `hornerEval` result on the reduced mantissa
  interval `[1, 2)`;
* `lseLog2_poly` proves the executed chain is exactly that bit-level
  polynomial.

The measured LSE budget (`1.5e-05` absolute) is the current evidence for
the instantiated error. `FmhaLseLog2ModelSummary` is wired into the
consolidated summary and headline.

Gates: `lake build Intel`; audit **3245 theorems, 1392 documented
exceptions, 0 native-certificate theorems**.

## Stage 392: the LSE log2 Horner chain

The seven coefficient steps at PCs 1962-1968 are a Horner evaluation:

* `fmhaHornerStep c` is `mad r2.1 = r1.c * r2.2 + r2.1`;
* the chain parses with coefficients `r1.12`, `r1.13`, `r1.11`, `r1.10`,
  `r1.7`, `r1.6` and `r1.5`;
* `runHornerSteps_value` proves the fold and `lseHornerChain_value` applies
  it to the actual coefficient list.

Only the coefficients' numerical approximation remains outside the model.
`FmhaLseHornerSummary` is wired into the consolidated summary and headline.

Gates: `lake build Intel`; audit **3243 theorems, 1392 documented
exceptions, 0 native-certificate theorems**.

## Stage 391: the LSE software log2 anchors

Positive finite inputs take the software log2 path (PCs 1948-1972):

* PC 1955: `and r2.1 = r2.2 & 0x7FFFFF` (mantissa);
* PC 1957: `asr r2.1 = r2.2 >>> 23` (exponent);
* PC 1972: `mad r2.4 = r2.1 * r1.3 + r2.3` (final polynomial step).

`FmhaLseLogPolySummary` records the three anchors and is wired into
`FmhaStage371to389Summary` and the headline.

Gates: `lake build Intel`; audit **3229 theorems, 1384 documented
exceptions, 0 native-certificate theorems**.

## Stage 390: consolidated stage 371-389 coverage

`FmhaStage371to389Summary` conjoins the nineteen stage summaries from
launch inputs through the LSE store, giving one audited entry point for the
session's coverage:

- launch inputs, FastDivmod path, Q block and guard, cache-tile entry;
- zero-start branch, pre-loop guard, loop prologue and zero-fill run;
- mask select/broadcast, row/running max, sum/reciprocal;
- epilogue normalization, generic output stores, LSE inv/log/combination/store.

Gates: `lake build Intel`; audit **3222 theorems, 1380 documented
exceptions, 0 native-certificate theorems**.

## Stage 389: the LSE combination and first store

The LSE value is combined and stored:

* PC 1975: `mad r2.1 = r7.0 * r2.4 + r1.2` (log result times a constant
  plus the running max);
* PC 1977: `mov r5.0 = r2.1`;
* PC 1979: `store.ugm.d32.a64 [r10:2], r5:1`.

`lseMad_value`, `lseMov_value` and `lseStore5_value` compose the three
steps; the stored lane is the combined LSE value. `FmhaLseMadSummary` is
wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3221 theorems, 1379 documented
exceptions, 0 native-certificate theorems**.

## Stage 388: the LSE input reciprocal

The LSE log subroutine starts from a reciprocal:

* PC 1940: `(W) math.inv r2.2 = inv(r4.0)`;
* `lseInv_value` writes `MufuModel.invFun` of the source;
* the 17 `math.inv` instructions of the LSE kernel stay censused.

`FmhaLseInvSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3212 theorems, 1374 documented
exceptions, 0 native-certificate theorems**.

## Stage 387: the final LSE store

The LSE output path ends at PC 2683:

* `store.ugm.d32.a64 [r4:2], r3:1` is the final LSE store;
* `store3_readTileC` shows the eight stored lanes are `r3` elements;
* `lseStore` and `parseLseStore` pin the decoded form.

`FmhaLseStoreSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3209 theorems, 1372 documented
exceptions, 0 native-certificate theorems**.

## Stage 386: the LSE log value

The LSE kernel's 16 `math.log` instructions are now anchored:

* `lseParsedAt` is the LSE program-counter lookup;
* PC 1946: `(W) math.log r2.4 = log(r2.2)`;
* `lseLog_value` writes `MufuModel.logFun` of the source.

`FmhaLseLogSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3204 theorems, 1369 documented
exceptions, 0 native-certificate theorems**.

## Stage 385: the generic output store window

All 16 epilogue stores share one window law:

* `laneReg_window`: the lane at `(row, col)` is `base + row`;
* `laneElem_window`: the element is `col`;
* `storeWindow_readTileC` and `storeWindow_norm_value` cover every
  `rBASE:8` store, including the normalized value form.

`FmhaOStoreAllSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3201 theorems, 1367 documented
exceptions, 0 native-certificate theorems**.

## Stage 384: the normalized O value

The first O store's dataflow is closed:

* `fmhaNormMulAt dst src rec` proves `r(dst).k = r(src).k * r(rec).0`;
* the eight epilogue muls write `r218+k = r74+k * r4+k`;
* `store1787_norm_value` shows the stored lane is exactly
  `r74+k * r4+k` (the normalized accumulator element).

`FmhaOStoreValueSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3196 theorems, 1364 documented
exceptions, 0 native-certificate theorems**.

## Stage 383: the epilogue O stores

The normalized output leaves through 16 plain block stores:

* PC 1787: `store_block2d.ugm.d32.a64 [r1:1], r218:8`;
* `store218_readTileC` shows the stored lane is `readTileC st.regs 218`;
* the 16 stores carry the windows `r218:8` down to `r103:8`.

`FmhaOStoreSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3193 theorems, 1362 documented
exceptions, 0 native-certificate theorems**.

## Stage 382: the epilogue normalization

The O normalization by the reciprocal is now verified:

* PC 1777: `mul r218.0 = r74.0 * r4.0` (per-lane output times a scalar
  reciprocal sub-register);
* 76 normalization muls in PC 1777-1880, targeting `r7`-`r58` and the
  `r202`-`r225` output fragments;
* `fmhaNormMul_value` writes `r218.k = r74.k * r4.0` for every lane.

`FmhaEpilogueNormSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3186 theorems, 1357 documented
exceptions, 0 native-certificate theorems**.

## Stage 381: the final sum and reciprocal

The softmax denominator is closed:

* PC 1773: `add r4.0 = r7.0 + r4.0` (the two partial sums);
* PC 1774: `math.inv r4.0 = 1 / r4.0`;
* `fmhaSumInv_step` writes `MufuModel.invFun` of the denominator into every
  active lane.

`FmhaSumInvSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3181 theorems, 1353 documented
exceptions, 0 native-certificate theorems**.

## Stage 380: the row max and running max

The softmax max chain is now verified:

* the first reduction stage has 16 `sel (ge)` pair maxima over `r66`-`r73`
  and `r42`-`r57`, writing `r26`-`r41`;
* PC 1266: `(W) sel (ge)f0.0 acc0.0 = max(r7, r4)` (the row max);
* PC 1268: `sel (ge)f0.0 r4.0 = max(r251, acc0)` (the running max).

The fused `ge` select is the maximum; both branches and the two writes are
proved. `FmhaRowMaxSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3176 theorems, 1350 documented
exceptions, 0 native-certificate theorems**.

## Stage 379: the mask broadcast

PCs 1171-1202 apply the masked score to the 32 score registers:

* 32 `sel (lt)f0.0 rX rX acc0.0` statements target `r42`-`r73`;
* the fused `lt` select is the minimum, so each register becomes
  `min(score, maskedScore)`;
* `fmhaMaskApplySel_keep`/`_takeMask` give both branches and
  `fmhaMaskApplySel_step` writes the result to `rX.0`.

`FmhaMaskApplySummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3162 theorems, 1336 documented
exceptions, 0 native-certificate theorems**.

## Stage 378: the masked-score select

The causal mask pair is now verified:

* PC 1169: `cmp (lt)f3.1 null r4.0 r2.6`;
* PC 1170: `(f3.1) sel acc0.0 = r2.2 : 0xFF800000`.

`(f3.1) sel` is an outer-predicate select: a set flag keeps the score
`r2.2`, a clear flag writes minus infinity. `fmhaMask_keep`/`fmhaMask_kill`
compose the comparison with the select. `FmhaMaskSummary` is wired into
`fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3152 theorems, 1326 documented
exceptions, 0 native-certificate theorems**.

## Stage 377: running the zero-fill

The straight-line prologue is now executed, not just censused:

* `fmhaPrologueSlice` is PC 773-959 (187 statements, no jumps);
* `runFmha?` fails if any dispatcher step is unclassified;
* `fmhaPrologueAfter_some` shows every prologue instruction executes;
* `fmhaZeroFill_run` checks all 128 accumulator registers `r74`-`r201`
  in all 16 lanes are zero after the run.

`FmhaZeroFillRunSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3141 theorems, 1316 documented
exceptions, 0 native-certificate theorems**.

## Stage 376: the accumulator zero-fill census

The mainloop prologue clears the accumulators with 16-lane zero moves:

* 144 `mov (16|M0) rX.0 = 0` statements in PC 773-959;
* the distinct targets are `r4` and the full `r74`-`r201` fragment;
* `fmhaZeroFill_accCovered` checks all 128 accumulator registers;
* `tlaMovStep_zero16` proves each covered element is written as zero.

`FmhaZeroFillSummary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3137 theorems, 1312 documented
exceptions, 0 native-certificate theorems**.

## Stage 375: the pre-loop guard

The mainloop preheader recomputes the KV tile bound and tests the counter:

* PC 580: `r1.12 = r1.14 >> 5` (the tile bound);
* PC 583: `(W) cmp (lt)f0.0 null r1.10:ud r1.12:ud`;
* PC 588: `(W&f0.0) jmpi _0_032`.

With the zero-start bridge and a non-empty KV loop (`32 <= seq_kv`), the
shifted bound is positive, the comparison sets `f0.0`, and the jump to
`_0_032` (PC 773) is taken. `FmhaPreLoopSummary` is wired into
`fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3130 theorems, 1307 documented
exceptions, 0 native-certificate theorems**.

## Stage 374: the one-head launch path to the Q guard

For the one-head conformance launch, the FastDivmod branch is not taken and
the Q block reaches the guard:

* PC 20 `(eq)f2.0` sees `num_heads_q = 1`, so PC 29's `(W&~f2.0)` jump is
  not taken;
* PC 24/26 write `r1.14 = ~blockY + gridY` (the scheduler Q block);
* PCs 27/28 and the PC 31 `mov` preserve `r1.14`, `r10.7` and `r2.5`;
* PC 32 jumps to `_0_024` (PC 41), where stage 373's guard runs.

New: `FmhaQBlockInputs`, `fmhaQBlock_ofNat`, `fmhaHeadsCmp`,
`fmhaHeadsJmp`, `fmhaPathAJmp`, `fmhaDivMacl`, `fmhaDivAdd`,
`fmhaDivMov`, `fmhaQBlock_from_inputs`, `fmhaQGuard_from_inputs` and
`FmhaQBlockSummary` (wired into `fmha_prefill_summary`).

Gates: `lake build Intel`; audit **3118 theorems, 1298 documented
exceptions, 0 native-certificate theorems**.

## Stage 373: the Q-tile early guard

The scheduler's Q block is shifted and compared before the mainloop:

* PC 42: `r1.15 = r1.14 << 8` (`qBlock * 256`);
* PC 43: `(W) cmp (lt)f1.1 null r1.15:ud r2.5:ud` against `seq_len_qo`;
* PC 44: `(W&~f1.1) jmpi _0_025` to the skip path.

For a valid Individual coordinate, `qBlock < ceil(seq_len_qo / 256)`, so
`qBlock * 256 < seq_len_qo`: the comparison sets `f1.1`, the jump is not
taken, and execution falls through to `_0_026` (PC 45). `_0_025` is PC 1957.

New: `FmhaQGuardInputs`, `fmhaQGuardShift`, `fmhaQGuardCmp`,
`fmhaQGuardJmp`, `fmhaQBlock_mul_lt`, `fmhaQGuard_passes` and
`FmhaQGuardSummary` (wired into `fmha_prefill_summary`).

Gates: `lake build Intel`; audit **3098 theorems, 1282 documented
exceptions, 0 native-certificate theorems**.

## Stage 372: the cache-relative-start branch

The zero cache-relative start skips the payload-offset update block:

* PC 496: `(W) cmp (gt)f0.1 null r2.2 0:w` clears `f0.1` when `r2.2 = 0`;
* PC 503: `(W&~f0.1) jmpi _0_030` is taken;
* `_0_030` is PC 577, while the skipped block `_0_031` starts at PC 504.

`fmhaStartBranch` composes the `FmhaIndividualLoopBridge` zero-start fact
with the comparison and jump predicates, so the entry path reaches the
mainloop preheader without the payload update. `fmha_start_branch_summary`
is wired into `fmha_prefill_summary`.

Gates: `lake build Intel`; audit **3085 theorems, 1272 documented
exceptions, 0 native-certificate theorems**.

## Stage 371: the Individual-path inputs and the cache-tile entry

Stage 370's source conditions were wrong, and this stage replaces them with
the dump's actual input mapping and entry instructions.

The B70 input table binds `V0046` (`r2.6`) to `inline+0x18` and `V0047`
(`r2.7`) to `inline+0x1C`. Both are `const_reg_dword` arguments:
`const_reg_dword4` is `FMHAProblemShape::seq_len_kv` (byval offset 16) and
`const_reg_dword5` is `seq_len_kv_cache` (offset 20). `V0048` (`r3.0`) is
`cti+0x20`, the Q-pointer slots, and `const_reg_dword6` is `head_size_qk`:
PC 100's `r1.10 = r3.0 << 1` is the 2-byte LSC block-descriptor width, not
the loop counter.

The counter is written on the cache path:

* PC 477: `r1.0 = r2.7 + 31`;
* PC 482: `r1.12 = r1.0 >> 5` (arithmetic);
* PC 487: the fused `sel (ge)f0.0` clamps `r1.12` at zero;
* PC 492: `r2.2 = r1.10 - r1.12` records the cache-relative start, zero.

The VISA IR confirms the computation: `%qot = ashr(cache + 31, 5)`,
`%96 = smax(%qot, 0)` and `%97 = %96 - %qot`. The same IR also fixes the
`sel` semantics: a condition such as `(ge)f0.0` compares the two sources and
names the flag as an output, so `TlaSel` now models fused compare-select and
keeps the stored-flag form for outer predicates.

New declarations: `FmhaIndividualInputs`, `FmhaIndividualLoopBridge`,
`fmhaCacheTileCount`, `fmhaCacheRound`, `fmhaCacheShift`, `fmhaEntrySel`,
`fmhaEntryDelta`, `fmhaIndividualInputs_entry` and
`fmhaIndividualLoopBridge_zeroCache`. `fmha_launch_entry_summary` is wired
into `fmha_prefill_summary`.

Gates: `lake build Intel` 295 jobs; audit **3075 theorems, 1263 documented
exceptions, 0 native-certificate theorems**.

## Stage 370: the final loop-entry writes

The last pre-loop writes to the launch registers are now formalized:

* PC 100: `r1.10 = r3.0 << 1` (`fmhaCounterFinal`);
* PC 156: `r1.14 = r2.6 + r2.7` (`fmhaBoundFinal`);
* their `TlaState` value theorems;
* `FmhaIndividualEntryPre` records the two remaining source conditions—
  `r3.0 = 0` and `r2.6 + r2.7 = local_k_blocks`;
* `fmhaIndividualEntryPre_bridge` executes PC 100 then PC 156 and derives the
  Individual zero-start launch bridge.

`fmha_individual_entry_summary` is wired into `fmha_prefill_summary`.

Stage 371 withdraws the `r3.0 = 0` precondition and the
`fmhaIndividualEntryPre_bridge` theorem: the dump binds `r3.0` to
`head_size_qk`, and the real counter is the PC-487 cache-tile clamp.

Gates: `lake build Intel` 294 jobs; audit **3059 theorems, 1254 documented
exceptions, 0 native-certificate theorems**.

## Stage 369: the first prologue launch-register writes

The first two writes that seed the launch counter and bound are now
kernel-checked:

* `parseFmhaCounterNot`: PC 24 is `r1.10 = ~r6.6`;
* `parseFmhaBoundAdd`: PC 26 is `r1.14 = r1.10 + r10.7`;
* `fmhaCounterNot_value` / `fmhaBoundAdd_value`: their `TlaState` values;
* `fmhaCounterBound_first`: the composed first value is
  `r1.14 = ~r6.6 + r10.7`.

`fmha_launchfirstwrites_summary` is wired into `fmha_prefill_summary`.
This is the first fragment of the register-lifetime bridge; later prologue
writes and reuses remain.

Gates: `lake build Intel` 294 jobs; audit **3053 theorems, 1252 documented
exceptions, 0 native-certificate theorems**.

## Stage 368: B70 dump identity and the Individual zero-start bridge

The imported dump hash was reproduced on the B70 host:

* sha256 `f8e2995a...ae686db`, `instCount 1946`, platform XE2;
* `numGRF=256`, `numAcc=8`, `numSWSB=32`, compiler git hash
  `fc5261be...7d76`;
* the kernel name carries `FMHAProblemShape<false>` and
  `XeFHMAIndividualTileScheduler<false,false>`.

The dump's declared `%group_id_x/y/z` at `r0.1/r0.6/r0.7` are copied into
`r6.*`, identifying the Individual scheduler path. `FmhaIndividualLaunchBridge`
now records the matching zero-start contract (`blk_k0 = 0`) and proves the
counter zero, local-K bound, KV-tile count and first-slice bounds.

`fmha_individual_launchbridge_summary` is wired into `fmha_prefill_summary`.

Gates: `lake build Intel` 294 jobs; audit **3047 theorems, 1249 documented
exceptions, 0 native-certificate theorems**.

## Stage 367: the explicit launch bridge

`Intel/FmhaLaunchBridge.lean` isolates the remaining assembly-to-scheduler
assumption in one named contract:

* `FmhaLaunchBridge.counter` identifies `r1.10` with
  `fmhaNumComputedBlocks`;
* `.bound` identifies `r1.14` with the local KV-block count;
* `fmhaLaunchBridge_counter_lt`, `_bound_toNat` and `_kvTileCount` derive the
  loop's numeric start, bound and tile count;
* `fmhaLaunchBridge_firstSlice` derives the first bounded KV slice.

`fmha_launchbridge_summary` wires the consequences into
`fmha_prefill_summary`. The bridge itself remains a trusted contract; proving
it directly from the prologue is the remaining assembly task.

Gates: `lake build Intel` 294 jobs; audit **3042 theorems, 1249 documented
exceptions, 0 native-certificate theorems**.

## Stage 366: the persistent launch-start remainder

The persistent prefill K-loop start is now expressed as the remainder left
after assigning whole local-K spans to earlier batch heads:

* `fmhaNumComputedBlocks_eq_sub`: it equals
  `wg * blocksPerWg - startBatchHead * localK`;
* `fmhaNumComputedBlocks_lt`: it is inside the local K range;
* `fmhaNumComputedBlocks_slice_bounds`: the first `fmhaKvSlice` from that
  start is ordered, bounded and either finishes the batch head or exhausts
  the budget.

This is the source-level remainder shape of the dumped launch-id arithmetic.
`fmha_persistent_scheduler_summary` includes it.

Gates: `lake build Intel` 293 jobs; audit **3036 theorems, 1249 documented
exceptions, 0 native-certificate theorems**.

## Stage 365: the persistent prefill scheduler path

The upstream persistent prefill scheduler is now formalized:

* `fmhaCeilDiv`, `fmhaLocalKBlocks`, `fmhaBlocksPerWg` and
  `fmhaStartBatchHead` mirror the source's work distribution;
* `FmhaPersistentCoord` splits a batch-head id into head and batch;
* `fmhaPersistentCoord_batch_head`, `_head_lt` and `_batch_lt` prove the
  split and range facts;
* `FmhaKvSlice` and `fmhaKvSlice_bounds` give the ordered KV interval and
  show each step either finishes the batch head or exhausts the budget.

`fmha_persistent_scheduler_summary` wires the contract into
`fmha_prefill_summary`.

Gates: `lake build Intel` 293 jobs; audit **3033 theorems, 1249 documented
exceptions, 0 native-certificate theorems**.

## Stage 364: the 256x256 scheduler instance

`Intel/FmhaScheduler256.lean` instantiates the scheduler at the hardware-tested
256x256, batch-1, one-head shape:

* `fmhaWorkgroups_256`: exactly one workgroup `(0,0,0)`;
* `fmhaKvTiles_256`: KV tiles `0..7`;
* `fmhaIndividualCoord_256`: the Individual coordinate is `(0,0,0,0)`;
* `fmha_scheduler_256`: the combined instance.

`fmha_scheduler256_summary` wires the instance into `fmha_prefill_summary`.

Gates: `lake build Intel` 293 jobs; audit **3028 theorems, 1249 documented
exceptions, 0 native-certificate theorems**.

## Stage 363: closed value coverage of the A window

`Intel/TlaPAWindowClosed.lean` consolidates the exp-residual stages:

* `residualValueWords` is the explicit eighteen-word residual set;
* `residualValueWords_eq` identifies it with the census residual;
* `valueCoveredClosed_count`: 264 of the 272 A-window words have a value
  theorem;
* `awindow_value_or_load_closed`: every remaining word is one of the eight
  PC 1367 load words.

`fmha_awindowclosed_summary` wires the closure into `fmha_prefill_summary`.

Gates: `lake build Intel` 292 jobs; audit **3023 theorems, 1249 documented
exceptions, 0 native-certificate theorems**.

## Stage 362: the scheduler KV-tile count and loop bound

`Intel/FmhaSchedulerLoop.lean` connects the scheduler's KV-tile count to the
assembly loop bound:

* `fmhaKvTileCount_eq_div`: the count is `seqKv / 32`;
* `fmhaKvTileCount_word`: `(seqKv >>> 5).toNat` is the same count;
* `fmhaLoopBound_kvTileCount`: the decoded PC 1677 bound step writes exactly
  the scheduler count;
* `fmhaKvTileCount_samples`: 256/512/1024 map to 8/16/32 tiles.

`fmha_kvloop_summary` wires the result into `fmha_prefill_summary`.

Gates: `lake build Intel` 291 jobs; audit **3019 theorems, 1249 documented
exceptions, 0 native-certificate theorems**.

## Stage 361: the Individual scheduler coordinate map

`Intel/FmhaScheduler.lean` now includes the upstream Individual scheduler's
`get_block_coord`:

* `FmhaBlockCoord` carries Q block, V block, head and batch;
* `fmhaIndividualCoord` computes `qBlock = qBlocks - 1 - y`,
  `vBlock = x`, `head = z % heads`, `batch = z / heads`;
* `fmhaIndividualCoord_head_lt`, `_batch_lt` and `_q_lt` bound each field;
* `fmhaIndividualCoord_batch_head` recovers the merged `z` index;
* `fmhaIndividualCoord_bounds` packages the four range facts.

The summary is wired through `fmha_scheduler_summary`. The assembly-side
`r1.10 = r10.0 + r9.0` bridge to these coordinates remains the next gap.

Gates: `lake build Intel` 290 jobs; audit **3014 theorems, 1249 documented
exceptions, 0 native-certificate theorems**.

## Stage 360: the FMHA scheduler enumeration contract

`Intel/FmhaScheduler.lean` fixes the scheduler-level enumeration:

* `FmhaWorkgroup` is a batch/head/Q-block triple;
* `fmhaWorkgroups` enumerates the launch and `mem_fmhaWorkgroups`
  characterizes membership by the three bounds;
* `fmhaWorkgroups_length` counts the launch as
  `batch * (head * qBlock)`;
* `fmhaKvTiles` enumerates the KV-tile loop, with membership and length laws.

`fmha_scheduler_summary` wires these facts into `fmha_prefill_summary`. The
remaining bridge is the assembly's `r1.10 = r10.0 + r9.0` launch-id
arithmetic; the module keeps that mapping explicit rather than assuming it.

Gates: `lake build Intel` 290 jobs; audit **3009 theorems, 1249 documented
exceptions, 0 native-certificate theorems**.

## Stage 359: native-certificate-free audit enforcement

`Tools/check_axioms.py` now fails when any theorem depends on a `bv_decide`
native certificate. The `NATIVE:` lines remain visible for diagnosis, and
`--allow-native` provides an explicit opt-out for inspecting legacy proofs.

The current tree reports **3003 theorems, 1249 documented exceptions and 0
native-certificate theorems**, so this locks in the stage-358 milestone.

## Stage 358: the FP32 half-ulp chain, kernel-checked

The last native-certificate cluster is now kernel-checked:

* `halfUpRoundBits_bits_bv` is proved from the `Nat` value lemmas
  `fpSigBV_toNat`, `fpRSigBV_toNat`, `fpExp_toNat` and `fpRExp_toNat`;
* `fp32Scaled_roundBits_eq`, `bf16RoundHalfUp_word_halfUlp` and
  `add8000_high_bound` inherit the clean proof;
* `bf16RoundHalfUpWord_trunc_or_succ` is proved through `bf16ToWord_high`,
  `bf16ToWord_succ` and the 32-bit wrap of the `add 0x8000` step
  (`add8000_toNat`).

The audit now reports **0 native-certificate theorems** across all **3003**
theorems. Documented `Classical.choice` exceptions rise from 1245 to **1249**
because the new value lemmas use the core `Nat` `&&&`-to-`%` bridge.

## Stage 357: the RNE BF16 conversion, kernel-checked

`Intel/TlaBf16Rne.lean` no longer uses `bv_decide` for the packed RNE
conversion:

* `bf16RoundWord_low_zero`: the packed result has no low-half bits;
* `bf16RoundWord_trunc_or_succ`: rounding is truncation or one BF16 ulp;
* `bf16RoundWord_rounds_up`: the exact round-up condition is above half, or a
  tie with an odd high half.

The proofs use a small packing layer: `bf16ToWord_high`, `bf16ToWord_succ`,
`bf16ToWord_inj`, and the 16/32-bit threshold bridges `bf16Low_ult_iff`,
`bf16Low_eq_iff` and `bf16High_odd_iff`. `bf16RoundWord_succ_iff` connects
the packed successor form to the `bf16Round` decision.

Native-certificate theorems drop from 12 to **8**; documented
`Classical.choice` exceptions rise from 1240 to **1245**, because the
packing bridge uses the core `BitVec` `allOnes`/shift lemmas. The remaining
native certificates are the half-up truncation lemma and the FP32 half-ulp
chain.

## Stage 356: the loop guard, packing and word views, kernel-checked

`Intel/WordPack.lean` factors the 64-bit assembly used by the loop vector
add's size register and by the dword/qword view into one `packWords`
operation:

* `packWords_eq_append`: packing is `hi ++ lo`;
* `packWords_truncate` / `packWords_shift_truncate`: truncation recovers the
  two 32-bit halves;
* `packWords_id`: splitting and repacking a 64-bit word is the identity.

The loop continuation guard is now a kernel-checked lexicographic
comparison. `vaLoopSize_toNat` exposes the packed value as
`hi.toNat <<< 32 ||| lo.toNat`, and `or_shift_lt` proves that comparing two
packed words is exactly `hi < sizeHi ∨ hi = sizeHi ∧ lo < sizeLo`. The
`Nat` proof uses only the disjoint-halves addition lemma
`Nat.two_pow_add_eq_or_of_lt`.

This removes the `bv_decide` certificate from `vaGuard32_eq`, and the same
packing identities remove it from `vaLoopSize_id`, `vaLoopSize_truncate`,
`vaLoopSize_shift_truncate`, `qwordOf_setQword`,
`writeId24_selected_qword` and `wordAt_setWord_same`. Their 32 loop-module
dependants and `fmha_wordview_summary` become kernel-checked as well.

Native-certificate theorems drop from 46 to **12**; documented
`Classical.choice` exceptions drop from 1245 to **1240**. The remaining
native certificates are the bf16 rounding/conversion cluster and the
summaries that depend on it.

## Stage 355: the packed-half roundtrips, kernel-checked

`Intel/Bf16Decode.lean` and `Intel/Bf16Pack.lean` no longer use `bv_decide`
for the packed-pair roundtrips:

* `bf16Pair_low` / `bf16Pair_high`: the low and high halves of
  `bf16Pair lo hi` are `lo.zeroExtend 32` and `hi.zeroExtend 32`;
* `bf16Lo_pair` / `bf16Hi_pair`: unpacking a packed pair returns its halves;
* `bf16Pair_lo_hi`: packing `bf16Lo w` with `bf16Hi w` returns `w`.

The proofs use new kernel-checked bit algebra (`and_mask16_of_lt`,
`zeroExtend_and_mask`, `truncate_zeroExtend`, `or_shift_*_zeroExtend`,
`word_ext_halves`, `pair_pack_eq`) built on the stage-332 mask lemmas.
Native-certificate theorems drop from 51 to **46**.

## Stage 354: the surviving-payload NaN case, kernel-checked

`Intel/FmhaHalfUpSpecial.lean`'s `bf16RoundHalfUp_nan_high` (a NaN whose
top seven mantissa bits survive and whose low bits do not carry stays a
NaN) is now proved with the `Nat`-level field accessors instead of by
`bv_decide`. The accessors moved down to `Intel/Bf16Fields.lean` so the
special-case module can import them; `Intel/TlaBf16Fields.lean` is now a
re-export shim.

Native-certificate theorems drop from 53 to **51**.

## Stage 353: FP32 field accessors at the `Nat` level

`Intel/TlaBf16Fields.lean` gives the remaining bf16 proofs their field
extraction in `Nat` form, so they can be reasoned about with `omega` and
the `Nat` div/mod lemmas instead of `bv_decide`:

* `word_exp_toNat`: the biased exponent is `(x / 2^23) % 256`;
* `word_mant_toNat`: the mantissa is `x % 2^23`;
* `word_hi7_toNat`: the top seven mantissa bits are `(x / 2^16) % 128`;
* `bf16_toNat`: the half-up high half is
  `((x + 2^15) % 2^32) / 2^16 % 2^16`.

All four are kernel-checked.

## Stage 352: the half-ulp rounding core, kernel-checked

`Intel/FmhaHalfUlp.lean`'s three rounding lemmas are now proved at the
`Nat` level instead of by `bv_decide`:

* `halfUpRoundBits_toNat'`: the rounded value is
  `((m + 2^15) / 2^16) * 2^16`;
* `halfUpRoundBits_upper`: rounding down never exceeds `m + 2^15`;
* `halfUpRoundBits_lower`: the result is within `2^15` below `m`;
* `halfUpRoundBits_low_zero`: the rounded value has zero low 16 bits.

These were load-bearing: native-certificate theorems drop from 69 to
**53**, and documented `Classical.choice` exceptions drop by eleven.

## Stage 351: a kernel-checked exponent-carry case split

`Intel/FmhaHalfUlpBits.lean`'s `fpRExp_bv_cases` (the exponent field of
`((x + 0x8000) >>> 16)` either stays or increments by one) is now proved at
the `Nat` level: the field is `(x / 2^23) % 256`, and adding `2^15` raises
the quotient by at most one; the hypothesis `exponent <= 254` rules out the
`255 -> 0` wrap.

Native-certificate theorems drop from 71 to **69** (the theorem and one
downstream dependent).

## Stage 350: a kernel-checked rounded-significand bound

`Intel/FmhaHalfUlpBits.lean`'s `fpRSigBV_lt` (the rounded significand fits
in 24 bits) is now proved at the `Nat` level instead of by `bv_decide`:
the masked mantissa is below `2^7`, its left shift by 16 stays below
`2^23`, and the sum with the implicit leading bit stays below `2^24`.

Native-certificate theorems drop from 74 to **71** (the theorem and two
downstream dependents).

## Stage 349: the KV loop counter sequence

`Intel/TlaPKvTiles.lean` turns the loop-body count into the actual tile
sequence. Repeating the PC 1675 increment `n` times adds `n` to the counter
`r1.10`:

* `loopIncN_value`: the counter after `n` iterations is the initial counter
  plus `BitVec.ofNat 32 n` (the ALU word is 32-bit).
* `loopIncN_toNat`: without 32-bit wrap the Nat counter is `init + n`.
* `kvTiles_in_range`: when `init < bound`, every visited iteration
  `i < kvBodyCount init bound` maps to a KV tile `init + i` inside the range.

All four theorems depend only on `propext` and `Quot.sound` — no
`Classical.choice`, no native certificates.

## Stage 348: unrolling the KV loop into the tile fold

`Intel/TlaPIterStep.lean` connects the machine loop to the algebraic fold.
`iterStep n p T` is the loop shape: apply the step for iteration `0`, then
`1`, ... `n-1`.

* `iterStep_eq`: the n-fold iteration equals `tileRun` of the per-iteration
  parameter list in program order.
* `iterStep_prod`: per-element product decomposition.
* `iterStep_telescope`: when the factors are the online-softmax rescales
  over successive maxima, the initial tile is scaled by the single
  telescoped factor.
* `iterStep_kvBody`: stage 321's `kvBodyCount` unrolls into the same fold.

## Stage 347: telescoping the rescale factors

`Intel/TlaPRescale.lean` collapses the product of successive online-softmax
rescales:

* `rescalesFrom e m0 ms` is the factor list `e (m0 - m1), e (m1 - m2), ...`
  and `lastOf` its final maximum;
* `rescales_prod`: for any nonempty maximum list the product is
  `e (m0 - lastOf ms)`, by the exponential law;
* `tileRun_maxima`: the stage-346 tile decomposition specialised to these
  factors — the initial tile is scaled by the single telescoped factor.

With `TlaOnlineSoftmax`, the loop-level rescale algebra is closed: the
output after a KV run is the final maximum's exponential times the initial
tile plus the weighted per-tile contributions.

## Stage 346: the loop-carried tile accumulator

`Intel/TlaPTileAcc.lean` isolates the algebraic skeleton of the KV loop's
output accumulator: each iteration rescales the tile by `alpha` (the
online-softmax factor `exp (m_old - m_new)`) and adds the iteration's PV
tile `S`.

* `tileStep`/`tileRun`: one iteration and the fold over a list of
  `(alpha, S)` pairs in program order.
* `tileRun_append`: prefix/suffix composition.
* `tileRun_decomp`: the result is the initial tile scaled by the product of
  all factors plus the zero-initialised fold.
* `tileRun_single`: one-step unfolding.

The factors and PV tiles come from `TlaOnlineSoftmax` and the physical PV
phase (`pvPhase_sum`); this module is the bookkeeping that connects them.

## Stage 345: the PC 1367 load words

`Intel/TlaPLoadWords.lean` closes the census: `awindow_classified` leaves
exactly eight words outside the value-covered and exp-sourced classes, and
they are the block2d load at PC 1367:

* `loadWords_residual`: the depth-0 words are exactly `r14` 5, `r16` 2,
  `r25` 4-7 and `r30` 10-11.
* `loadWords_prov`: every one has `prefillAProv = other 1367`.
* `loadWords_depth`: they are exactly the depth-0 census.
* `gWordAt_writeWindow2`: the word-level value shape of a 16-lane load into
  a two-register window — word `base*16 + w` is the low half of `f (w/2)`
  for even `w` and the high half for odd `w`. Composed with stage 316's
  `load1367_store566_roundtrip`, this identifies the eight values with the
  PC 566 spill of the pre-block registers.

Every one of the 272 A-window words is now either value-covered (264) or a
classified PC 1367 reload (8).

## Stage 344: the exp-1308 and exp-1327 residual words

`Intel/TlaPExp1308.lean` values the last nine exp-sourced residual words:

* exp 1308 (`r45 <- r10`) -> add 1379 (`r18 <- r45`) -> move 1390 -> move
  1391 (-> move 1394 for the r14/r16 words): `r14` 6/7 and `r16` 3 read
  `rf 11 3`, `rf 11 7`, `rf 11 7`; `r30` 12-15 read `rf 11 1`, `rf 11 3`,
  `rf 11 5`, `rf 11 7` (`row14e6`, `row14e7`, `row16e3`, `row30e12` ...
  `row30e15`).
* exp 1327 (`r36 <- r25`) -> add 1373 (`r23 <- r35`) -> move 1391 -> move
  1394 -> move 1399: `r16` 0/1 read `rf 25 3` and `rf 25 7` (`row16x0`,
  `row16x1`).

`row1308_residual` and `row1327_residual` confirm these are exactly the
exp-1308 and exp-1327 parts of the residual. A-window value coverage is
now 264 of 272; the only words without a value theorem are the eight
PC 1367 spill-reload words.

## Stage 343: the exp-1332 residual words

`Intel/TlaPExp1332.lean` values the five residual words sourced from
exp 1332 (`r27 <- r15`):

* through add 1363 (`r10 <- r27`), move 1366, move 1389, move 1391:
  `r29` words 0 and 1 read `rf 15 3` and `rf 15 7` (`row29e0`,
  `row29e1`).
* through add 1370 (`r8 <- r26`), move 1381, move 1390, move 1391:
  `r14` word 4 reads `rf 15 7`, `r30` words 8 and 9 read `rf 15 3` and
  `rf 15 7` (`row14e4`, `row30e8`, `row30e9`).

`row1332_residual` proves these are exactly the exp-1332 part of the
residual. A-window value coverage: 255 of 272; the remaining 17 are the
eight spill-reload words and the nine exp-1308/1327 words.

## Stage 342: the exp-1375 residual words

`Intel/TlaPExpFrags.lean` values the four residual words sourced from
exp 1375, carried through three moves:

exp 1375 (`r7 <- r7`) -> add 1378 (`r7 <- r7`) -> move 1381 (`r17 <- r7`)
-> move 1389 (`r21 <- r14`) -> move 1391 (`r29 <- r22`).

The four values are `(expFun (rf 7 3) + 0x8000) >>> 16`,
`(expFun (rf 7 7) + 0x8000) >>> 16`, `(expFun (rf 8 3) + 0x8000) >>> 16`
and `(expFun (rf 8 7) + 0x8000) >>> 16` (`row29exp4` ... `row29exp7`,
bundled in `row29exp_value`). `row29exp_residual` confirms these are
exactly the exp-1375 part of the residual.

A-window value coverage: 250 of 272. The remaining 22 are the eight
spill-reload words and 14 exp-sourced words (exps 1308, 1327, 1332).

## Stage 341: closure census of the A window

`Intel/TlaPAWindowCensus.lean` records the set of A-window words covered by
the value theorems (`stageRows`: 182 words from stages 330-340) and proves,
by `decide`:

* `valueCovered_count`: 246 of 272 words have a value theorem (the 64
  simple exp/mad chains plus the 182 staged words).
* `awindow_classified`: every one of the 272 words is value-covered, a
  load (depth 0), or `expSourced` (its add source is a recorded exp
  output). Nothing falls outside these three classes.
* `awindowResidual_length`: exactly 18 words are residual (not
  value-covered, not loads).
* `awindowResidual_exp`: every residual word's add source is one of the
  exps 1308, 1327, 1332 or 1375 — so their value forms are
  `(expFun (rf src lane) + 0x8000) >>> 16` with a longer move chain.

These four theorems depend only on `propext` — no `Classical.choice`, no
native certificates.

## Stage 340: two-move fragments at r14 and r16

`Intel/TlaPFrags.lean` handles two of the remaining depth-1 fragments, which
need two moves before their add:

* `r14` lanes 0-3: move 1394 (`r14 <- r30`), move 1391 (`r29 <- r22`),
  add 1373 (`r23 <- r35`); lane `l` lands on dword `(24, 1+2l)` and reads
  `rf 36 (1+2l)` (`row14frag`).
* `r16` lanes 4-7: move 1399 (`r15 <- r12`), move 1394 (`r14 <- r30`),
  add 1388 (`r30 <- r29`); lane `l` lands on dword `(31, 2l-7)` and reads
  `rf 30 (2l-7)` (`row16frag`).

The remaining depth-1 fragments (r14 lanes 4/6/7, r16 lanes 0/1/3, r29
lanes 4-7, r30 lanes 8/9/12-15) need three-move chains or packed reads; the
eight load words (r25 lanes 4-7 and four more) are the PC 1367 spill
reloads rather than half-up results. A-window value coverage is 246 of 272.

## Stage 339: the rows-25/30 clusters

`Intel/TlaPRows2530.lean` adds two more clusters (12 words):

* `r25` lanes 0-3: move 1390 (`r25 <- r18`), add 1379 (`r18 <- r45`);
  half-up of `rf 45 l` (`row25deep`).
* `r30` lanes 0-7: move 1391 (`r29 <- r22`), add 1373 (`r23 <- r35`);
  the relative lane is `16 + l`, so lane `l` reads dword `(24, l)` of the
  add's window, i.e. `rf 36 l` (`row30deep`).

`r25` lanes 4-7 are **not** add outputs: move 1381 (`r17 <- r7`, PC 1381)
overwrites the pair after add 1379, so those words belong to the load
class, not the half-up class.

A verified census settles the counts: 56 exp chains, 8 mad chains, stage
337's 56 words overlap those in 40 places (so +16), stage 338 adds 64, this
stage adds 12. Depth-1 coverage is 156 of 182; A-window value coverage is
238 of 272.

## Stage 338: the rows-18/20/22/24 clusters

`Intel/TlaPRows1824.lean` adds four full rows (64 words), each a half-up of
a pre-block window:

* `r18` lanes 0-7: move 1395 (`r18 <- r34`), add 1353 (`r33 <- r17`) ->
  `rf 18 l`; lanes 8-15: add 1382 (`r35 <- r30`) -> `rf 30 (l-8)`.
* `r20` lanes 0-7: move 1396 (`r19 <- r32`), add 1353 -> `rf 18 l`;
  lanes 8-15: add 1382 -> `rf 30 (l-8)`.
* `r22` lanes 0-7: move 1397 (`r22 <- r38`), add 1345 (`r37 <- r21`) ->
  `rf 22 l`; lanes 8-15: add 1344 (`r39 <- r34`) -> `rf 34 (l-8)`.
* `r24` lanes 0-7: move 1398 (`r23 <- r36`), add 1345 -> `rf 22 l`;
  lanes 8-15: add 1344 -> `rf 34 (l-8)`.

The relative lane index is `l` when the move writes the row itself and
`16 + l` when it writes the row below, which is why the generic lemma was
relaxed to `l < 32`. A census check shows the 64 words are disjoint from
the simple-chain set. A-window value coverage: 226 of 272 words.

## Stage 337: the first depth-1 move-plus-add clusters

Most of the remaining depth-1 A-window words are one half-up applied to the
high half of a dword that a single move reads. `Intel/TlaPMoveAdd.lean`
proves the generic shape (`move_pAddStep_word`): for a move `⟨md, ms⟩` over
`pAddStep rf ad as`, lane `l` reads dword `(ms + l/8, l%8)` of the add and
takes its high half.

Five clusters follow directly, covering 56 words:

* `r21` all 16 lanes: move 1389, add 1376 (`r14 <- r44`) -> half-up of
  `rf (44 + l/8) (l%8)` (`row21deep`).
* `r27` all 16 lanes: move 1393, add 1387 (`r40 <- r48`) -> half-up of
  `rf (48 + l/8) (l%8)` (`row27deep`).
* `r14` lanes 8-15: move 1394, add 1388 (`r30 <- r29`) -> `rf 30 (l-8)`
  (`row14high`).
* `r15` lanes 0-7: move 1399, add 1362 (`r11 <- r8`) -> `rf 9 l`
  (`row15low`).
* `r15` lanes 8-15: move 1399, add 1360 (`r13 <- r10`) -> `rf 10 (l-8)`
  (`row15high`).

`moveAdd_depth` pins the 56 words to the depth-1 census. Correction to the
first count: 32 of these 56 words are already simple exp chains and 8 more
are mad chains, so the stage adds 16 new words, taking A-window value
coverage from 146 to 162 of 272.

## Stage 336: the depth-3 chains

`Intel/TlaPDeep3.lean` covers the 32 depth-3 A-window words. They fall into
four eight-lane families, each three nested half-ups of one incoming
register window:

* `r23` words 0-7: add 1352, add 1382, add 1386, move 1398; three half-ups
  of `rf 12 w` (`row23deep`).
* `r26` words 8-15: add 1344, add 1380, add 1383, move 1392; three half-ups
  of `rf 35 (w-8)` (`row26deep`).
* `r28` words 8-15: the same adds; move 1393 reads at lane `16 + w` and
  lands in the same `r43` half (`row28deep`).
* `r29` words 8-15: add 1349, add 1373, add 1374, move 1391; three
  half-ups of `rf 34 (w-8)` (`row29deep`).

Every add here reads another add's dword, so no packed-pair carry appears
(contrast the row-29 depth-2 case). `deep3_depth` pins all 32 words to the
depth-3 census.

With this stage the multi-add blocks are complete: 146 of the 272 A-window
words now have value forms (64 simple exp/mad chains plus the 82 words of
stages 330-336). The remaining 126 are the eight PC 1367 load words and the
118 depth-1 words whose add source is not a recorded exp destination; those
need the stage-307 provenance chain extended one level down.

## Stage 335: the row-29 packed-dword words

`Intel/TlaPRow29.lean` resolves the last two depth-2 A-window words (`r29`
words 2 and 3), completing the depth-2 set. The chain is add 1338
(`r24 <- r47`), move 1361 (`r28 <- r24`), add 1363 (`r10 <- r27`), move
1366 (`r16 <- r10`), move 1389 (`r21 <- r14`), move 1391 (`r29 <- r22`).

Unlike every other row, the second add reads a **packed dword**: the pair
written by move 1361, not a single 16-bit word. Adding `0x8000` to that
pair can carry from the low half into the high half, so the value forms
keep the pair explicit
(`(((lo &&& M) ||| ((hi &&& M) <<< 16)) + 0x8000) >>> 16`, with
`lo`/`hi` the high halves of `rf 47 6`/`rf 47 7` and, for word 3,
`rf 48 6`/`rf 48 7`). This is the one place in the depth-2 set where a
plain two-half-up form is not correct, and it is the reason the depth-3
rows will need the same packed treatment.

## Stage 334: the row-16 chains

`Intel/TlaPRow16.lean` resolves the last eight-word depth-2 block. The chain
is add 1352 (`r31 <- r12`), add 1353 (`r33 <- r17`), add 1384
(`r32 <- r32`), move 1394 (`r14 <- r30`), move 1399 (`r15 <- r12`). The
outer move takes the high half of the inner move's dword pair, so the value
comes from the second source word. Lanes 8-11 read the incoming `r13`
window at `2w-15` (`row16_lo11`); lanes 12-15 read the incoming `r17`
window at `2w-23` (`row16_hi15`). `row16_depth` pins the eight words to the
depth-2 census: the depth-2 set is now complete except row 29's two words.

## Stage 333: the row-23, row-26 and row-28 chains

`Intel/TlaPRows2328.lean` resolves twenty-four more depth-2 A-window words.
All three rows have the row-19 shape:

* `r23` words 8-15: add 1345 (`r37 <- r21`), add 1386 (`r36 <- r36`), move
  1398 (`r23 <- r36`); two half-ups of the incoming `r21` window
  (`row23_hi`).
* `r26` words 0-7: add 1339 (`r41 <- r39`), add 1383 (`r42 <- r42`), move
  1392 (`r26 <- r42`); two half-ups of the incoming `r40` window
  (`row26_lo`).
* `r28` words 0-7: the same adds; the move 1393 reads `r40` at lane `16+l`,
  which lands in the `r42` half, and the value form is the same
  (`row28_lo`).

`rows2328_depth` pins the twenty-four words to the depth-2 census; the
depth-2 gap is now 10 words (row 16's eight and row 29's two).

## Stage 332: kernel-checked word-bit algebra

`Intel/TlaWordBits.lean` replaces the `bv_decide` steps of the word-move
and P-dword layer with kernel-checked bit-vector proofs. The identities are
`ushr16_land`, `and16_ushr16`, `shift16_and16`, `or_shift_ushr16`,
`and_or_shift_land16`, `mask16_getLsbD`, plus the three numeral forms of the
16-bit mask (`0xFFFF`, `(65535 : Nat) : Word`, `BitVec.ofNat 32 65535`),
which are syntactically distinct even though they are equal.

`gWordAt_land`, `gWordAt_pMoveReg_dst`, `packBf16Words_lo`,
`packBf16Words_hi` and `dword_ext` now carry no native-certificate axioms,
and every consumer — the P repack, the P value chains, the row-19 words and
the phase summaries — inherits the clean footprint. The row-19 word
theorems are now in the headline audit list as well (stage 330 kept them
out while they carried native certificates). Native-certificate
theorems drop from 106 to 74. What remains is concentrated in the bf16 and
half-ulp bit lemmas (`FmhaHalfUlp*`, `Bf16Pack`, `Bf16Decode`,
`TlaBf16Rne`, `TlaBf16HalfUp`), the loop modules (`LoopP3/P6`,
`LoopKernelExit`, `LoopMultiIteration`), `DwordView`, `LoopPack` and
`TlaWordView.wordAt_setWord_same`.

## Stage 331: the audit reads every report

`Tools/check_axioms.py` no longer misses theorems with long axiom lists. The
parser joins multi-line `#print axioms` reports, `discover` builds names from
the enclosing `namespace` declarations (so nested namespaces such as
`IntelGpu.Flags` and `IntelGpu.Exec` resolve), and native `bv_decide`
certificates are reported in their own `NATIVE:` category instead of being
skipped or lumped with `Classical.choice`.

The corrected sweep is 2844 theorems, 1156 documented `Classical.choice`
exceptions, and 106 theorems that still depend on `bv_decide` native
certificates. That last number was invisible before this stage: any report
with four or more axioms was silently dropped, which hid the word-move,
bf16, loop and P-chain dependencies. Reducing it is now an explicit
trusted-base task, starting with `gWordAt_land`/`gWordAt_pMoveReg_dst`,
which the whole P-repack and P-chain stack inherits.

## Stage 330: the row-19 double-add chains

`Intel/TlaPRow19.lean` resolves the sixteen depth-2 A-window words in `r19`.
The chain is add 1352 (`r31 <- r12`), add 1353 (`r33 <- r17`), add 1384
(`r32 <- r32`), move 1396 (`r19 <- r32`). Lanes 0-7 read the incoming `r13`
window, lanes 8-15 the incoming `r17` window, and both halves are two
half-ups away from the pre-block value (`row19_lo`, `row19_hi`,
`row19_value`). `row19_depth` confirms these are exactly the row-19 entries
of the depth-2 census, cutting the depth-2 gap from 50 words to 34.

Trust note: the word-read lemmas of stage 292 (`gWordAt_land`,
`gWordAt_pMoveReg_dst`) are closed with `bv_decide`, which leaves native
certificate axioms in the kernel footprint. The audit's single-line parser
does not display multi-line axiom reports, so the chain theorems of stages
315, 330 (and their descendants) are outside the headline audit. Replacing
those `bv_decide` steps with kernel-checked bit-vector lemmas is a
trusted-base task.

## Stage 329: the PV phase at the word level

`Intel/TlaFmhaPvWord.lean` rewrites both A functions of every phase slab
into the 272-word table: `dpasSlab_readA16_pRepack` turns
`readA16 (pRunReg rf ...)` into `bf16Half (pRepackDword rf ...)`, i.e. a
pair of consecutive words of `prefillPvATrace`. `pv74_phaseV_repacked` ...
`pv194_phaseV_repacked` restate all sixteen accumulators in this form
(`PvPhaseWordAll`); the P value chains now plug directly into the DPAS
operands.

## Stage 328: the PV phase under the V load

`Intel/TlaFmhaPvVState.lean` closes the V-load state model. The restored
window covers `r30..r45`, so B bases `r30` and `r38` both read the constant
BF16 1.0 pattern (`vOverlay_constant`). Every one of the sixteen groups
therefore has the same shape: one repacked slab with B above the window
(`r46` or `r54`) and one repacked slab with B inside it (`physSlab_vOverlay_high`,
`physSlab_vOverlay_low`). `pvGroupV_two` proves the generic group, the eight
`(54, 38)` groups join the eight `(46, 30)` groups in `pvGroupsV_all`, and
`pv74_phaseV` ... `pv194_phaseV` give the whole phase in the two-slab closed
form (`pvPhaseV_all`).

## Stage 327: the whole PV phase

`Intel/TlaFmhaPvPhase.lean` composes the sixteen PV accumulator groups into
the whole DPAS block. All 32 atoms read only words below `r74`, the
sixteen accumulator windows in `pvAccs` are pairwise disjoint, so running
the phase program order leaves each accumulator equal to its initial block
plus the slabs of its own group (`pvPhase_sum`). The bridge is
`readTileC_physRun_filter`: a full run and a run of just the selected atoms
agree on the selected tile, given agreement below `r74` and on that tile.
`FmhaPvPhaseSummary` records the result in `fmha_prefill_summary`.

## Stage 326: mixed PV groups

`Intel/TlaFmhaPvMixed.lean` covers the eight PV accumulator groups that mix
one atom above the repack (`r46`) with one atom over the restored V window
(`r30`): 74, 82, 106, 114, 138, 146, 170 and 178. `vOverlay` models the V
load on top of the repacked P state; `pvMixedTwo_sum` gives the accumulator
as the initial block plus one repacked slab and one constant-128 slab, and
`pvMixedAll_sum` instantiates it for all eight groups. The same
decomposition with the A slab written as the repack dwords is
`pvMixedTwo_sum_repacked`.

## Stage 325: the eight B=30 atoms in the V state

`Intel/TlaFmhaPvB30.lean` evaluates the B side of the eight B=30 PV atoms in
the concrete V-load state: each one is the constant-128 slab
(`pvB30Atoms_slab`). The A side remains the repacked or loaded window.

## Stage 324: all B-above PV groups

`Intel/TlaFmhaPvGroups.lean` covers the eight PV accumulator groups whose B
bases are above the repack (90, 98, 122, 130, 154, 162, 186, 194).
`pvAboveGroups_phys_sum` proves each of their accumulators is the initial
block plus the repacked slabs for rows `m < 4`.

## Stage 323: generic PV group over the repacked A window

`Intel/TlaFmhaPvGroup.lean` generalizes stage 322 to any PV accumulator
group whose A bases are in the written window and whose B bases are above
the repack (`pvGroup_phys_sum_repacked`). It is instantiated at `pv90`
(`pv90_phys_sum_repacked`); eight of the sixteen groups satisfy the B
condition.

## Stage 322: a physical PV group over the repacked A window

`Intel/TlaFmhaPv98.lean` composes the physical DPAS run of the `pv98` group
(two atoms, B bases 54/38, A bases 22/14) with the repacked A window.
`pv98_phys_sum_repacked` proves the `r98` accumulator after the group is the
initial block plus the two physical slabs, each A read coming from
`pRepackDword` for rows `m < 4`.

## Stage 321: KV-loop iteration count

`Intel/FmhaLoopCount.lean` proves the exact number of loop-body executions
from the tail exit condition: starting from counter `init` and bound
`r1.14 >> 5`, the loop runs `max 1 (bound - init)` bodies
(`kvBodyCount_eq`, `fmhaLoopBodyCount`). At least one body runs before the
first exit check.

## Stage 320: causal LSE conformance

The LSE example was patched with an `FMHAConfig<true, ...>` instantiation and
causal verify calls. On the lab GPU, the full-kernel and sequence-parallel
combined outputs match the causal reference at 256/512 (batch 1) and 256
(batch 2). The host log-sum-exp reference is non-causal, so its check reports
a large error and the process exits `Error Internal` on that single check.
Recorded in `Tools/conformance/sycl_tla_fmha.md`. No Lean declarations
change.

## Stage 319: the 16-lane views diverge

`Intel/TlaGlobalViewDiverge.lean` proves that a 16-lane flat write is not
the global write (`flatWrite_ne_gWrite_16`): lane 8 lands at flat `(0,8)` but
global `(1,0)`. This is why the flat ALU/math model needs a global rewrite,
not a post-processing bridge.

## Stage 318: short-window flat/global bridge

`Intel/TlaGlobalViewFlat.lean` defines the flat writer and proves that for
windows of at most eight lanes it equals the global writer
(`flatWrite_eq_gWrite_of_le8`), with the flat read/frame laws and
`flatRead_eq_gRead_of_lt8`. This covers scalar and 8-lane instructions;
16-lane windows are where the views diverge.

## Stage 317: global register-view layer

`Intel/TlaGlobalView.lean` adds the generic global reader/writer:
`gRead rf base lane` and `gWrite rf base lanes f`, with the read/frame laws
(`gWrite_read`, `gWrite_frame`), the first-8/cross-register split
(`gRead_first8`, `gRead_cross`) and the identification of `pExpStep` and
`pAddStep` with `gWrite`. This is the foundation for bridging the flat
ALU/math window view.

## Stage 316: spill/reload provenance of the eight load words

`Intel/TlaPRepackSpill.lean` shows that the PC 1367 load supplying the eight
non-half-up A words reads `ss[a0.2][r2:1-0xF800]`, the same scratch slot
written by the PC 566 store of `r10:4`: `store566_spec`, `load1367_spec` and
`load1367_store566_roundtrip`. The eight words are spill/reload data, not
half-up results.

## Stage 315: the first depth-2 value chain

`Intel/TlaPExpChain2.lean` resolves the lane offsets of a double-add chain:
exp 1330 -> add 1352 -> add 1384 -> repack 1394 -> repack 1399, ending at
`(r16, word 8)`. The final word is
`((expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16`. This is the first
depth-2 value form; the remaining depth-2/3 chains follow the same pattern
with different offsets.

## Stage 314: consolidated status

The proposal section 8 and the HTML gap table now reflect the stage-313
state: decode/execution totals, the half-ulp conversion chain, the P repack
and its 64 simple value chains, the add-depth split, and the remaining
longer-chain, register-view, hardware and scheduler gaps. No Lean
declarations change.

## Stage 313: add-depth census

`Intel/TlaPRepackDepth.lean` counts the half-up adds on each A-window word's
ancestry. Of the 272 words, 8 come from the PC 1367 load, 182 have one add,
50 have two adds, and 32 have three; the depth sum is 378
(`prefillADepths_*`). This quantifies the remaining multi-add value work.

## Stage 312: the mad value chain

`Intel/TlaPExpChainMad.lean` models the PC 1313 mad `r49 = -r4.7 * r49 +
r9.2` and proves the value chain for its eight lanes: mad 1313, add 1387
(`r40 <- r48`), repack 1393 into `r27`. Each mad-sourced A word is
`((-rf(4,7) * rf(49,lane) + rf(9,2)) + 0x8000) >>> 16`. This completes the
64 simple chains.

## Stage 311: simple-chain census

`Intel/TlaPExpChainCensus.lean` computes the simple chains automatically:
`simpleExpChainParams` finds the 56 A words whose producer is a recorded exp,
whose add source equals the exp destination, and whose last move reads the
add destination. `simpleExpChain_value` gives the generic value form for each.
`simpleMadChainCount` adds the 8 mad chains, for 64 simple chains in total.
The 194 longer chains remain separate.

## Stage 310: generic chain and instances

`Intel/TlaPExpChainAll.lean` generalizes the stage-309 chain to arbitrary exp
destination/source, add destination and move destination.
`exp_add_move_chain` proves the value form for lane `l < 16`; four instances
are recorded (PCs 1375/1378/1381, 1318/1388/1394, 1323/1376/1389,
1308/1379/1390), with census checks against the parsed exp specs and the
add/move PC lists.

## Stage 309: the first exp -> add -> repack value chain

The ALU/math steps use a flat per-window register view while the repack uses
the global `(register, dword)` view. `Intel/TlaPExpChain.lean` defines the
global P-steps `pExpStep` and `pAddStep` and proves the first complete value
chain: `math.exp` at PC 1375, `add 0x8000` at PC 1378, repack at PC 1381.
For lane `l < 16`, the repacked A word is
`(expFun source + 0x8000) >>> 16`, i.e. the half-up high half of the MUFU
output (`exp1375_add1378_mov1381` and the `bf16RoundHalfUp` form).

## Stage 308: parsed exp producers

`Intel/TlaPRepackProvSpec.lean` records the twelve exp producers
`(pc, dst, src)` used by the A-window chain and proves each decoded
instruction parses to the `(16|M0) math.exp rD.0<1>:f rS.0<1;1,0>:f` form
(`prefillAExpSpecs_parse`). `TlaMath.value_exp` gives the MUFU value at a
lane. This is the instruction-level bridge for the 174 exp-sourced A words.

## Stage 307: producer chain of the A window

`Intel/TlaPRepackProvChain.lean` traces the **source** of each A-window
half-up add through the 1269-1399 event list. The 264 add sources split into
82 earlier `addHigh` results, 174 `math.exp` outputs at PCs 1303/1307/1308/
1316/1318/1320/1321/1323/1327/1332/1334/1375, and 8 outputs of the PC 1313
mad. The eight load-written words of stage 303 are outside this chain.

## Stage 306: full producer census of the half-up block

`Intel/TlaPRepackProvFull.lean` prepends the 67 writer events of PCs
1269-1335 to the repack slice. Re-running the source trace over the 512 add
words leaves no initial-state sources: 140 are earlier `addHigh` results and
372 are producer outputs, all at PCs 1269-1335 or the PC 1375 exponential
(`prefillAllAddSourceProvs_pcs`). The opaque values are governed by the MUFU
and ALU models.

## Stage 305: sources of the 32 half-up adds

`Intel/TlaPRepackProvSrc.lean` traces the high source word of every add lane
through the preceding events. The 512 source words split into 356 initial
state, 140 earlier `addHigh` results, and 16 from the PC 1375 `math.exp`
(all feeding the add at PC 1378). This is the in-slice producer census for
the half-up block; the remaining P producers are outside PC 1336.

## Stage 304: coordinates of the non-half-up A words

`Intel/TlaPRepackProvA.lean` maps the eight load-written words of stage 303
to four-register A operand coordinates. Six lie inside the A4 windows:
`(14,0,2,1)`, `(14,2,1,0)` and `(22,3,2,0/1)`, `(22,3,3,0/1)`; the two
`r30` words are outside them (`prefillA_outside_A4`). This is the exact
remaining P-dataflow exception set.

## Stage 303: last-writer provenance of the P window

`Intel/TlaPRepackProv.lean` transcribes the 64 instructions of PCs 1336-1399
as add/move/other events and checks the 32 add and 16 move entries against
the parsed dump lists. `provTrace` walks the reversed events and returns the
last writer of each word. `prefillA_prov` proves every one of the 272 words
of `r14..r30` is either a half-up add result or the PC 1367 load:
`prefillAProv_addHigh_count` gives 264 `addHigh`, and
`prefillA_other_positions` lists the eight load-written words. This is the
static P dataflow trace; value composition through the opaque producers is
the remaining step.

## Stage 302: Infinity and NaN edge cases

`Intel/FmhaHalfUpSpecial.lean` records the special-value behavior of the
half-up conversion. Infinities stay infinities; a NaN with surviving high
payload and no carry stays a NaN (`bf16RoundHalfUp_nan_high`); a low-only
payload is dropped to infinity (`bf16RoundHalfUp_nan_payload_lost`); and an
all-ones payload can carry through the exponent and wrap
(`bf16RoundHalfUp_nan_wrap`). Finite normal and subnormal inputs are stages
298-301.

## Stage 301: the subnormal half-ulp bound

`Intel/FmhaHalfUlpSub.lean` covers subnormal inputs. Their value is `2*m` at
the `2^-150` scale, so `fp32SubScaled` doubles the significand;
`fp32SubScaled_halfUlp` proves the two-sided bound at `2^16` (half a BF16
subnormal ulp) for both signs, `bf16Subnormal_halfUlp` specializes it to the
word-level fraction (`fpSubSigBV`, no implicit bit), and
`fp32SubScaled_zero` handles zero. Infinities and NaNs are excluded.

## Stage 300: the machine `add 0x8000`

`Intel/FmhaHalfUpAdd.lean` connects the bound to the ALU step.
`add8000Instr dst src` is the `(16|M0)` add form; `add8000_step_value` gives
`src + 0x8000` on every active lane, `add8000_high_eq` identifies the high
half with `bf16RoundHalfUp`, and `add8000_high_bound` applies the stage-299
two-sided bound to the source word. Composing the interleaved add/move order
remains separate.

## Stage 299: the FP32 word behind the half-ulp bound

`Intel/FmhaHalfUlpBits.lean` extracts the significand and biased exponent
from the FP32 word (`fpSigBV`, `fpExp`) and from the rounded high half
(`fpRSigBV`, `fpRExp`). `halfUpRoundBits_bits_bv` proves the rounded
significand equals `fpRSigBV`, or twice it on a carry;
`fp32Scaled_roundBits_eq` turns that into the scaled-value equality; and
`bf16RoundHalfUp_word_halfUlp` is the word-level two-sided half-ulp bound for
normalized inputs (`exponent <= 254`). Subnormals remain separate.

## Stage 298: the exponent-scaled half-ulp bound

`Intel/FmhaHalfUlpBinade.lean` represents a normalized FP32 value exactly as
`m * 2^(E-150)` with a 24-bit significand and biased exponent; `fp32Scaled`
is the value scaled by `2^150`. `fp32Scaled_halfUlp` proves the two-sided
bound at `2^(E+15)` (half a BF16 ulp) for both signs, and `fp32Scaled_carry`
shows that a rounded `2^24` is within the larger half ulp `2^(E+16)` of the
next binade. Extracting `(m, E)` from the FP32 word is the remaining
bit-level bridge.

## Stage 297: the loaded V window at `r30`

The repack writes `r30` (the move based at 29 covers `r29` and `r30`), but
the eight B=30 PV atoms read it as V. `Intel/TlaPRepackPv30.lean` proves the
V load at PC 1402 restores `r30..r45` with the packed BF16 1.0 pattern
(`pv_vload30_values`), the value survives the 1403-1455 slice
(`pv_vload30_survives`), and all eight B=30 atoms read it
(`pvDpas_B30_V`). This closes the B split of stage 295 on the concrete V
pattern.

## Stage 296: half-up provenance of the repack sources

`Intel/TlaPRepackHalfUp.lean` decodes the 32 `add 0x8000:uw` instructions of
the prefill dump (`prefillHalfUpAdds`, `prefillHalfUpAdds_length`) and proves
that every word read by the repack comes from a register covered by one of
their 16-dword destination windows (`prefillPvATrace_halfUp`). Together with
the odd-word census of stage 291 and `add8000_rounds`, this identifies the
A-window words as half-up rounding candidates. The interleaved add/move order
still has to be composed.

## Stage 295: every PV A window

`Intel/TlaPRepackPvAll.lean` lifts the A-side bridge to all 32 PV atoms. Each
atom uses an A base in 14/18/22/26, and its four-register window
`base..base+3` lies in `r14..r29`, the part of the repack that survives the
subsequent V load at `r30:16`. `readA16_pvDpas` and `physSlab_pvDpas` give
the read and slab forms for every atom and row `m < 4`. The B split is 24
atoms at V bases 38/46/54 above the repack and 8 at the loaded window 30.

## Stage 294: the first PV atom over the repacked window

`Intel/TlaPRepackPv.lean` lifts the `readA16` bridge to a physical slab and
instantiates it at the first PV atom of the prefill dump, `r98 r54 r22` (PC
1492; `pvFirst_head`). `physSlab_pRunReg` reads A from the repacked dwords
whenever the row is in `r14..r30` and B above the block; the repack writes at
most `r30`, so `readB16_pRunReg_frame` leaves the V window at `r54` intact.
`pvFirst_physSlab_table` gives the atom's A slab directly in terms of the
packed table words.

## Stage 293: the repacked window through the physical A reader

`Intel/TlaPRepackA.lean` extends the trace table to `r14..r30` (272 words,
136 dwords). `pRepackDword_eq` proves every destination dword is the packed
pair of its two traced source words, and `readA16_pRunReg`/`_table`
specialize the physical A read `A(m,k) = half k%2 of rf (base+m) (k/2)` to
the table whenever the row register is inside the written window. Bases
14/18/22 cover all eight rows; base 26 covers rows 0..4 (`r26..r30`), so rows
31..33 of that operand remain outside this block.

## Stage 292: dispatching the P `:uw` repack

`Intel/TlaWordMove.lean` gives the register-file step of a `(32|M0)` word
move: `pMoveReg` writes the two destination registers, `gWordAt` bridges the
word and register views, and `gWordAt_pMoveReg`/`gWordAt_pRunReg` prove the
block agrees with the word-state trace. `TlaDispatch` adds the `.wordMov`
class ahead of the generic move parser (`classifyOp_wordMov`,
`tlaStep?_wordMov`), and `Intel/TlaPRepackExec.lean` runs the sixteen real
prefill instructions through the FMHA dispatcher:
`runFmha_prefillPWord` shows the resulting register file is exactly the
`pRunReg` block and `runFmha_prefillPvA` specializes the 256-word A-window
table to machine execution.

## Stage 291: the P `:uw` repack window

`Intel/TlaPRepack.lean` fixes the word-level reading of the sixteen
`(W) mov (32|M0) rD.0<1>:uw rS.1<2;1,0>:uw` instructions in both dumps
(prefill PCs 1361-1399, LSE 1323-1351). A 32-byte GRF holds sixteen words, so
one move reads the 32 high halves of four registers and packs them into two
registers (`pRun_one_read`, `pRun_one_frame`); `pRun_read` composes a block.
For the prefill block, `prefillPvATrace_eq` proves the exact 256-word mapping
of the final A window `r14..r29`, `prefillPvATrace_rounded` shows every source
word is an odd word (a high half) of a rounded register, and
`pvDpas_srcA_repx` pins the four PV DPAS A bases 14/18/22/26.

## Stage 290: `join` reconvergence

`Intel/TlaJoin.lean` imports the sixteen `join (16|M0) Lxxxxx` instructions
of the LSE dump (first at PC 1981) and proves the plain prefill dump has none
(`fmhaJoin_count`). `classifyOp` short-circuits `join` to the `.sync` class,
and `tlaStep?_join` shows the generic dispatcher leaves the machine untouched.
Divergence itself remains the `Parked` model of `Intel/Divergence.lean`.

## Stage 289: half-ulp core bound

`Intel/FmhaHalfUlp.lean` proves the exact-integer core of the P conversion
error: on the 24-bit significand, the half-up rounded value stays within
half an ulp (`halfUpRoundBits_upper`/`_lower`) and is 16-bit aligned
(`halfUpRoundBits_low_zero`). The exponent scaling and the carry to the next
binade remain.

## Stage 288: the loop's initial counter

The tile counter is initialized in the prologue at PC 39, `r1.10 = r10.0 +
r9.0` (`fmhaLoopInit_value`), the scheduler's virtual tile index. Combined
with the tail's exit condition, the loop runs from that tile to
`seq_kv >> 5`; the exact workgroup-to-tile mapping is the next
scheduler-level step.

## Stage 287: loop counter and bound

The tail's `add r1.10, 1` and `shr r2.2, r1.14, 5` are proved
(`fmhaLoopInc_value`, `fmhaLoopBound_value`), and `fmhaLoopExit_counter`
gives the exit condition in terms of the sequence length: exit iff
`(seq_kv >> 5) <= counter + 1`.

## Stage 286: the loop tail

The tail increments `r1.10`, computes the bound `r2.2 = r1.14 >> 5`, sets
`f3.0 = (r1.10 < r2.2)`, and exits via `(W&~f3.0) jmpi _0_034` exactly when
the counter has reached the bound; otherwise `(W) jmpi _0_035` is the back
edge. `fmhaLoopExit_iff` proves the exit condition and
`fmhaBackJmp_taken` the unconditional back edge.

## Stage 285: the KV-tile loop

The prefill has one back edge: PC 1684 `(W) jmpi _0_035` targets the label
at PC 959. The loop body `959..1684` is 726 statements and contains all 32
QK^T atoms, 32 PV atoms and the 33 `math.exp` forms; PC 1680 is the
conditional exit to label `_0_034` at 1685.

## Stage 284: control-flow census

`Intel/FmhaCfg.lean` records the prefill control flow: 19 labels, 11 `jmpi`
(7 predicated, 4 unconditional), every jump target names a program label,
and the labels are distinct.

## Stage 283: 16-bit word view

`Intel/TlaWordView.lean` adds a word-granular view of the dword-addressed
register file: `wordAt` and `setWord` (two 16-bit words per dword), with
`wordAt_setWord_same` (read-after-write) and `wordAt_setWord_frame`
(different-dword frame). This is the foundation for the P `:uw` repack; the
exact mapping of the packing moves still needs hardware validation.

## Stage 282: the add-0x8000 instruction

PC 1341 parses to `add8000`, `add8000_value` proves it computes
`r37 + 0x8000`, and `add8000_rounds` shows the destination dword is exactly
the input of `bf16RoundHalfUp`; this links the P conversion model to the real
instruction.

## Stage 281: the P conversion is half-up, not RNE

The dump converts P with `add r38.0<1>:ud r37.0<1;1,0>:ud 0x8000:uw` followed
by a strided `:uw` move that keeps the high halves, i.e.
`(w + 0x8000) >>> 16`. This is round-half-up; `bf16RoundHalfUp` models it and
`bf16RoundHalfUp_ne_rne_tie` shows the tie case differs from the RNE model
of stages 260/265 (which stays as the correctly-rounded reference).

## Stage 280: high QK A bases

The prologue 16-register loads at PCs 125/132/139 (`r234`/`r218`/`r202`)
each feed two 8-row A bases: 234/242, 218/226 and 202/210
(`readA16_writeWindow16_sub` plus the six feed theorems). Together with the
Q-side A rows for bases 10/18, the QK A operands are covered except the
base-246 boundary, which shares the end of the 234 window.

## Stage 279: QK K-tile coverage

The QK K operands at bases 10/22/30 are each covered by one 8-register load:
`readB16_writeWindow8`, `load1034_feeds_B10`, `load1065_feeds_B30` and
`load1078_feeds_B22`. Together with the Q-side A rows, all B operands of the
first QK phase are covered.

## Stage 278: Q-side A-row feeds

The 4-register Q loads fill slices of the 8-row physical A tiles:
`load992_feeds_A10` fills rows 4-7 of A base 10, `load1010_feeds_A18` fills
rows 4-7 of A base 18, and `load1023_feeds_A18` fills rows 0-3.
`readA16_writeWindow_sub` is the generic sub-window bridge. Together with PC
1004 (rows 0-3 of A base 10), the A operands of the first QK atoms are
covered.

## Stage 277: concrete V dataflow

With the block2d fix, a nonzero V pattern (packed BF16 1.0) is loaded by PCs
1401/1402 and survives the 1403-1455 slice: `pv_vload_values` and
`pv_vload_survives` check all 128 lanes for both B bases (`r46`/`r54`) on
the actual dispatcher. Together with the physical B read, the V path to the
first PV DPAS is verified end to end on concrete data.

## Stage 276: block2d region semantics

Block2d instructions print `(1|M0)` (scalar exec, no mask), but the region
transfer covers the whole `rN:M` window. `TlaBlock2d.fixExec` expands the
no-mask exec size to the window lane count at parse time, so `writeWindow`
activates every region lane; real masks are left unchanged. This fixes a
model bug that made `(1|M0)` loads write only lane 0, and makes the physical
load bridges usable (`load1004_active`, `load1401_active`,
`load1402_active`, `load1543_active`).

## Stage 275: V-window persistence

`Intel/TlaFmhaWindow.lean` proves the V tile `r30..r61` is untouched between
the loads at PCs 1401/1402 and the first PV DPAS at PC 1456: a static check
over PCs 1403-1455 (`pv_vwindow_untouched`) and a semantic check that runs
that slice through the FMHA dispatcher on a concrete machine
(`pv_vwindow_persists`). This is the frame prerequisite for composing the
load -> DPAS dataflow.

## Stage 274: PV V-load coverage

The 16-register V loads at PC 1401 (`r46:16`) and PC 1402 (`r30:16`) each
feed two physical B bases: 46/54 and 30/38. `readB16_writeWindow_sub` proves
the sub-base bridge, and `load1401_feeds_B46`/`_B54`,
`load1402_feeds_B30`/`_B38` show the exact memory lanes. Together with the
Q-side A load at PC 1004, the physical A/B load coverage for the first PV
tile is in place.

## Stage 273: physical 8x8x16 BF16 layout

`Intel/TlaFmhaPhys.lean` follows the CUTE Xe DPAS traits
(`mma_traits_xe.hpp`): A is 8 registers (one row per register, VNNI-packed
K), B is 8 registers (one column per register, VNNI-packed K), and C is
`readTileC`. It proves the physical slab step/frame, read stability under C
writes, `physRun_fixed_acc`, window bridges (a 4-register load fills four A
rows; a 16-register load fills eight B columns) and the real PC 1004 A and
PC 1543 B load bridges. This is the layout used for the program-level
composition.

## Stage 272: hardware conformance breadth

The LSE runner passes Full / LSE / SP-combined at 256, 512 and 1024 (max abs
error `1.52588e-05` each), and at batch 2 and 2 Q/KV heads. The LSE example
rejects `--is_causal`, and the plain prefill reference still returns
`kErrorInternal`, so causal hardware conformance needs an independent host
reference. The matrix is in `Tools/conformance/sycl_tla_fmha.md`.

## Stage 271: measured MUFU samples

`Intel/MufuSamples.lean` records the 2^20-point lab-GPU sweep for the three
math instructions: `exp` max rel `1.984444714e-07`, `inv` max rel
`1.153888151e-07`, `log` max rel `7.661312768e-08` (absolute columns are
recorded too). The dumped microbenchmark contains `math.exp`, `math.inv` and
`math.log`, so these values instantiate `MufuModel.expErr`/`invErr`/`logErr`.
Source and results: `Tools/conformance/mufu_samples.md`.

## Stage 270: the FMHA prefill LSE dump

`Intel/Examples/RealFmhaLse.lean` imports the LSE prefill kernel (2581
instructions / 2694 statements, sha256 provenance). The parser extensions
cover predicated `math.exp`/`math.inv`/`math.log`, plain `store.ugm`, `join`
and predicated `goto`; `Intel/FmhaLseCoverage.lean` proves 2694/2694 decode,
zero unclassified, total classification and total execution, with 64 DPAS,
33 `exp`, 16 `log`, 17 `inv`, 16 `join` and 32 plain stores. A fresh hardware
run reports Full/LSE/SP all Passed with LSE max abs error `1.52588e-05`.

## Stage 269: PV load -> BF16 operand bridge

`Intel/TlaFmhaLoad.lean` lifts the GEMM load-window bridge to the packed-BF16
operand reads (`loadWindow_feeds_bf16ReadA`/`_bf16ReadB`) and works out the
actual V load at PC 1543: `bf16ReadB (flat p.1.regs) 46 k n` is the memory
lane the load wrote. This is the first concrete load -> DPAS dataflow step
for the FMHA phase; the remaining loads and the loop are still open.

## Stage 268: BF16 operand check

`endsWithBf` checks the `:bf` source suffix, and `parseFmhaDpas` now rejects
DPAS instructions whose A/B operands are not BF16. `fmhaPrefill_dpas_bf16`
proves that all 64 prefill DPAS operands are `:bf`, so the packed-BF16 slab
semantics applies to every atom.

## Stage 267: LSE model support

`Intel/TlaMath.lean` adds `math.log` to the MUFU model (`logFun`, `logRef`,
`logErr`, `log_bound`), and `Intel/TlaEpilogue.lean` adds
`lseOut = m + log(l)` with `lseOut_single`: a one-element row recovers the
logit when log inverts exp. The LSE kernel dump is still needed to verify the
8 `math.log` forms against the real assembly; this stage is model support
only.

## Stage 266: packed-BF16 DPAS atom semantics

`Intel/TlaFmhaDpasBase.lean` now executes each FMHA atom with
`fmhaBf16Slab`, the packed low-half BF16 slab (`bf16ReadA`/`bf16ReadB` plus
`dpasSlab`), instead of the raw-dword slab. This matches the `:bf` source
types in the dump and the GEMM BF16 path. The QK/PV chain statements use
`fmhaBf16Slab` and the packed-read stability lemmas
(`bf16ReadA_fmhaAtomStep_above`/`_below`, same for B). The DPAS-only scope
caveat from stage 264 still applies.

## Stage 265: RNE structural bound

`Intel/TlaBf16Rne.lean` adds `bf16RoundWord_trunc_or_succ` (rounding only
truncates the low 16 bits or adds one BF16 ulp) and
`bf16RoundWord_rounds_up` (the exact round-up condition: above half, or a tie
with an odd high half). These are the structural facts behind the half-ulp
error bound; the float-valued error bound itself is still open.

## Stage 264: verification-scope correction

The QK^T and PV slab-sum theorems are statements about **DPAS-only sub-runs**.
Static inspection of the dump shows the real schedule reloads the A/B source
registers between short DPAS groups (for example `load.ugm` into `r10`/`r14`
between the QK atoms), so the chain lemmas do not by themselves describe the
full program execution. This stage corrects the module docstrings, README,
proposal and HTML page to state that limitation and records the program-level
composition with the load schedule and loop as the main remaining asm-level
step. No theorem statements change.

## Stage 263: pipeline order

`Intel/TlaFmhaSchedule.lean` proves the phase order of the dump: all 32 QK^T
atoms have PC < 1272, the 33 `math.exp` forms lie in `1272..1412`, the 32 PV
atoms in `1456..1654`, and `math.inv` is the last math instruction at 1774.
This ties the decoded program to the QK^T -> softmax -> PV -> epilogue
pipeline.

## Stage 262: PV phase census

`Intel/TlaFmhaPvCensus.lean` covers all 16 PV accumulator groups: `pvAccs`
lists the 16 bases, `pvAccs_ok` checks two atoms and the chain source
conditions per group, `pvDpas_accs_mem` shows every PV atom belongs to a
group, and `pvGroup_sum_of_mem` gives the two-pass slab sum for any census
group. These are DPAS-only chain lemmas; the real schedule reloads A/B
between short groups, so program-level composition with the loads remains
open.

## Stage 261: total classification and execution

`Intel/TlaFmhaDpasBase.lean` splits the null-tolerant DPAS shape from the
dump list, and `Intel/TlaFmhaDispatch.lean` adds `classifyFmha` (FMHA DPAS
first, generic classes otherwise) and `tlaStepFmha?`; the dispatcher is now
parameterized over the classifier (`tlaStepWith`). `fmhaPrefill_classified`
proves that none of the 1965 statements is `.other`, and
`fmhaPrefill_step_total` proves that every one has a step. This closes the
execution-totality gap for the FMHA dump.

## Stage 260: RNE FP32 -> BF16 conversion

`Intel/TlaBf16Rne.lean` adds `bf16Round` (round-to-nearest-even on the high
16 bits) and `bf16RoundWord` for the packed high-half layout used by the PV
DPAS sources. It proves the packed result has zero low bits, rounding is
idempotent, already-packed BF16 words are unchanged, and checks the three RNE
boundaries: tie-to-even down (`0x3F808000 -> 0x3F80`), tie-to-even up
(`0x3F818000 -> 0x3F82`) and above half (`0x3F80C000 -> 0x3F81`).

## Stage 259: QK^T chain composition

`Intel/TlaFmhaQk.lean` proves the four QK^T accumulator chains. Each group
(`r42`, `r50`, `r58`, `r66`) has eight atoms whose A/B sources are entirely
above or below the group accumulator, so `fmhaAtomRun_fixed_acc` gives the
block as its initial value plus the ordered eight-slab sum
(`qk42_sum`, `qk50_sum`, `qk58_sum`, `qk66_sum`). These are DPAS-only chains:
the real schedule reloads A/B between short groups, so the program-level
composition with the loads remains open.

## Stage 258: verification summary and FMHA page

`Intel/FmhaSummary.lean` collects the headline facts into
`fmha_prefill_summary`: 1965/1965 decoded, 33 `exp` + 1 `inv`, 66 `sel`,
8 `sync.allwr` waits, 64 DPAS atoms (4 `null` + 60 aliased), the 32 + 32
phase split and the 2-atom PV group. The new `visualization/fmha.html` renders
the pipeline, the stage timeline, the verified claims and the open gaps: the
QK chain with accumulator-overlapping windows, RNE P→BF16, the LSE
`math.log` variant, per-op MUFU samples and the broken plain runner.

## Stage 257: PV chain and epilogue ratio

`Intel/TlaFmhaPv.lean` proves the fixed-accumulator chain theorem
(`fmhaAtomRun_fixed_acc`): when every atom in a chain writes the same
accumulator and its A/B sources sit entirely above or below that block, the
fold is the initial block plus the ordered slab sum. The 32 PV atoms satisfy
this (`pvDpas_sources_below`), and the first group `r74` is worked out
(`pv74_sum`, two atoms). `Intel/TlaEpilogue.lean` defines `onlineOut = acc/l`
and proves `onlineOut_twoPass`, the two-pass ratio at the running maximum.
The RNE P→BF16 conversion and the LSE `math.log` path remain for the
conformance stage.

## Stage 256: FMHA DPAS atoms

`Intel/TlaFmhaDpas.lean` decodes the 64 prefill DPAS atoms, whose second
accumulator is either `null` (4) or aliased to the first (60). `fmhaAtomStep`
accumulates once into `acc0`; the second accumulator is irrelevant
(`fmhaAtomStep_acc1_irrelevant`), and the step has its slab value
(`fmhaAtomStep_acc0`) and frame (`fmhaAtomStep_frame`). The atoms split into
32 QK^T atoms (`r42..r66`) and 32 PV atoms (`r74..r194`). The chained slab
sum over the phase is the next stage, where the register dataflow is
composed.

## Stage 255: causal mask

`Intel/TlaMask.lean` proves the causal contribution set: `causalKeep q k` is
`k ≤ q`, `mem_causalRow_iff` characterizes exactly the kept `(k, logit)`
pairs, the diagonal pair is kept and the first pair beyond it is dropped, and
`causalWeights_sum` shows that zeroing the dropped weights equals summing the
kept sublist.

## Stage 254: online softmax invariant

`Intel/TlaOnlineSoftmax.lean` proves the running-state invariant for the
flash-attention rescaling: `onlineStep` updates `(m, l, acc)` with
`alpha = exp(m_old - m_new)`, and `onlineFold_init_spec` shows that after any
prefix the state holds the two-pass sums `sum exp(x - m)` and
`sum exp(x - m) * v` at its running `m`. The rescaling uses the exponential
law `exp a * exp b = exp (a + b)` (`exp_sub_mul`, `sum_rescale_den/num`), a
separate contract from the MUFU error budget. The final division by `l` is
part of the epilogue stage.

## Stage 253: row softmax algebra

`Intel/TlaSoftmax.lean` proves the softmax algebra over `Rat`: `ratMax` and
`rowMax` are upper bounds of every row element (`rowMax_ge_mem`), `rowExp`
and `rowExpSum` build the exponentials and their sum, and `softmaxWeights`
normalises them. `softmaxWeights_sum_one` proves the weights sum to one when
the model's reciprocal reference is the rational inverse of the row sum;
length and empty-row laws are included. The word-level execution is bridged
in the phase stages (256-258), and the MUFU budget stays in `MufuModel.Spec`.

## Stage 252: `math.exp` and `math.inv`

`Intel/TlaMath.lean` decodes the 33 `math.exp` and one `math.inv` forms and
executes them through a `MufuModel`: bit-level functions plus a rational
contract (`expErr`/`invErr`, `exp_mono`, `inv_anti`). The contract is a
separate `MufuModel.Spec` predicate, so every theorem that consumes a budget
carries it in the statement. Decoding is now **1965/1965 (100%)**; the math
census is 33 `exp` and 1 `inv`, with worked examples at PC 1272 and PC 1774.
Hardware evidence is recorded in `Tools/conformance/sycl_tla_fmha.md`: LSE
vs a host reference max abs error `1.5e-05`, full output Passed; per-op MUFU
samples remain TODO.

## Stage 251: `sync.allwr` waits

`Intel/TlaSyncAllwr.lean` decodes the eight `sync.allwr ($a,$b,...)` forms,
records their scoreboard sets (`fmhaPrefill_syncAllwr_waits`), proves every
set is nonempty, and that membership implies the wait predicate
(`waitsOn_of_mem`). The dispatcher gains a `.syncAllwr` class whose step is
the identity (`tlaStep?_syncAllwr`) and leaves memory untouched
(`tlaStep?_syncAllwr_mem`), so every prior store stays visible across the
wait. FMHA prefill coverage rises from 1923/1965 to **1931/1965 (98.3%)**;
the remaining 34 are `math.exp` 33 and `math.inv`.

## Stage 250: plain `cmp`, `not` and the `bfn` mux

The three remaining scalar singletons now decode and execute. The plain
`cmp` at PC 1169 writes `f3.1` from `r4.0 < r2.6` (`plainCmp`,
`plainCmp_holds`, `plainCmp_step`); `(W) not` is a unary ALU op
(`tlaAluStateStep?_not`); and `bfn.(s0&s1|~s0&s2)` is a bit mux, added as
`TlaBfnOp.mux` with `TlaBfn.value_mux` and the `(W)`-predicated parser form.
FMHA prefill coverage rises from 1920/1965 to **1923/1965 (97.9%)**; the
remaining 42 are `math.exp` 33, `sync.allwr` 8 and `math.inv`.

## Stage 249: the select instruction

`Intel/TlaSel.lean` decodes the three `sel` spellings in the FMHA prefill
dump (`sel`, `(W) sel` and `(P) sel`), including accumulator-bank sources
(`accN.M`) that the plain `TlaSrc` parser would read as `r0`. `TlaSel.value`
implements flag select, `TlaSel.step` writes GRF, `acc`, `a`, `cr` and `flag`
destinations, and `tlaSelStep_true`/`_false`/`_frame` give the select laws
and the GRF frame. The dispatcher gains a `.sel` class (`tlaStep?_sel`) and
`decodedAll` accepts `sel`, so FMHA prefill coverage rises from 1854/1965 to
**1920/1965 (97.7%)**; the remaining 45 are `math.exp` 33, `sync.allwr` 8 and
four singletons. Worked examples: the `(W) sel` at PC 487, the `(f3.1) sel`
at PC 1170 and a plain `sel` at PC 1171; 66 `sel` statements in total.

## Stage 248: negated sources and `.v` immediates

`parseTlaSrc`, the ALU source parser and the bfn source parser accept
`-rN.M<...>` as a new `TlaSrc.negReg` (read as two's-complement negation) and
the `<v;w>` shorthand without hstride; `parseWidth` accepts the `.v`
immediate suffix. FMHA prefill coverage rises from 1813/1965 to **1854/1965**;
the remaining 111 are `sel` 66, `math.exp` 33, `sync.allwr` 8 and four
singletons (`cmp`, `not`, `bfn ~s0`, `math.inv`). Worked examples: the
negated `mad` at PC 1269 and the `.v` mov at PC 1165.

## Stage 247: FMHA prefill dump coverage

`Intel/Examples/RealFmhaPrefill.lean` imports the real SYCL-TLA FMHA prefill
kernel (1946 instructions, 1965 statements, sha256 provenance, generated by
`Tools/parse_igc.py`, which now emits the deep-list `maxRecDepth` option).
`Intel/FmhaPrefillCoverage.lean` proves the coverage census: 1813 statements
decode with the merged stack and 152 do not (`sel` 66, negated-source `mad`
40, `math.exp` 33, `sync.allwr` 8, and five singletons); the 64 DPAS
instructions have 4 `null` and 60 first-accumulator-aliased second
accumulators. This corrects the proposal's initial "all null" claim. Stage 248
raises the coverage to 1854/1965.

## Stage 246: FMHA prefill gap analysis and proposal

`Intel/FMHA_PREFILL_PROPOSAL.md` scopes the next kernel family: the SYCL-TLA
FMHA prefill (`XeFMHAFwdKernel`, BF16, head dim 128). The measured decoder
gap on the prefill dump is 152 of 1965 statements (7.7%): `sel` 66, negated
`mad` sources 40, `math.exp` 33, `sync.allwr` 8 and five singletons. The
proposal lists the semantic gaps (softmax, online rescaling, causal mask,
P→BF16, epilogue/LSE, DPAS `null`/`Atomic`) and a twelve-stage plan
(247-258) with acceptance criteria and risks. No Lean declarations change.

## Stage 244: verification visualization

`visualization/verification.html` is a self-contained page that renders the
SYCL-TLA verification stack: the pipeline from the imported assembly to the
bit-exact hardware runs, the stage timeline 199-243 with PR links, the
headline verified claims and the trusted base. It has no external resources.
No Lean declarations change.

## Stage 243: one kernel entry for the whole conformance matrix

Re-dumping each problem size in the conformance matrix produces the same
kernel entry with the imported sha256 (`698d4a30...73c12`), so the
`RealTlaGemm` program is the kernel behind all four bit-exact hardware runs;
the sizes differ only in launch geometry and loop bounds. Recorded in
`Tools/conformance/sycl_tla_gemm.md`; no Lean declarations change.

## Stage 242: remaining-work review pass

`Intel/REVIEW_63.md` credits the SYCL-TLA stages in the remaining-work list:
the flat-view A/B bridges and hardware validation for the FMHA bullet, the
FP32 quantum and rounding accumulator for numerics, the TLA aliasing laws for
caches, and a new SYCL-TLA status bullet (decoded and classified statements,
both accumulator stores, hardware runs and the dump re-check). No Lean
declarations change.

## Stage 241: the second accumulator block's output store

The mainloop's four accumulator stores write only `r21..r28`; the second
accumulator block `r13..r20` leaves through the epilogue's plain
`store_block2d.ugm.d32.a64 [r4:1], r13:8` at PC 2116. `Intel/TlaAcc1Store.lean`
proves the `r13:8` window-store bridge (`store13_readTileC`) and composes it
with `mainloopDpasRun_acc1_sum`: the stored element is the initial `r13` tile
element plus the ordered 32-slab sum (`store2116_dpas_sum`). This corrects the
stage-212 note, which had claimed the block was not stored.

## Stage 240: jump predicate evaluation

`Intel/TlaJmpCond.lean` parses jump predicates (`(W)`, `(W&fN.M)`,
`(W&~fN.M)`) and evaluates them on the flag state. The mainloop exit jump
`(W&~f3.1)` at PC 1401 is taken exactly when the incremented counter has
reached the bound (`exitJmp_taken_iff`, via `loopCmp_exit_iff`); the back-edge
at PC 1404 is unconditional, and the early guard at PC 991 tests `f0.0`.

## Stage 239: refined instruction classification

`Intel/TlaKindRefined.lean` gives a classifier with one constructor per
dispatcher class, including `cmp`, `bfn`, `send` and `sync.allrd`. The three
regions re-census with no `other` left: the block is 32 DPAS, 152 mov, 10 ALU,
137 block2d, 2 cmp, 2 bfn, 1 send, 102 `sync.nop`, 1 `sync.bar`, 2 jumps and
4 labels; the prologue and epilogue are classified likewise, and
`kindR_no_other` proves that every one of the 2252 statements is classified.

## Stage 238: DPAS accumulator with FP32-quantum rounding

`Intel/DpasF32Acc.lean` rounds every partial sum to the FP32 quantum of its
own magnitude. When the initial accumulator plus the sum of the absolute
products stays below `2 ^ 24`, every partial sum is on the unit grid and the
accumulator equals the exact integer slab sum (`dpasAccF32_eq_slab`); above
that bound rounding changes the result (`2 ^ 24 + 3` becomes `2 ^ 24 + 4`).
All three theorems are axiom-clean.

## Stage 237: FP32 exponent-relative rounding

`Intel/Fp32Rounding.lean` models the accumulator's FP32 rounding quantum
`f32Quantum x = 2 ^ (log2 x - 23)` (quantum one below `2 ^ 24`) and the
induced `f32Round`. Below `2 ^ 24` rounding is exact for positive and
negative values, while at `2 ^ 24` the quantum is two and `2 ^ 24 + 3`
ties-to-even rounds to `2 ^ 24 + 4`. All six theorems are axiom-clean.

## Stage 236: rounding-aware DPAS accumulation

`Intel/DpasRounding.lean` adds a rounding-aware accumulator: each step rounds
`C + A*B` to a quantum with ties-to-even. On the unit grid the accumulator
equals the exact integer slab sum (`dpasAccR_one`); on a quantum-2 grid a tie
rounds `3` to `4`, away from the exact sum (`dpasAccR_quantum2_tie`). This is
the scalar rounding model an FP32 accumulator would use; it is not yet wired
to the Word slab. All four theorems are axiom-clean.

## Stage 235: SYCL-TLA conformance matrix

`Tools/conformance/sycl_tla_gemm.md` now records four bit-exact hardware runs
of the same binary: `256x256x32` (the imported dispatch), `256x256x64`,
`512x256x32` and `128x128x64` all report `Disposition: Passed` against the
CUTLASS device reference. No Lean declarations change.

## Stage 234: the DPAS slab as an exact integer dot product

`Intel/DpasNumeric.lean` proves that below `2 ^ 32` the Word-valued slab is
exactly the natural-number dot product: `dpasSlab_toNat` and its BF16
instantiation `tlaSlabBf16_toNat` (including the initial accumulator). The
all-ones slab evaluates to `262144` on the `2 ^ -7` grid. This is the
no-wraparound regime of the algebraic model; FP32 rounding of the products is
not modelled. All three theorems are axiom-clean.

## Stage 233: trap halting semantics

`Intel/FpTrapHalt.lean` gives trap delivery its architectural effect: a
trapping operation halts the machine, records the trap and does not write its
destination; an untrapped operation writes the wrapped sum and keeps running;
halting is absorbing for writes (`halted_write`). The concrete overflow
pattern is carried through: a trap with the overflow mask and the unchanged
destination, the sum without a mask. All five theorems are axiom-clean.

## Stage 232: assembly provenance re-check

Re-dumping the assembly of the binary that passed the hardware verification
reproduces the imported sha256 exactly:
`OCL_asm3007175a26f3a66d_1_simd16_entry_0001.asm` hashes to
`698d4a3001744180b3f687f4efdf43dc54aa3e0fcdc4b2b60a9c47557e373c12`, the value
recorded in `Intel/Examples/RealTlaGemm.lean`. The formalized 2252-statement
program is therefore byte-identical to a fresh dump of the binary whose
256x256 output passed the bit-exact reference comparison. Recorded in
`Tools/conformance/sycl_tla_gemm.md`; no Lean declarations change.

## Stage 231: SYCL-TLA GEMM hardware conformance

`Tools/conformance/sycl_tla_gemm.md` records a hardware run of the unmodified
SYCL-TLA `00_<platform>_gemm` example whose assembly is the `RealTlaGemm` input. With
oneAPI 2026.1 on the lab GPU and `--verify=1`, the kernel's 256x256 output is
bit-equal to the CUTLASS device reference GEMM (`Disposition: Passed`,
0.042 TFlop/s). The slab model is algebraic, so this validates the hardware
kernel against a same-device reference rather than comparing hardware numbers
to Lean slab values. No Lean declarations change in this stage.

## Stage 230: trap delivery and exception masks

`Intel/FpTrapDelivery.lean` adds exception masks and trap delivery: a trap is
raised exactly when a masked exception bit is set, carrying the raised flags,
and an empty mask never traps. The concrete overflow case is worked out: max
normal plus max normal raises overflow and inexact, traps under an
overflow-only mask and under an inexact-only mask, and does not trap under an
empty mask; `1.0 + 1.0` raises nothing and never traps. All ten theorems are
axiom-clean.

## Stage 229: FTZ and DAZ

`Intel/Fp16FtzDaz.lean` adds the two hardware flush modes: DAZ maps a
subnormal input word to the signed zero before decoding, and FTZ flushes a
finite value below the smallest normal (`1024` units of `2 ^ -24`) to the
signed zero. Both are idempotent and are identities on zeros, normals and the
non-finite words; `decodeFull_daz` relates the word and value views. All 20
theorems are axiom-clean.

## Stage 228: barrier placement

`Intel/TlaBarrier.lean` proves that no predicated block2d operation of the
block follows the `sync.bar` at PC 1396 (the last one is the store at PC
1395), fixes the accumulator-store and barrier PCs, and instantiates the SLM
barrier model (stage 139) at the accumulator store address `0xF900`: with the
barrier the consumer sees the stored tile, without it the stale value. This is
the schedule fact behind "the accumulator stores are visible to the next
iteration".

## Stage 227: aliasing laws

`Intel/TlaAliasing.lean` records the alias behaviour of the TLA memory and
windows: tile addresses alias exactly when the words are equal
(`tileAddr_eq_of_toNat_eq`), a second store to the same tile replaces the first
(`storeTile_storeTile_same`), stores to different tiles commute
(`storeTile_storeTile_other`), and when two windows overlap on a physical
element the later active write wins while an inactive write leaves the earlier
value or the frame intact (`writeWindow_writeWindow_share`,
`writeWindow_writeWindow_share_inactive`).

## Stage 226: mainloop loads feed the DPAS operands

`Intel/TlaOperandLoad.lean` composes the five plain mainloop loads (PCs 979,
983, 986, 987, 990) with the operand-window bridge: after the load,
`readTileB (flat ·) base 0 k n` (and `readTileA · 30 m k`) is exactly the
memory lane the load wrote, for the `r64`/`r80`/`r96`/`r112` B windows and the
`r30` A window under the flat register view.

## Stage 225: trusted-base consolidation

`Intel/REVIEW_63.md` now lists the SYCL-TLA modelling assumptions (tile
memory, register windows, DPAS tile layouts, `mach`/`macl` signedness, the
`sync` no-op against the separate SLM barrier model, conditional `cmp`,
`bfn`/`send`) and a verified-claims map from the headline theorems to the
modules. No Lean declarations change in this stage.

## Stage 224: 64-bit multiply high/low

`tlaAluFun` and `tlaAluStep?` now execute `mach`/`macl` as the high and low
32 bits of the unsigned 64-bit product of the two sources. This covers the 14
`mach`/`macl` forms used in the prologue and epilogue address computations
(the ALU executed subset grows from 54 to 68 forms), and removes the last
residue of the unified dispatcher: every one of the 2252 statements now has a
dispatcher step.

## Stage 223: unified instruction dispatcher

`Intel/TlaDispatch.lean` classifies every decoded instruction into one of the
modelled classes and executes it over `TlaFullMachine` (scalar state, tile
memory, binding table and message log). Each class has a projection theorem
(`tlaStep?_dpas` through `tlaStep?_label`), `realTlaGemm_classified` proves
every statement is classified, and `realTlaGemm_classify_residue` shows that
the only instructions without an execution are the 14 `mach`/`macl` forms.

## Stage 222: gated conditional comparisons

`TlaCmp.step` now consults the recorded condition: a conditional comparison
(`(W&fN.M)`) leaves the state unchanged when the guard flag is clear and
writes its result only when the guard is set. `Intel/TlaCmpGate.lean` proves
the PC-1408 instance (`f0.0` guard, result `r1.11 == 0`), that every
conditional comparison has a guard (`realTlaGemmCmp_conditional_flags`), and
that the loop comparison stays unconditional (`loopCmp_unconditional`).

## Stage 221: bit-field and message execution

`Intel/TlaBfnExec.lean` gives the `bfn` forms their execution semantics:
`TlaBfn.step` writes `(s0 &&& s1) ||| s2` or `s0 ||| s1 ||| s2` into the
masked destination and frames other registers (the PC-72 instance is proved).
The `send.gtwy` forms are modelled as an append-only message log: the final
send at PC 2246 is the EOT marker, and the two sends have `eot` values
`[false, true]`.

## Stage 220: bit-field and message forms; full coverage

`Intel/TlaBfnSend.lean` decodes the last six unmodeled statements: four `bfn`
bit-field forms (`(s0 &&& s1) ||| s2` and `s0 ||| s1 ||| s2`) and two
`send.gtwy` messages, the last carrying `EOT`. `realTlaGemm_decoded_all`
proves that every one of the 2252 statements in the dump is decoded by at
least one of the formal parsers.

## Stage 219: conditional comparisons

`Intel/TlaCmpCond.lean` records the predicate text of every comparison in the
new `TlaCmp.cond` field: 8 of the 28 forms are conditional (`(W&f0.0) cmp`,
`(W&f1.1) cmp`, `(W&f0.1) cmp`, `(W&f3.0) cmp`, `(W&f2.0) cmp`,
`(W&f2.1) cmp`, `(W&f1.0) cmp`). The flag write is not yet gated on `cond`;
the loop comparison uses the unconditional `(W) cmp`, so the loop proofs are
unaffected.

## Stage 218: plain instruction forms

`Intel/TlaPlain.lean` decodes the unpredicated forms that dominate the
prologue and epilogue: 531 plain `mov` forms, 288 plain ALU forms (`and` 6,
`add` 4, `mul` 128, `mad` 128, `or` 16, `shl` 3, `shr` 3) and 32 plain
`store_block2d.ugm.*` stores into the same `TlaMov`, `TlaAlu` and
`TlaBlock2d` structures, so the existing semantics apply unchanged. Worked
examples cover the first plain move (PC 48), a plain multiply (PC 1622, with
its ALU value) and a plain block2d store (PC 1646).

## Stage 217: prologue and epilogue census

`Intel/TlaRegions.lean` records the two regions outside the verified mainloop.
The prologue `[0, 959)` has 959 statements (49 moves, 46 ALU, 193 + 4
block2d, 84 `sync.nop`, 6 jumps, 9 labels, 568 other) and the epilogue
`[1404, 2252)` has 848 (176 moves, 55 ALU, 70 + 16 block2d, 57 `sync.nop`,
50 jumps, 74 labels, 350 other); neither contains DPAS. Together with the
445-instruction block they account for all 2252 statements.

## Stage 216: A/B operand windows

`Intel/TlaOperandWindow.lean` introduces the flat register view
`flat rf r e = rf (r + e/8) (e%8)` and proves that the plain mainloop loads
fill the DPAS operands: a load into `r(base):16` writes lane
`n*8 + (k/8)*8 + k%8`, exactly `readTileB (flat ·) base 0 k n`, and a load
into `r(base):31` writes lane `k*8 + m`, exactly `readTileA · base m k`. The
A read is unchanged by the flat view because its element index is below eight.
This is the physical tile-packing bridge left open by the DPAS model's
16-element logical columns.

## Stage 215: full mainloop loop

`Intel/TlaMainloopLoopFull.lean` iterates `mainloopIterationFull` over the
whole loop, carrying the tile memory. `mainloopLoopFull_continue` proves that
`n` continuing iterations advance both counters by `n` and keep `r1.15`, and
`mainloopLoopFull_exit` gives the exit state after `n` continues and a failing
test -- the same trajectory as the DPAS+tail loop.

## Stage 214: full mainloop iteration

`Intel/TlaMainloopFull.lean` composes the load/store phase, the DPAS phase and
the loop tail into `mainloopIterationFull`. `mainloopIterationFull_continue`
and `mainloopIterationFull_exit` give the two outcomes with the counters
advanced, and the `_initial` variants state the exit test on the pre-load
counters using the load-phase frame.

## Stage 213: mainloop load/store phase

`Intel/TlaLoadPhase.lean` executes the block's 137 block2d instructions in
program order over the window semantics (`blockLoadPhase`), with the six
`null:0` operands as no-ops. The phase always succeeds, and it preserves every
register element at index 8 or above -- in particular the loop counters
`r1.11`, `r1.14` and the bound `r1.15` -- because a window spans only elements
0..7. This is the frame needed to insert the load/store phase into the loop
iteration.

## Stage 212: stored accumulator is the DPAS sum

`Intel/TlaAccumulatorStore.lean` composes the window store bridge with
`mainloopDpasRun_acc0_sum`: the value written by the `r21:4` and `r25:4`
stores (PCs 1394 and 1395) to memory lane `row*8+col` is the initial C
element plus the ordered sum of the 32 DPAS slabs, for all eight rows of the
`r21..r28` block. The second accumulator block `r13..r20` leaves through the
epilogue's plain `store_block2d` at `r13:8` (stage 241).

## Stage 211: accumulator window bridge

`Intel/TlaAccumulator.lean` connects the C-window loads and stores to the DPAS
tile model. Loading `r21:4` and `r25:4` writes `readTileC` rows 0--3 and 4--7
of the `r21..r28` block, and storing them writes the same elements back
(`load21_readTileC`, `store21_readTileC`, `load25_readTileC`,
`store25_readTileC`); `readTileC_25_eq_21` shows both windows read the same C
block. This connects the accumulator loads at PCs 1385/1387 and the stores at
PCs 1394/1395 to the tile semantics.

## Stage 210: block2d register windows

`Intel/TlaWindow.lean` parses the `rN:M` data regions and defines the lane
mapping `i ↦ (N + i/8, i%8)` over `M` consecutive eight-dword registers. The
block2d load/store steps are restated over windows (`tlaBlock2dLoadW?`,
`tlaBlock2dStoreW?`) with the same memory/register frame and round-trip laws.
The accumulator stores at PCs 1394 and 1395 use `r21:4` and `r25:4`, and
`window21_covers` / `window25_covers` show that the two windows cover all 64
elements of the `r21..r28` C block.

## Stage 209: loop structure and mainloop iteration

`Intel/TlaLoopStructure.lean` records the loop skeleton: the exit jump at
PC 1401 targets `_0_118` at PC 1405, the block starts at the `_0_119` label at
PC 959, and the back-edge is exactly `959 + 445 = 1404`. `mainloopLoop`
iterates `mainloopIteration`; `mainloopLoop_continue` and `mainloopLoop_exit`
lift the tail-iteration theorems to the full iteration, using the DPAS frame
that keeps `r1.15` fixed.

## Stage 208: mainloop iteration

`Intel/TlaMainloopIterate.lean` composes the DPAS phase and the loop tail into
`mainloopIteration`. The DPAS phase only writes the accumulator blocks
`r13..r28`, so `mainloopDpasRun_frame` shows that the scalar counters and the
bound in register 1 are untouched. `mainloopIteration_continue` and
`mainloopIteration_exit` give the two outcomes of one iteration with the
counters advanced.

## Stage 207: loop iteration

`Intel/TlaLoopIterate.lean` iterates the tail. `wordAddN w n` is the `n`-fold
successor of a word, and `tlaTailLoop n` runs `n` tail steps.
`tlaTailLoop_continue` proves that when the first `n` exit tests succeed both
counters advance by `n` and the bound register is unchanged;
`tlaTailLoop_exit` proves that `n` continuing passes followed by a failing
test end the loop with `r1.11` advanced by `n+1` and `r1.14` by `n`.

## Stage 206: loop tail

`Intel/TlaLoopTail.lean` composes the measured tail instructions into
`tlaTailStep`. `tlaTail_continue` covers the continuing pass: both counters
increment and the `acc`, `addr` and `cr` banks are preserved. `tlaTail_exit`
covers the exiting pass: only `r1.11` increments. This is the transition
relation for the mainloop iteration and back-edge.

## Stage 205: loop-exit comparison

`Intel/TlaCmp.lean` decodes the 28 predicated `cmp` forms (`eq`, `ne`, `lt`,
`gt`, 8 of them with an extra predicate flag) and gives them a flag-writing
semantics. The mainloop exit comparison at
PC 1400 (`cmp (lt)f3.1, null, r1.11, r1.15`) decodes to `loopCmp`:
`loopCmp_step_flags` evaluates `f3.1` to `r1.11 < r1.15`,
`loopCmp_exit_iff` shows the flag is clear exactly when the counter has
reached the bound, and `blockExitJmp` records the predicated jump at PC 1401
that consumes it.

## Stage 204: loop-tail counters

`Intel/TlaLoopCounter.lean` decodes the two loop-tail increments at PCs 1397
and 1403 (`add r1.11, r1.11, 1:w` and `add r1.14, r1.14, 1:w`) and proves their
values: `tlaLoopCounterStep` adds one to both counters and leaves every other
register element and the `acc`, `addr`, `cr` and `flags` banks unchanged. This
is the loop-carried counter update for one iteration.

## Stage 203: mainloop schedule

`Intel/TlaSchedule.lean` classifies all 445 mainloop instructions into ten
kinds: 152 moves, 8 predicated ALU ops, 130 predicated block2d ops, 7 plain
block2d loads, 32 DPAS, 102 `sync.nop`, 1 `sync.bar`, 2 jumps, 4 labels and 7
other scalar forms. The single barrier is at PC 1396 and every DPAS precedes
it; the in-block jumps are at PCs 991 and 1401, and the unique back-edge is
the jump at PC 1404 (immediately after the block) targeting PC 959.

## Stage 202: mainloop DPAS phase

`Intel/TlaMainloopDpas.lean` extracts the 32 DPAS instructions of the mainloop
block with their program counters, proves the sequence is exactly
`realTlaGemmDpas`, and instantiates the 32-step slab sum on the mainloop phase
(`mainloopDpasRun_acc0_sum`, `mainloopDpasRun_acc1_sum`). `mainloopDpasRun` is
the loop-carried accumulator update that the remaining mainloop instructions
have to preserve.

## Stage 201: mainloop operand-window loads

`Intel/TlaBlock2dPlain.lean` decodes the 27 unprefixed `load_block2d.ugm.*`
forms (7 of them in the mainloop block) into the same `TlaBlock2d` structure
and proves all their addresses parse. The block loads `r64:16`, `r80:16`,
`r96:16`, `r112:16` and `r30:31`; `dpasB_window_cover` and
`dpasA_window_cover` show that these windows cover all eight B bases
`64, 72, ..., 120` and all eight A bases `30, 34, ..., 58` used by the 32 DPAS
instructions.

## Stage 200: block2d address semantics

`Intel/TlaBlock2dExec.lean` turns the parsed address operands into effective
addresses and gives the 393 block2d instructions a tile-memory load/store
semantics. The dump splits into 384 `ss` operands, 4 `bti` operands and 5 flat
operands, and every instruction computes an effective address. `TlaAddr` now
records the sign of the `+offset`/`-offset` forms. A load writes the memory
tile through `writeTlaMasked` and leaves memory unchanged; a store writes the
active destination elements and leaves the registers unchanged. An active
store followed by a load returns the stored register value, and a load followed
by a store is a memory no-op when the destination does not contain the address
base register.

## Stage 199: block2d address operands

`Intel/TlaAddr.lean` parses the `ss[a0.2][r2:1-0x...]`, `bti[255][r127:1]`
and flat `[r4:1]` address forms into a `TlaAddr` structure. The parser is
proved on all three examples, and `realTlaGemmBlock2d_addr_parse` shows that
all 393 block2d address operands parse.

## Stage 198: mainloop block census

`Intel/TlaBlockCensus.lean` counts the decoded mainloop block `[959, 1404)`:
445 instructions total, 130 block2d loads/stores, 103 sync forms, 32 DPAS and
2 jumps. This is the composition inventory for the mainloop reconstruction.

## Stage 197: mainloop bounds

`Intel/TlaMainloop.lean` records the decoded mainloop skeleton. The 32 DPAS
instructions lie at PCs 1018--1393, inside the single back-edge block whose
target label `_0_119` is at PC 959 and whose jump is at PC 1404.
`dpasPcs_in_block` proves every DPAS is inside `[959, 1404)`.

## Stage 196: control-flow targets

`Intel/TlaCfg.lean` provides `tlaLabelPc` for the decoded program and proves
that the 58 predicated jumps all target one of the 87 decoded labels.
`realTlaGemmJmps_first_target` resolves the first jump to PC 27. This is the
control-flow sanity check needed before reconstructing the mainloop.

## Stage 195: control and scoreboard forms

`Intel/TlaControlDecode.lean` decodes the predicated `jmpi` labels and the
`sync.nop`/`sync.allrd`/`sync.bar` scoreboard forms. The census proves 58
jumps and 284 syncs (243 `sync.nop`, 40 `sync.allrd`, 1 `sync.bar`), with
worked parse examples. This is the control-flow inventory for reconstructing
the mainloop.

## Stage 194: block2d memory forms

`Intel/TlaBlock2d.lean` decodes the predicated `load.ugm.*` and `store.ugm.*`
instructions into execution control, data-register and `ss[...]` address
operands. The census proves 393 forms: 214 loads and 179 stores. The address
expression is kept as text; splitting `ss[a0.2][r2:1-0x...]` is the next step.

## Stage 193: multi-bank ALU state

`Intel/TlaAluState.lean` adds a `TlaState` with the `regs`, `acc`, `addr`,
`cr` and `flags` banks and executes the modelled ALU operations on all of
them. `writeBank_same`/`writeBank_other` are the bank-write laws, and the
worked examples are `mul acc0, r1.13, r1.20`,
`shr a0.2, r1.9, 4` and `or cr0, cr0, 0x400004C0`. This covers the decoded
`acc`/`a`/`cr` destination classes; `mach`/`macl` remain unmodelled.

## Stage 192: more register-destination ALU ops

`Intel/TlaAluExec.lean` now also executes the register-destination `mul`, `or`,
`shl`, `shr` and `asr` forms, with written-form lemmas for each.
`tlaAluStep?_mach_none` records that the multiply-high forms remain
unmodelled. The executed subset covers 68 of the 109 ALU instructions
(`tlaAlu_modeled_count`, stated on a dummy register file because `isSome` is
independent of the register contents).

## Stage 191: all ALU destinations

`Intel/TlaAlu.lean` now parses all 109 ALU instructions, including the
`acc0`/`a0`/`cr0`/`f3` destination classes. `Intel/TlaAluCensus.lean` proves
the class split: 68 `r`, 14 `acc`, 25 `addr`, 1 `cr`, 1 `flag`. Execution
(`tlaAluStep?`) still models the 68 `r`-destination forms; the other classes
are decoded but return `none` from the executor.

## Stage 190: ALU parsed/rejected census

`Intel/TlaAluCensus.lean` records the exact split between the
register-destination ALU forms and the rest of the dump. 68 instructions
parse: 4 `and`, 31 `add`, 17 `shl`, 1 `asr`, 1 `mad`, 4 `mach` and 10 `macl`.
The raw dump has 14 `mul`, 25 `shr` and 1 `or` forms with non-`r` destinations
(`acc0`, `a0`, `cr0`), plus one non-`r` `and`. Those 41 forms are the precise
next parser extension.

## Stage 189: executing the prologue ALU

`Intel/TlaAluExec.lean` executes the register-destination `and`/`add`/`mad`
subset on the logical register file. `tlaAluStep?_and/_add/_mad` give the
written form, `writeTlaMasked_self_active` gives an active destination
element, and the three prologue effects are proved:
`r127.2 = r0.0 & 0xFFFFFFC0`, `r127.2 = r127.2 + 0x280`, and
`r127.0 = r127.2 * r127.0 + 0x40`. Other ALU operations remain unmodelled
(`none`).

## Stage 188: decoding the predicated ALU forms

`Intel/TlaAlu.lean` gives the register-destination predicated ALU forms a
structured representation: operation (`and`/`add`/`mul`/`shr`/`shl`/`or`/
`asr`/`mad`/`mach`/`macl`), execution control, destination, two sources and an
optional third `mad` source. `parseTlaSrcAlu` handles the `<v;h>` shorthand.
The census proves 4 `and`, 31 `add` and 1 `mad` forms with `r` destinations,
and the prologue `and`/`add`/`mad` examples are worked out. Non-`r`
destinations (`acc0`, `a0`, `cr0`) remain outside this parser.

## Stage 187: sequencing moves and the entry effect

`Intel/TlaMovRun.lean` sequences decoded moves on the register file.
`tlaMovRun_frame` proves a run that avoids a register leaves it unchanged, and
`prologue_id_effect` composes the first two GEMM instructions: `r127` is zeroed
for 16 elements, `r2` receives `r1` for 8 elements, and every other register is
framed.

## Stage 186: executing the predicated moves

`Intel/TlaMovExec.lean` executes a decoded move on the register file.
`writeTlaMasked` writes the active destination elements (unit and stride-two
regions), `readTlaSrc` reads a GRF region or embeds a signed immediate, and
`null` is a no-op. `tlaMovStep_frame` shows only the destination register
changes. The prologue move is proved to zero `r127` for 16 elements, and the
id move to copy `r1` into `r2` for 8 elements.

## Stage 185: decoding the predicated moves

`Intel/TlaMovDecode.lean` gives the 377 `(W) mov` statements a structured
form: `(N|M0)` execution control, `rN.M<...>` destination, and a GRF or signed
immediate source. `parseTlaExec`, `parseTlaDst`, `parseTlaSrc` handle the
`r`-syntax, `null`, positive/negative immediates and the `ud`/`uw`/`f`/`hf`
width suffixes. `realTlaGemmMovs_length` proves all 377 moves parse, and the
prologue and id-move examples are worked out.

## Stage 184: the DPAS chain over BF16 values

`Intel/TlaDpasBf16.lean` gives the BF16 numeric instantiation of the DPAS
chain. `tlaBf16Step` writes both accumulator blocks with
`tlaBf16Slab`, which reads the packed source halves through `bf16Word`.
`tlaBf16Run_acc0_sum` and `_acc1_sum` prove both accumulators are the initial
block plus the ordered 32-slab sum, and `realTlaGemmDpas_bf16_sum` specializes
to the real instruction list. Source reads above the accumulator blocks are
framed by `bf16ReadA_writeTileC`/`bf16ReadB_writeTileC`.

## Stage 183: census of the predicated forms

`Intel/TlaPredCensus.lean` inventories the SYCL-TLA GEMM's 968
predicate-prefixed statements. `predOpcodes` collects their exact opcode
spellings, `predOpcodes_length` and `predOpcodes_mov_count` prove the 968 total
and 377 moves, and `predOpcodes_all_known` proves every opcode is in the
45-entry documented list (predicated moves, loads/stores, integer ALU,
`cmp`/`jmpi` predication variants, `send.gtwy`, `sync.bar`). This scopes the
next semantics stages to a finite instruction list.

## Stage 182: the second accumulator

`Intel/TlaDpasSum.lean` now also proves the `r13` half of the chain.
`tlaDpasRunSeq_acc1_sum`, `tlaDpasRun_acc1_sum` and
`realTlaGemmDpas_acc1_sum` show the second accumulator is the initial block
plus the same ordered 32-slab sum. Together with stage 181 this covers both
FP32 accumulator blocks of the real SYCL-TLA GEMM.

## Stage 181: the full 32-step DPAS sum

`Intel/TlaDpasSum.lean` proves the whole SYCL-TLA DPAS chain with a first-order
`List.sum` accumulator. `tlaDpasRunSeq_acc0_sum` and `tlaDpasRun_acc0_sum`
state that the first accumulator block is the initial block plus the ordered
sum of the 32 slabs, each read from the initial register file.
`realTlaGemmDpas_acc0_sum` specializes this to the real instruction list.
The key side conditions are the `r21/r13` accumulator bases and the `r29`
source lower bound, both proved by census. The same argument applies to
`r13`; the second-accumulator corollary is the next small step.

## Stage 180: packed BF16 register halves

`Intel/Bf16Pack.lean` adds the bit-level packing view of a DPAS source
register: `bf16Lo`/`bf16Hi` extract the two BF16 halves, `bf16Pair` packs
them, and `bf16Lo_pair`, `bf16Hi_pair` and `bf16Pair_lo_hi` prove the two views
are inverse. `tlaSlabBf16Packed` reads a slab directly from packed 32-bit
words, with a packed `1.0 * 1.0` example over depth 16.

## Stage 179: BF16 values in the DPAS slab

`Intel/Bf16Dpas.lean` embeds a decoded BF16 value into the `Word` model via
`Fixed.signed` on the `2^-7` grid and defines `tlaSlabBf16`, the BF16
instantiation of the DPAS slab. Exact examples check `1.0 * 1.0`,
`1.0 * 2.0` and an initial accumulator over depth 16. The embedding is
modulo `2^32` and is the same algebraic word model as the rest of the DPAS
development, not a floating-point rounding model.

## Stage 178: BF16 source decode

`Intel/Bf16Decode.lean` grounds the SYCL-TLA DPAS `:bf` sources in the same
`Fixed` value model as FP16. `decodeBf16` accepts finite normalized values
(exponent at least the bias) and rejects NaN, infinity, subnormals and
fractional values; `decodeBf16_some` pins the fields. Exact examples include
`1.0`, `-1.0`, `2.0` and `4.0`. `bf16ToWord` embeds the 16-bit pattern in the
high half of a 32-bit word, and `bf16Pair_low`/`_high` split a packed register
into its two BF16 halves. This is the numeric source interpretation the DPAS
chain still needs to be connected to.

## Stage 177: composing two SYCL-TLA DPAS steps

`Intel/TlaDpasFold.lean` composes the first two real DPAS instructions of the
SYCL-TLA GEMM. The first writes the accumulator blocks `r21..r28` and
`r13..r20`; the second reads A at `r34` and B at `r64`, which are disjoint from
those blocks. `readTileA_tlaDpasStep` and `readTileB_tlaDpasStep` prove the
source reads are unchanged by the accumulator write, and
`tlaDpasRun_two_acc0`/`_acc1` prove each accumulator receives
`C + slab(r30) + slab(r34)`. This is the composition pattern for the 32-step
chain; a generic fold over the full list is the next stage.

## Stage 176: register-level execution of the SYCL-TLA DPAS chain

`Intel/TlaDpasExec.lean` parses the 32 DPAS instructions of the real
SYCL-TLA GEMM into their four register bases and executes each as an 8x8
depth-16 slab on the logical register file of `Intel.FmhaExec`.
`tlaDpasStep_acc0` and `tlaDpasStep_acc1` give the two accumulator blocks
after one step, and `tlaDpasStep_frame` fixes everything else. The census
proves 32 DPAS, both accumulators always `r21`/`r13`, B bases exactly
`64..120` and A bases exactly `30..58`. The 32-step fold is defined but its
sum theorem is the next stage; the BF16 bit interpretation is also still to
come.

## Stage 175: total decoder for the SYCL-TLA dump

`Intel/TlaDecode.lean` adds `TlaInstr` and a total, lossless decoder for the
raw SYCL-TLA program. `TlaInstr` separates labels, predicate-prefixed forms
such as `(W) mov`, `dpas.8x8` with its two accumulators and two sources, and
plain instructions. `decodeTla` preserves every statement: the census proves
2252 statements, 968 predicated forms and 32 DPAS, and that every DPAS is
8x8 with execution size 16, two FP32 accumulators and two BF16 sources. This
is a decoding layer; connecting `TlaInstr` to the execution semantics is the
next stage.

## Stage 174: real SYCL-TLA GEMM import

`Intel/Examples/RealTlaGemm.lean` is the raw IGC assembly of the SYCL-TLA
GEMM example: a 256x256x32 BF16 GEMM with FP32 accumulation,
2252 statements and 32 DPAS instructions. `Intel/RealTlaGemmCoverage.lean`
proves the statement and DPAS counts, that every DPAS is `8x8` with execution
size 16, two FP32 accumulator bases and two BF16 source bases, and that the B
and A source bases range over `64..120` and `30..58` respectively. It also
proves that the current decoder rejects the program at the first `(W) mov`
prologue form, so the imported dump is a precise coverage frontier rather than
a decoded program.

## Stage 173: review stage map refresh

`Intel/REVIEW_63.md` now indexes stages 137--172 with their PR numbers and
one-line results, and the stack range is updated to `#64-#174`. The build and
audit counts are refreshed. No Lean declarations change in this stage.

## Not modeled yet

- IGC text parsing beyond the add-one and integer-GEMM forms, and general
  register aliasing (`r7:4`, `r12:2`); stages 63-66 cover those two dumps'
  operand forms and numeric aliases only.
- GEMM shapes and launches beyond the 64x64x64 integer instance; that
  instance's indices, loop, epilogue and output are stages 68-77.
- Cross-workgroup visibility, synchronization, caches and SLM aliasing; stage
  67 refines aligned accesses to bytes and proves byte-range disjointness.
- SIMD execution-mask execution, predicate logic and scoreboards. Stage 64
  interprets this kernel's broadcast and dense GRF regions, not the general
  region algebra; stage 66 models one uniform predicate bit for the GEMM's
  control flow; stages 90-93 add per-lane predicates, predicated `sel` and
  predicate `and`/`or`, register comparisons and predicated gotos; stages 92
  and 96-98 decode masks, apply them to all six real masked moves, and prove
  their frame laws, but not yet to every instruction. `gotoIf` remains a
  uniform lane-0 branch.
- SEND issue/completion/wait and the register scoreboard are stage 78; raw
  message operand layout, EOT details beyond a halted flag, and the exact SBID
  assignments (not printed in the assembly) remain.
- SLM bank layout and conflicts, sub-group masks, and barrier scheduling.
- Bitwise dword/qword register views: stage 105 supplies the storage and
  round-trip laws, stage 107 supplies the 24-lane pack/writeback layout, but
  the loop vector add's `sel`/branch sequence is not yet executed through them.
  Stage 109 proves the per-lane body output effect.
- Atomics and the launch ABI.
- IEEE-754 value semantics: stages 43-56 cover the bit layout, the value
  domain, values in units of `2 ^ -24` for normals, subnormals and fractions,
  and the glue between that scale and the numeric layer's; stage 61 covers NaN
  payload propagation and stage 80 adds `0 * inf = NaN`. A full IEEE FMA
  (subnormal arithmetic, exponent overflow/underflow, signed zero, rounding)
  remains outside the class model.
- Instruction-level DPAS: stage 79 decodes a real 8x8x32 fp8 form and shows it
  is not the model's 8x16x16 atom; the full fp8 dataflow/numerics remains.
- Strided per-thread staging as SYCL-TLA's copy atoms use it: stage 37 models
  a block distribution (lane `l` owns a contiguous chunk), not the interleaved
  per-thread addressing.

## CI

`.github/workflows/build.yml` builds the `Intel` library and runs
`Tools/check_axioms.py` on every push and pull request. The audit is the gate:
a theorem that picks up an unexpected axiom fails the run, so the footprint
claims in this file cannot drift from the code.

## Build

Lean 4.35.0:

```bash
lake build Intel
```

## Roadmap

1. Stage 1: minimal Intel GPU / IGC core and `add_one`.
2. Stage 2: GEMM specification and loop invariant.
3. Stage 3: GEMM loop-body semantics.
4. Stage 4: IGC syntax and parser.
5. Stage 5: typed IGC operand decoding.
6. Stage 6: IGC loop-control step semantics.
7. Stage 7: data + control-flow semantics.
8. Stage 8: GEMM body through data/control.
9. Stage 9: dot-product loop invariant.
10. Stage 10: memory body with pointer advance.
11. Stage 11: word-indexed memory GEMM loop.
12. Stage 12: matrix GEMM specification.
13. Stage 13: GEMM tiling and tile coverage.
14. Stage 14: tile scheduler enumeration.
15. Stage 15: scheduled-tile correctness and global composition.
16. Stage 16: SLM staging and workgroup barriers.
17. Stage 17: workgroup control flow and the SLM GEMM compute loop.
18. Stage 18 (this PR): DPAS/XMX tiled accumulation and its executed mainloop.
19. Stage 19: the SYCL-TLA Xe GEMM instance.
20. Stage 20: partial K tail, so the instance holds for every K.
21. Stage 21: executed epilogue store and the end-to-end tile.
22. Stage 22: epilogue leading dimension.
23. Stage 23: assembling executed tiles into `GemmSpecW`.
24. Stage 24: operand staging from global memory into SLM.
25. Stage 25: the composed mainloop (stage, sync, DPAS).
26. Stage 26: the full tile pipeline (mainloop + epilogue).
27. Stage 27: rounding contract and accumulation error bound.
28. Stage 28: executed tail slab, so the pipeline covers every K.
29. Stage 29: concrete truncating rounding, deriving the contract.
30. Stage 30: round-to-nearest, halving the accumulation bound.
31. Stage 31: ties-to-even, the hardware tie rule.
32. Stage 32: bridging word arithmetic to the numeric bound.
33. Stage 33: executable smoke tests.
34. Stage 34: exactness on a shared quantization grid.
35. Stage 35: executable checks for the workgroup stages.
36. Stage 36: axiom audit over the whole stack.
37. Stage 37: distributed staging across lanes.
38. Stage 38: fp16-shaped values on a shared grid.
39. Stage 39: the epilogue is a frame-preserving write.
40. Stage 40: one output buffer for all tiles (frame law).
41. Stage 41: blocks are separated.
42. Stage 42: the shared buffer is complete.
43. Stage 43: a bit-level fp16 encoding.
44. Stage 44: a value domain with NaN and infinities.
45. Stage 45: CI builds the library and runs the axiom audit.
46. Stage 46: values for every finite fp16.
47. Stage 47: executable checks for the fp16 path.
48. Stage 48: consolidate the assumption ledger.
49. Stage 49: DPAS at instruction granularity.
50. Stage 50: interleaved copies.
51. Stage 51: residue classes for interleaved lanes.
52. Stage 52: the audit covers every theorem.
53. Stage 53: known-answer tests for an fp16 dot.
54. Stage 54: the headline table regenerates itself.
55. Stage 55: why the barrier is necessary.
56. Stage 56: the two scales agree.
57. Stage 57: interleaved staging, covered.
58. Stage 58: what uniform control flow buys.
59. Stage 59: a SIMD lane dimension.
60. Stage 60: memory-model laws.
61. Stage 61: NaN payloads.
62. Stage 62: a real IGC kernel imported, and its decoder coverage.
63. Stage 63: a region-aware decoder for the real kernel, failing closed on
    everything else.
64. Stage 64: execute the decoded kernel, with aliases, the address chain, and
    the per-lane load/add/store effect.
65. Stage 65: import a real 64x64x64 integer GEMM and measure the decoder's
    coverage of its control-flow shell.
66. Stage 66: decode the control-flow shell and interpret labels, predicates
    and both `goto` forms.
67. Stage 67: byte-addressed memory, alignment, aliasing and byte-range race
    freedom.
68. Stage 68: parameterise the semantics and prove the real GEMM's preamble
    and loop-entry values.
69. Stage 69: prove the loop body's A and B index computations.
70. Stage 70: prove the byte addresses, both loads, the multiply and the
    accumulation.
71. Stage 71: prove one full loop iteration and its inductive invariant.
72. Stage 72: make the GEMM loop invariant per-lane, matching the launch.
73. Stage 73: prove the GEMM epilogue's C address.
74. Stage 74: prove the K-induction over repeated loop steps.
75. Stage 75: prove the final iteration and the total `gemmDot 0 64`.
76. Stage 76: prove the epilogue store at `C`.
77. Stage 77: the real GEMM's end-to-end output theorem.
78. Stage 78: model SEND/SBID issue, completion, wait and commit.
79. Stage 79: decode a real FMHA DPAS and check the atom mapping.
80. Stage 80: refine the value step with `0 * inf = NaN`.
81. Stage 81: differential hardware conformance for the real GEMM.
82. Stage 82: import a real SIMD vector add and measure the decoder gap, with
    a fail-closed mask check.
83. Stage 83: decode scaled memory and prove the vector-add index preamble.
84. Stage 84: prove the vector-add loads and sum.
85. Stage 85: the real vector add end-to-end.
86. Stage 86: record and quantify the real DPAS atom shapes.
87. Stage 87: consolidate the issue #63 response and trusted base.
88. Stage 88: prove the 8x8x32 DPAS atom's dataflow.
89. Stage 89: negative tests for the address scale and SEND waits.
90. Stage 90: model per-lane predicates.
91. Stage 91: execute predicated select per lane.
92. Stage 92: decode M1-M8 execution masks without dropping them.
93. Stage 93: execute predicate `and` and `or` per lane.
94. Stage 94: execute register-register `cmp.lt` and `cmp.eq`.
95. Stage 95: decode predicated gotos and close vector-add coverage.
96. Stage 96: execute masked moves with M5 lane offsets.
97. Stage 97: prove stride-two masked destinations.
98. Stage 98: masked-move frames and a load-bearing mask test.
99. Stage 99: packed DPAS operands for the real FMHA atom.
100. Stage 100: prove the packed DPAS address maps are collision-free.
101. Stage 101: decode the real DPAS register bases.
102. Stage 102: execute a packed DPAS known-answer test.
103. Stage 103: parse destination regions as `<hstride>`.
104. Stage 104: import the loop vector add's tables and prove its index.
105. Stage 105: add dword storage and qword-view laws.
106. Stage 106: prove the loop body's load/add/store effect.
107. Stage 107: formalize the 24-lane pack/writeback layout.
108. Stage 108: prove the loop-carried ID selection law.
109. Stage 109: compose the real index and body into a per-lane effect.
110. Stage 110: prove the loop exits after one body.
111. Stage 111: connect global-size dwords to the continuation guard.
112. Stage 112: add per-lane control flow and branch lemmas.
113. Stage 113: materialize the decoded loop and branch sites.
114. Stage 114: prove the first guard predicate from packed halves.
115. Stage 115: prove the second guard predicate.
116. Stage 116: prove the packed low/high halves of a qword ID array.
117. Stage 117: prove the native M1/M5 pack windows.
118. Stage 118: execute dword-view moves in the loop step.
119. Stage 119: add masked dword-view move laws.
120. Stage 120: execute the real M1+M5 low pack.
121. Stage 121: execute the real M1+M5 high pack.
122. Stage 122: compose both packs into one state.
123. Stage 123: derive P3 from the executed packs.
124. Stage 124: derive P3 with preserved size dwords.
125. Stage 125: execute the increment's low pack.
126. Stage 126: execute the increment's high pack.
127. Stage 127: compose both increment packs.
128. Stage 128: prove increment packs preserve the size dwords.
129. Stage 129: derive full P6 from executed increment packs.
130. Stage 130: compose the decoded P3/P6 branches.
131. Stage 131: prove the increment add.
132. Stage 132: execute the decoded P3 prefix.
133. Stage 133: execute the decoded P6 prefix.
134. Stage 134: execute the decoded body slice.
135. Stage 135: execute the decoded entry slice.
136. Stage 136: compose the per-lane decoded control path.
137. Stage 137: prove the per-lane memory effect on the decoded path.
138. Stage 138: derive the path guards from the decoded prefix.
139. Stage 139: per-location visibility and release/acquire.
140. Stage 140: the decoded kernel entry from PC 0.
141. Stage 141: generic execution-mask laws.
142. Stage 142: FMHA atom value refinement and tile composition.
143. Stage 143: predicated lanes write nothing.
144. Stage 144: reaching `ret` with the halt flag.
145. Stage 145: global/SLM disjointness and workgroup barriers.
146. Stage 146: grid-stride indices and store composition.
147. Stage 147: SBID fields in an encoded SEND descriptor.
148. Stage 148: fp8 E4M3 decode for the FMHA atom.
149. Stage 149: IEEE fp16 addition rounding.
150. Stage 150: register-level FMHA DPAS execution.
151. Stage 151: mask-aware execution for the loop body.
152. Stage 152: cross-lane race freedom.
153. Stage 153: composing the 32 lane stores.
154. Stage 154: write-through cache coherence.
155. Stage 155: register-level FMHA mainloop.
156. Stage 156: fp16 special values and overflow.
157. Stage 157: coherence traffic between two caches.
158. Stage 158: the decoded loop-back block.
159. Stage 159: directed fp16 rounding.
160. Stage 160: dword/qword coalescing adapter.
161. Stage 161: n-iteration grid-stride induction.
162. Stage 162: directory/ownership coherence.
163. Stage 163: FMHA tail and partial K.
164. Stage 164: general fp16 round-to-nearest-even.
165. Stage 165: refresh the review stage map.
166. Stage 166: fp exception flags.
167. Stage 167: relaxed atomics and store buffers.
168. Stage 168: write-back caches and request queues.
169. Stage 169: SLM banks and swizzling.
170. Stage 170: fp16 fused multiply-add.
171. Stage 171: sticky per-lane flags.
172. Stage 172: directed-rounding FMA.
173. Stage 173: review stage map refresh.
174. Stage 174: real SYCL-TLA GEMM import.
175. Stage 175: total decoder for the SYCL-TLA dump.
176. Stage 176: register-level execution of the SYCL-TLA DPAS chain.
177. Stage 177: composing two SYCL-TLA DPAS steps.
178. Stage 178: BF16 source decode.
179. Stage 179: BF16 values in the DPAS slab.
180. Stage 180: packed BF16 register halves.
181. Stage 181: the full 32-step DPAS sum.
182. Stage 182: the second accumulator.
183. Stage 183: census of the predicated forms.
184. Stage 184: the DPAS chain over BF16 values.
185. Stage 185: decoding the predicated moves.
186. Stage 186: executing the predicated moves.
187. Stage 187: sequencing moves and the entry effect.
188. Stage 188: decoding the predicated ALU forms.
189. Stage 189: executing the prologue ALU.
190. Stage 190: ALU parsed/rejected census.
191. Stage 191: all ALU destinations.
192. Stage 192: more register-destination ALU ops.
193. Stage 193: multi-bank ALU state.
194. Stage 194: block2d memory forms.
195. Stage 195: control and scoreboard forms.
196. Stage 196: control-flow targets.
197. Stage 197: mainloop bounds.
198. Stage 198: mainloop block census.
199. Stage 199: block2d address operands.
200. Stage 200: block2d address semantics.
201. Stage 201: mainloop operand-window loads.
202. Stage 202: mainloop DPAS phase.
203. Stage 203: mainloop schedule.
204. Stage 204: loop-tail counters.
205. Stage 205: loop-exit comparison.
206. Stage 206: loop tail.
207. Stage 207: loop iteration.
208. Stage 208: mainloop iteration.
209. Stage 209: loop structure and mainloop iteration.
210. Stage 210: block2d register windows.
211. Stage 211: accumulator window bridge.
212. Stage 212: stored accumulator is the DPAS sum.
213. Stage 213: mainloop load/store phase.
214. Stage 214: full mainloop iteration.
215. Stage 215: full mainloop loop.
216. Stage 216: A/B operand windows.
217. Stage 217: prologue and epilogue census.
218. Stage 218: plain instruction forms.
219. Stage 219: conditional comparisons.
220. Stage 220: bit-field/message forms; full coverage.
221. Stage 221: bit-field and message execution.
222. Stage 222: gated conditional comparisons.
223. Stage 223: unified instruction dispatcher.
224. Stage 224: 64-bit multiply high/low.
225. Stage 225: trusted-base consolidation.
226. Stage 226: mainloop loads feed the DPAS operands.
227. Stage 227: aliasing laws.
228. Stage 228: barrier placement.
229. Stage 229: FTZ and DAZ.
230. Stage 230: trap delivery and exception masks.
231. Stage 231: SYCL-TLA GEMM hardware conformance.
232. Stage 232: assembly provenance re-check.
233. Stage 233: trap halting semantics.
234. Stage 234: DPAS slab exact-integer meaning.
235. Stage 235: SYCL-TLA conformance matrix.
236. Stage 236: rounding-aware DPAS accumulation.
237. Stage 237: FP32 exponent-relative rounding.
238. Stage 238: DPAS accumulator with FP32-quantum rounding.
239. Stage 239: refined instruction classification.
240. Stage 240: jump predicate evaluation.
241. Stage 241: the second accumulator block's output store.
242. Stage 242: remaining-work review pass.
243. Stage 243: one kernel entry for the whole conformance matrix.
244. Stage 244: verification visualization.
245. Stage 245: fix the accumulator store docstring.
246. Stage 246: FMHA prefill gap analysis and proposal.
247. Stage 247: FMHA prefill dump coverage.
248. Stage 248: negated sources and `.v` immediates.
249. Stage 249: the select instruction.
250. Stage 250: plain `cmp`, `not` and the `bfn` mux.
251. Stage 251: `sync.allwr` waits.
252. Stage 252: `math.exp` and `math.inv`.
253. Stage 253: row softmax algebra.
254. Stage 254: online softmax invariant.
255. Stage 255: causal mask.
256. Stage 256: FMHA DPAS atoms.
257. Stage 257: PV chain and epilogue ratio.
258. Stage 258: verification summary and FMHA page.
259. Stage 259: QK^T chain composition.
260. Stage 260: RNE FP32 -> BF16 conversion.
261. Stage 261: total classification and execution.
262. Stage 262: PV phase census.
263. Stage 263: pipeline order.
264. Stage 264: verification-scope correction.
265. Stage 265: RNE structural bound.
266. Stage 266: packed-BF16 DPAS atom semantics.
267. Stage 267: LSE model support.
268. Stage 268: BF16 operand check.
269. Stage 269: PV load -> BF16 operand bridge.
270. Stage 270: the FMHA prefill LSE dump.
271. Stage 271: measured MUFU samples.
272. Stage 272: hardware conformance breadth.
273. Stage 273: physical 8x8x16 BF16 layout.
274. Stage 274: PV V-load coverage.
275. Stage 275: V-window persistence.
276. Stage 276: block2d region semantics.
277. Stage 277: concrete V dataflow.
278. Stage 278: Q-side A-row feeds.
279. Stage 279: QK K-tile coverage.
280. Stage 280: high QK A bases.
281. Stage 281: the P conversion is half-up, not RNE.
282. Stage 282: the add-0x8000 instruction.
283. Stage 283: 16-bit word view.
284. Stage 284: control-flow census.
285. Stage 285: the KV-tile loop.
286. Stage 286: the loop tail.
287. Stage 287: loop counter and bound.
288. Stage 288: the loop's initial counter.
289. Stage 289: half-ulp core bound.
290. Stage 290: `join` reconvergence.
291. Stage 291: the P `:uw` repack window.
292. Stage 292: dispatching the P `:uw` repack.
293. Stage 293: the repacked window through the physical A reader.
294. Stage 294: the first PV atom over the repacked window.
295. Stage 295: every PV A window.
296. Stage 296: half-up provenance of the repack sources.
297. Stage 297: the loaded V window at `r30`.
298. Stage 298: the exponent-scaled half-ulp bound.
299. Stage 299: the FP32 word behind the half-ulp bound.
300. Stage 300: the machine `add 0x8000`.
301. Stage 301: the subnormal half-ulp bound.
302. Stage 302: Infinity and NaN edge cases.
303. Stage 303: last-writer provenance of the P window.
304. Stage 304: coordinates of the non-half-up A words.
305. Stage 305: sources of the 32 half-up adds.
306. Stage 306: full producer census of the half-up block.
307. Stage 307: producer chain of the A window.
308. Stage 308: parsed exp producers.
309. Stage 309: the first exp -> add -> repack value chain.
310. Stage 310: generic chain and instances.
311. Stage 311: simple-chain census.
312. Stage 312: the mad value chain.
313. Stage 313: add-depth census.
314. Stage 314: consolidated status.
315. Stage 315: the first depth-2 value chain.
316. Stage 316: spill/reload provenance of the eight load words.
317. Stage 317: global register-view layer.
318. Stage 318: short-window flat/global bridge.
319. Stage 319: the 16-lane views diverge.
320. Stage 320: causal LSE conformance.
321. Stage 321: KV-loop iteration count.
322. Stage 322: a physical PV group over the repacked A window.
323. Stage 323: generic PV group over the repacked A window.
324. Stage 324: all B-above PV groups.
325. Stage 325: the eight B=30 atoms in the V state.
326. Stage 326: mixed PV groups.
327. Stage 327: the whole PV phase.
328. Stage 328: the PV phase under the V load.
329. Stage 329: the PV phase at the word level.
330. Stage 330: the row-19 double-add chains.
331. Stage 331: the audit reads every report.
332. Stage 332: kernel-checked word-bit algebra.
333. Stage 333: the row-23, row-26 and row-28 chains.
334. Stage 334: the row-16 chains.
335. Stage 335: the row-29 packed-dword words.
336. Stage 336: the depth-3 chains.
337. Stage 337: the first depth-1 move-plus-add clusters.
338. Stage 338: the rows-18/20/22/24 clusters.
339. Stage 339: the rows-25/30 clusters.
340. Stage 340: two-move fragments at r14 and r16.
341. Stage 341: closure census of the A window.
342. Stage 342: the exp-1375 residual words.
343. Stage 343: the exp-1332 residual words.
344. Stage 344: the exp-1308 and exp-1327 residual words.
345. Stage 345: the PC 1367 load words.
346. Stage 346: the loop-carried tile accumulator.
347. Stage 347: telescoping the rescale factors.
348. Stage 348: unrolling the KV loop into the tile fold.
349. Stage 349: the KV loop counter sequence.
350. Stage 350: a kernel-checked rounded-significand bound.
351. Stage 351: a kernel-checked exponent-carry case split.
352. Stage 352: the half-ulp rounding core, kernel-checked.
353. Stage 353: FP32 field accessors at the Nat level.
354. Stage 354: the surviving-payload NaN case, kernel-checked.
355. Stage 355: the packed-half roundtrips, kernel-checked.
356. Stage 356: the loop guard, packing and word views, kernel-checked.
357. Stage 357: the RNE BF16 conversion, kernel-checked.
358. Stage 358: the FP32 half-ulp chain, kernel-checked.
359. Stage 359: native-certificate-free audit enforcement.
360. Stage 360: the FMHA scheduler enumeration contract.
361. Stage 361: the Individual scheduler coordinate map.
362. Stage 362: the scheduler KV-tile count and loop bound.
363. Stage 363: closed value coverage of the A window.
364. Stage 364: the 256x256 scheduler instance.
365. Stage 365: the persistent prefill scheduler path.
366. Stage 366: the persistent launch-start remainder.
367. Stage 367: the explicit launch bridge.
368. Stage 368: B70 dump identity and the Individual zero-start bridge.
369. Stage 369: the first prologue launch-register writes.
370. Stage 370: the final loop-entry writes.
371. Stage 371: the Individual-path inputs and the cache-tile entry.
372. Stage 372: the cache-relative-start branch.
373. Stage 373: the Q-tile early guard.
374. Stage 374: the one-head launch path to the Q guard.
375. Stage 375: the pre-loop guard.
376. Stage 376: the accumulator zero-fill census.
377. Stage 377: running the zero-fill.
378. Stage 378: the masked-score select.
379. Stage 379: the mask broadcast.
380. Stage 380: the row max and running max.
381. Stage 381: the final sum and reciprocal.
382. Stage 382: the epilogue normalization.
383. Stage 383: the epilogue O stores.
384. Stage 384: the normalized O value.
385. Stage 385: the generic output store window.
386. Stage 386: the LSE log value.
387. Stage 387: the final LSE store.
388. Stage 388: the LSE input reciprocal.
389. Stage 389: the LSE combination and first store.
390. Stage 390: consolidated stage 371-389 coverage.
391. Stage 391: the LSE software log2 anchors.
392. Stage 392: the LSE log2 Horner chain.
393. Stage 393: the software log2 contract boundary.
394. Stage 394: scalar float ALU scope correction.
395. Stage 395: the FP32 scalar ALU plan.
396. Stage 396: the FP32 decode classes.
397. Stage 397: the FP32 multiply significand.
398. Stage 398: the FP32 rounded multiply core.
399. Stage 399: the FP32 significand range.
400. Stage 400: the FP32 normal encoder.
401. Stage 401: the FP32 encoder roundtrip.
402. Stage 402: the FP32 multiply result composition.
403. Stage 403: the FP32 product decode.
404. Stage 404: consolidated FP32 multiply phase.
405. Stage 405: the FP32 value domain.
406. Stage 406: the FP32 half-ulp bound and concrete tests.
407. Stage 407: the 1.5 x 2.0 rounding check.
408. Stage 408: binade and sign checks.
409. Stage 409: the 24-bit shift exponent fix.
410. Stage 410: the FP32 value-level checks.
411. Stage 411: the FP32 value error.
412. Stage 412: the signed FP32 value.
413. Stage 413: the FP32 scalar ALU model.
414. Stage 414: finite-normal FP32 addition.
415. Stage 415: finite-normal FP32 FMA and the concrete ALU model.
416. Stage 416: the softmax denominator add.
417. Stage 417: all 76 epilogue normalization muls.
418. Stage 418: LSE MUFU specs and log2 anchors.
419. Stage 419: the LSE mad-move-store composition.
420. Stage 420: the LSE Horner chain under the concrete model.
421. Stage 421: the accumulated LSE Horner error.
422. Stage 422: the software-log2 float path and immediate parsing.
423. Stage 423: LSE control predicates and data sites.
424. Stage 424: the LSE exponent select chain.
425. Stage 425: the state-threaded LSE software-log2 chain.
426. Stage 426: the LSE output chain.
427. Stage 427: the full LSE chain, PC 1940-1979.
428. Stage 428: the LSE inv/branch prefix, PC 1940-1944.
429. Stage 429: model-aware LSE runner composition.
430. Stage 430: generic full-run composition.
431. Stage 431: the single-run LSE chain.
432. Stage 432: generic O-store FP32 value bound.
433. Stage 433: epilogue O-store normalization coverage.
434. Stage 434: the complete epilogue normalization table.
435. Stage 435: per-entry FP32 value laws for all 128 muls.
436. Stage 436: normalization mul ordering.
437. Stage 437: the normalization execution list.
438. Stage 438 (this PR): the first epilogue window, end to end.
