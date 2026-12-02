-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPrefillCoverage
public import Intel.TlaFmhaPv
public import Intel.TlaFmhaQk
public import Intel.TlaBf16Rne
public import Intel.TlaFmhaPvCensus
public import Intel.TlaFmhaSchedule
public import Intel.FmhaLseCoverage
public import Intel.MufuSamples
public import Intel.TlaFmhaPhys
public import Intel.TlaFmhaWindow
public import Intel.TlaBf16HalfUp
public import Intel.FmhaHalfUlp
public import Intel.TlaWordView
public import Intel.WordPack
public import Intel.FmhaCfg
public import Intel.FmhaScheduler
public import Intel.FmhaSchedulerLoop
public import Intel.FmhaLaunchEntry
public import Intel.FmhaEntryBranch
public import Intel.FmhaQGuard
public import Intel.FmhaQBlock
public import Intel.FmhaPreLoop
public import Intel.FmhaZeroFill
public import Intel.FmhaZeroFillRun
public import Intel.FmhaMask
public import Intel.FmhaMaskApply
public import Intel.FmhaRowMax
public import Intel.FmhaSumInv
public import Intel.FmhaEpilogueNorm
public import Intel.FmhaOStore
public import Intel.FmhaOStoreValue
public import Intel.FmhaOStoreAll
public import Intel.FmhaLseLog
public import Intel.FmhaLseStore
public import Intel.FmhaLseInv
public import Intel.FmhaLseMad
public import Intel.FmhaLseLogPoly
public import Intel.FmhaLseHorner
public import Intel.FmhaLseLog2Model
public import Intel.Fp32Decode
public import Intel.Fp32MulBase
public import Intel.Fp32MulRound
public import Intel.Fp32Encode
public import Intel.Fp32MulResult
public import Intel.Fp32Value
public import Intel.Fp32ValueAlg
public import Intel.Fp32ValueError
public import Intel.Fp32SignedValue
public import Intel.Fp32AluModel
public import Intel.Fp32Add
public import Intel.Fp32Fma
public import Intel.Fp32AluConcrete
public import Intel.FmhaSumFloat
public import Intel.FmhaEpilogueAllFloat
public import Intel.FmhaEpilogueFloat
public import Intel.FmhaLseFloat
public import Intel.FmhaLseHornerFloat
public import Intel.FmhaLseHornerError
public import Intel.FmhaLseLogPath
public import Intel.FmhaLseControl
public import Intel.FmhaLseSelectChain
public import Intel.FmhaLseChain
public import Intel.FmhaLseOutputChain
public import Intel.FmhaLseFullChain
public import Intel.FmhaLseInvBranch
public import Intel.FmhaLseRunCompose
public import Intel.FmhaLseFullRun
public import Intel.FmhaLseFullRunChain
public import Intel.FmhaOStoreWindow
public import Intel.FmhaOStoreCoverage
public import Intel.FmhaEpilogueNormAll
public import Intel.FmhaEpilogueNormAllValue
public import Intel.FmhaEpilogueNormOrder
public import Intel.FmhaEpilogueNormOps
public import Intel.FmhaEpilogueFirstWindow
public import Intel.FmhaEpilogueSecondWindow
public import Intel.FmhaEpilogueRemainingWindows
public import Intel.FmhaEpilogueFullRun
public import Intel.FmhaEpilogueStoreWindow
public import Intel.FmhaOStorePcs
public import Intel.FmhaEpilogueCensus
public import Intel.Fp32MulClass
public import Intel.FmhaEpilogueFrames
public import Intel.FmhaEpilogueStep
public import Intel.FmhaEpilogueRun
public import Intel.FmhaEpilogueMulRun
public import Intel.FmhaEpilogueSafe
public import Intel.FmhaEpilogueOrder
public import Intel.FmhaEpilogueStoreAsm
public import Intel.FmhaEpilogueWindowRun
public import Intel.FmhaEpilogueOrderStore
public import Intel.FmhaEpilogueOrderAll
public import Intel.FmhaEpilogueFullRange
public import Intel.Fp32MulClassFlag
public import Intel.Fp32MulOverflow
public import Intel.FmhaEpilogueStateOnly
public import Intel.FmhaEpilogueStateCongr
public import Intel.FmhaEpilogueErase
public import Intel.FmhaEpiloguePieces
public import Intel.FmhaEpilogueInsert
public import Intel.FmhaEpilogueTruePrefix
public import Intel.TlaAluTotal
public import Intel.TlaAluStepTotal
public import Intel.FmhaEpilogueStepTotal
public import Intel.FmhaEpilogueRangeTotal
public import Intel.FmhaEpilogueRunExists
public import Intel.Fp32Subnormal
public import Intel.Fp32SubnormalRound
public import Intel.Fp32SubnormalBounds
public import Intel.Fp32SubnormalHalf
public import Intel.Fp32SubnormalMul
public import Intel.Fp32SubnormalValue
public import Intel.Fp32Flush
public import Intel.Fp32SubnormalFlags
public import Intel.Fp32DAZ
public import Intel.Fp32SubnormalFTZ
public import Intel.Fp32SumError
public import Intel.Fp32Dot
public import Intel.Fp32ClassValue
public import Intel.Fp32PV
public import Intel.RatAbs
public import Intel.Fp32Softmax
public import Intel.Fp32WeightedSum
public import Intel.Fp32ScoreExp
public import Intel.Fp32RowOutput
public import Intel.Fp32QKRow
public import Intel.Fp32SignedSum
public import Intel.Fp32PVTotal
public import Intel.Fp32PVRow
public import Intel.Fp32SubnormalMixed
public import Intel.Fp32SubnormalMixedValue
public import Intel.Fp32SubnormalMixedHalf
public import Intel.Fp32MulFlags
public import Intel.Fp32SubnormalSub
public import Intel.Fp32EpilogueGlue
public import Intel.Fp32DpasPhase
public import Intel.Fp32DpasSum
public import Intel.Fp32DpasPhaseSum
public import Intel.Fp32ExpFootprint
public import Intel.FmhaEpilogueFirstWindowError
public import Intel.FmhaPvInterleave
public import Intel.FmhaQkInterleave
public import Intel.FmhaTransition
public import Intel.FmhaPvProvenance
public import Intel.FmhaPvRescale
public import Intel.FmhaPvRescaleRun
public import Intel.FmhaPvRescaleCover
public import Intel.FmhaPvBlock106
public import Intel.FmhaExpBlock
public import Intel.FmhaHalfUpBlock
public import Intel.FmhaSelBlock
public import Intel.FmhaPChain
public import Intel.FmhaPChains
public import Intel.FmhaPChainsFull
public import Intel.FmhaLayout
public import Intel.FmhaLayoutWindow
public import Intel.FmhaLayoutWindows
public import Intel.FmhaLayoutFlat
public import Intel.FmhaScaledPv
public import Intel.FmhaBlockSums
public import Intel.FmhaBlockPcs
public import Intel.FmhaLayoutView
public import Intel.FmhaPChainView
public import Intel.FmhaVReload
public import Intel.FmhaLoadWindowGen
public import Intel.FmhaQkTile
public import Intel.FmhaQkB10Tile
public import Intel.FmhaQkB22Tile
public import Intel.FmhaQkB30Tile
public import Intel.ScAcc
public import Intel.ScAccError
public import Intel.FmhaScheduler256
public import Intel.FmhaLaunchBridge
public import Intel.FmhaLoop
public import Intel.FmhaLoopTail
public import Intel.FmhaLoopCounter
public import Intel.TlaJoin
public import Intel.TlaPRepack
public import Intel.TlaPRepackExec
public import Intel.TlaPRepackA
public import Intel.TlaPRepackPv
public import Intel.TlaPRepackPvAll
public import Intel.TlaPRepackHalfUp
public import Intel.TlaPRepackPv30
public import Intel.FmhaHalfUlpBinade
public import Intel.FmhaHalfUlpBits
public import Intel.FmhaHalfUpAdd
public import Intel.FmhaHalfUlpSub
public import Intel.FmhaHalfUpSpecial
public import Intel.TlaPRepackProv
public import Intel.TlaPRepackProvA
public import Intel.TlaPRepackProvSrc
public import Intel.TlaPRepackProvFull
public import Intel.TlaPRepackProvChain
public import Intel.TlaPRepackProvSpec
public import Intel.TlaPExpChain
public import Intel.TlaPExpChainAll
public import Intel.TlaPExpChainCensus
public import Intel.TlaPExpChainMad
public import Intel.TlaPRepackDepth
public import Intel.TlaPExpChain2
public import Intel.TlaPRepackSpill
public import Intel.TlaFmhaPv98
public import Intel.TlaFmhaPvGroup
public import Intel.TlaFmhaPvGroups
public import Intel.TlaFmhaPvB30
public import Intel.TlaFmhaPvMixed
public import Intel.TlaFmhaPvPhase
public import Intel.TlaFmhaPvVState
public import Intel.TlaFmhaPvWord
public import Intel.TlaPRows2328
public import Intel.TlaPRow16
public import Intel.TlaPRow29
public import Intel.TlaPDeep3
public import Intel.TlaPMoveAdd
public import Intel.TlaPRows1824
public import Intel.TlaPRows2530
public import Intel.TlaPFrags
public import Intel.TlaPAWindowCensus
public import Intel.TlaPExpFrags
public import Intel.TlaPExp1332
public import Intel.TlaPExp1308
public import Intel.TlaPLoadWords
public import Intel.TlaPAWindowClosed
public import Intel.TlaPTileAcc
public import Intel.TlaPRescale
public import Intel.TlaPIterStep
public import Intel.TlaPKvTiles
public import Intel.TlaBf16Fields
public import Intel.TlaGlobalView
public import Intel.TlaGlobalViewFlat
public import Intel.TlaGlobalViewDiverge
public import Intel.FmhaLoopCount
public import Intel.TlaEpilogue
public import Intel.TlaMask

@[expose] public section

/-!
# FMHA prefill verification summary

A machine-checked checklist of what the stack proves about the real
SYCL-TLA FMHA prefill dump. Each conjunct is a theorem from the stage
modules; the HTML review artifact `visualization/fmha.html` renders the same
list with the open gaps.
-/

namespace IntelGpu

/-- Decoding is total and the math census is exact. -/
def FmhaDecodeSummary : Prop :=
    fmhaPrefillPc.all (fun p => decodedAll p.2) = true ∧
    fmhaMath.length = 34 ∧
    (fmhaMath.filter (fun m => m.op = .exp)).length = 33 ∧
    (fmhaMath.filter (fun m => m.op = .inv)).length = 1

theorem fmha_decode_summary : FmhaDecodeSummary :=
  ⟨fmhaPrefill_decoded_all, fmhaPrefill_math_count,
   fmhaPrefill_math_exp_count, fmhaPrefill_math_inv_count⟩

/-- The scalar-form census of the other stages. -/
def FmhaScalarSummary : Prop :=
    (fmhaPrefillPc.filter (fun p => (parseTlaSelInstr p.2).isSome)).length = 66 ∧
    fmhaSyncAllwr.length = 8 ∧
    (fmhaPrefillPc.filter (fun p => match p.2 with
      | .predicated "(W) bfn.(s0&s1|~s0&s2)" _ => true
      | _ => false)).length = 1

theorem fmha_scalar_summary : FmhaScalarSummary :=
  ⟨fmhaPrefill_sel_count, fmhaPrefill_syncAllwr_count,
   fmhaPrefill_bfnMux_count⟩

/-- The DPAS phase split and the PV chain instance. -/
def FmhaPhaseSummary : Prop :=
    fmhaDpas.length = 64 ∧
    (fmhaDpas.filter (fun d => d.acc1 = none)).length = 4 ∧
    (fmhaDpas.filter (fun d => d.acc1 = some d.acc0)).length = 60 ∧
    qkDpas.length = 32 ∧ pvDpas.length = 32 ∧ pv74.length = 2

theorem fmha_phase_summary : FmhaPhaseSummary :=
  ⟨fmhaDpas_length, fmhaDpas_null_count, fmhaDpas_alias_count,
   qkDpas_length, pvDpas_length, pv74_length⟩

/-- The four QK^T accumulator groups and the PV group. -/
def FmhaQkSummary : Prop :=
  (qkGroup 42).length = 8 ∧ (qkGroup 50).length = 8 ∧
  (qkGroup 58).length = 8 ∧ (qkGroup 66).length = 8 ∧ pv74.length = 2

theorem fmha_qk_summary : FmhaQkSummary :=
  ⟨qk42_length, qk50_length, qk58_length, qk66_length, pv74_length⟩

/-- The P->BF16 conversion: idempotent, packed, and the RNE boundaries. -/
def FmhaConvertSummary : Prop :=
  (∀ b : Bf16, bf16RoundWord (bf16ToWord b) = bf16ToWord b) ∧
  (∀ w : Word, bf16RoundWord w = (w &&& 0xFFFF0000) ∨
    bf16RoundWord w = (w &&& 0xFFFF0000) + 0x10000) ∧
  bf16Round 0x3F808000 = 0x3F80 ∧
  bf16Round 0x3F818000 = 0x3F82 ∧
  bf16Round 0x3F80C000 = 0x3F81

theorem fmha_convert_summary : FmhaConvertSummary :=
  ⟨bf16RoundWord_packed, bf16RoundWord_trunc_or_succ,
   bf16Round_tie_even_down, bf16Round_tie_even_up, bf16Round_above_half⟩

/-- Every statement is classified and has a dispatcher step. -/
def FmhaExecSummary : Prop :=
  fmhaPrefillPc.all (fun p =>
    (match classifyFmha p.2 with | .other => false | _ => true)) = true ∧
  fmhaPrefillPc.all (fun p => (tlaStepFmha? canonMachine p.2).isSome) = true

theorem fmha_exec_summary : FmhaExecSummary :=
  ⟨fmhaPrefill_classified, fmhaPrefill_step_total⟩

/-- All 16 PV groups are covered by the chain theorem. -/
def FmhaPvCensusSummary : Prop :=
  pvAccs.length = 16 ∧ (pvDpas.all (fun d => decide (d.acc0 ∈ pvAccs))) = true ∧
  (∀ a : Nat, a ∈ pvAccs → (pvGroup a).length = 2)

theorem fmha_pv_census_summary : FmhaPvCensusSummary :=
  ⟨by decide, pvDpas_accs_mem, fun a ha => pvGroup_length_of_mem ha⟩

/-- The pipeline order: QK^T, exp, PV, inv. -/
def FmhaScheduleSummary : Prop :=
  qkDpasPcs.length = 32 ∧ pvDpasPcs.length = 32 ∧ expPcs.length = 33 ∧
  qkDpasPcs.all (fun pc => pc < 1272) = true ∧
  expPcs.all (fun pc => 1272 ≤ pc && pc ≤ 1412) = true ∧
  pvDpasPcs.all (fun pc => 1456 ≤ pc && pc ≤ 1654) = true ∧
  invPcs = [1774]

theorem fmha_schedule_summary : FmhaScheduleSummary :=
  ⟨qkDpasPcs_length, pvDpasPcs_length, expPcs_length, qkDpasPcs_before_exp,
   expPcs_range, pvDpasPcs_range, invPcs_eq⟩

/-- LSE model support: `math.log` parses and log inverts exp in the epilogue. -/
def FmhaLseSummary : Prop :=
  (∀ (logRef e : Rat → Rat), (∀ x, logRef (e x) = x) →
    ∀ m x, lseOut logRef m (e (x - m)) = x) ∧
  parseTlaMath (.plain "math.log"
    ["(16|M0)", "r4.0<1>:f", "r4.0<1;1,0>:f", "{F@1}"]) =
    some ⟨.log, ⟨16, 0, true⟩, ⟨4, 0, 0, 1, 1, 1⟩,
      .reg ⟨4, 0, 0, 1, 1, 0⟩⟩

theorem fmha_lse_summary : FmhaLseSummary :=
  ⟨lseOut_single, parseTlaMath_log⟩

/-- Every FMHA DPAS operand is BF16. -/
def FmhaBf16Summary : Prop :=
  (fmhaPrefillPc.filter (fun p => isDpas p.2)).all (fun p =>
    match p.2 with
    | .dpas _ _ _ b a _ => endsWithBf b && endsWithBf a
    | _ => false) = true

theorem fmha_bf16_summary : FmhaBf16Summary := fmhaPrefill_dpas_bf16

/-- The LSE dump is fully decoded and executable. -/
def FmhaLseDumpSummary : Prop :=
  lseCode.length = 2694 ∧
  (lsePc.filter (fun p => decodedAll p.2)).length = 2694 ∧
  lseUnclassified.length = 0 ∧
  (lsePc.filter (fun p => isDpas p.2)).length = 64 ∧
  (lsePc.filter (fun p => match parseTlaMath p.2 with
    | some m => m.op = .log | none => false)).length = 16 ∧
  lsePc.all (fun p => (tlaStepFmha? canonMachine p.2).isSome) = true

theorem fmha_lse_dump_summary : FmhaLseDumpSummary :=
  ⟨lseCode_length, lse_decoded_count, lse_unclassified_count, lse_dpas_count,
   lse_log_count, lse_step_total⟩

/-- Measured MUFU budgets. -/
def FmhaMufuSummary : Prop :=
  labMufuSamples.expMaxAbs = 1170085644 / 10000000000000000 ∧
  labMufuSamples.expMaxRel = 1984444714 / 10000000000000000 ∧
  labMufuSamples.invMaxAbs = 1495941174 / 100000000000000 ∧
  labMufuSamples.invMaxRel = 1153888151 / 10000000000000000 ∧
  labMufuSamples.logMaxAbs = 2737414819 / 10000000000000000 ∧
  labMufuSamples.logMaxRel = 7661312768 / 100000000000000000

theorem fmha_mufu_summary : FmhaMufuSummary := labMufuSamples_fields

/-- The physical 8x8x16 BF16 layout and its load bridges. -/
def FmhaPhysSummary : Prop :=
  (∀ (rf : RegFile) (base : Nat) (e : Exec) (f : Nat → Word) (m k : Nat),
    m < 4 → k < 16 → e.elementActive (m * 8 + k / 2) = true →
    readA16 (writeWindow rf ⟨base, 4⟩ e f) base m k =
      bf16Half (f (m * 8 + k / 2)) k) ∧
  (∀ (rf : RegFile) (base : Nat) (e : Exec) (f : Nat → Word) (k n : Nat),
    n < 8 → k < 16 → e.elementActive (n * 8 + k / 2) = true →
    readB16 (writeWindow rf ⟨base, 16⟩ e f) base k n =
      bf16Half (f (n * 8 + k / 2)) k) ∧
  (fmhaParsedAt 1004).bind parseTlaBlock2dInstr = some load1004 ∧
  (fmhaParsedAt 1543).bind parseTlaBlock2dPlain = some load1543

theorem fmha_phys_summary : FmhaPhysSummary :=
  ⟨readA16_writeWindow, readB16_writeWindow, parseLoad1004, parseLoad1543⟩

/-- The PV V loads at PCs 1401/1402 feed all four B bases. -/
def FmhaVLoadSummary : Prop :=
  (fmhaParsedAt 1401).bind parseTlaBlock2dPlain = some load1401 ∧
  (fmhaParsedAt 1402).bind parseTlaBlock2dPlain = some load1402

theorem fmha_vload_summary : FmhaVLoadSummary :=
  ⟨parseLoad1401, parseLoad1402⟩

/-- The V window `r30..r61` survives from the loads to the first PV DPAS. -/
def FmhaWindowSummary : Prop :=
  (fmhaPrefillPc.filter (fun p => 1403 ≤ p.1 ∧ p.1 ≤ 1455)).all
      (fun p => framesWindow p.2 30 62) = true ∧
  (List.range 32).all (fun i => (List.range 8).all (fun e =>
      (runFmha canonMachine pvSlice).state.regs (30 + i) e ==
        canonMachine.state.regs (30 + i) e)) = true

theorem fmha_window_summary : FmhaWindowSummary :=
  ⟨pv_vwindow_untouched, pv_vwindow_persists⟩

/-- Concrete V dataflow: BF16-1.0 values load and survive to the PV DPAS. -/
def FmhaVDataflowSummary : Prop :=
  ((List.range 16).all (fun k => (List.range 8).all (fun n =>
      readB16 (runFmha pvMachine pvLoadSlice).state.regs 46 k n == 128)) = true ∧
   (List.range 16).all (fun k => (List.range 8).all (fun n =>
      readB16 (runFmha pvMachine pvLoadSlice).state.regs 54 k n == 128)) = true) ∧
  ((List.range 16).all (fun k => (List.range 8).all (fun n =>
      readB16 (runFmha (runFmha pvMachine pvLoadSlice) pvSlice).state.regs 46 k n == 128)) = true ∧
   (List.range 16).all (fun k => (List.range 8).all (fun n =>
      readB16 (runFmha (runFmha pvMachine pvLoadSlice) pvSlice).state.regs 54 k n == 128)) = true)

theorem fmha_vdataflow_summary : FmhaVDataflowSummary :=
  ⟨pv_vload_values, pv_vload_survives⟩

/-- The Q-side A loads at PCs 992/1010/1023. -/
def FmhaALoadSummary : Prop :=
  (fmhaParsedAt 992).bind parseTlaBlock2dInstr = some load992 ∧
  (fmhaParsedAt 1010).bind parseTlaBlock2dInstr = some load1010 ∧
  (fmhaParsedAt 1023).bind parseTlaBlock2dInstr = some load1023

theorem fmha_aload_summary : FmhaALoadSummary :=
  ⟨parseLoad992, parseLoad1010, parseLoad1023⟩

/-- The QK K-tile loads at PCs 1034/1065/1078. -/
def FmhaQkBSummary : Prop :=
  (fmhaParsedAt 1034).bind parseTlaBlock2dPlain = some load1034 ∧
  (fmhaParsedAt 1065).bind parseTlaBlock2dPlain = some load1065 ∧
  (fmhaParsedAt 1078).bind parseTlaBlock2dPlain = some load1078

theorem fmha_qkb_summary : FmhaQkBSummary :=
  ⟨parseLoad1034, parseLoad1065, parseLoad1078⟩

/-- The prologue 16-register Q/K loads at PCs 125/132/139. -/
def FmhaQkAHighSummary : Prop :=
  (fmhaParsedAt 125).bind parseTlaBlock2dPlain = some load161 ∧
  (fmhaParsedAt 132).bind parseTlaBlock2dPlain = some load168 ∧
  (fmhaParsedAt 139).bind parseTlaBlock2dPlain = some load175

theorem fmha_qkah_summary : FmhaQkAHighSummary :=
  ⟨parseLoad161, parseLoad168, parseLoad175⟩

/-- The FMHA P conversion is half-up, not RNE. -/
def FmhaPConvertSummary : Prop :=
  bf16RoundHalfUp 0x3F808000 = 0x3F81 ∧
  bf16Round 0x3F808000 = 0x3F80 ∧
  bf16RoundHalfUpWord 0x3F808000 ≠ bf16RoundWord 0x3F808000

theorem fmha_pconvert_summary : FmhaPConvertSummary :=
  ⟨bf16RoundHalfUp_tie_up, bf16Round_tie_down_same_tie,
   bf16RoundHalfUp_ne_rne_tie⟩

/-- The PC-1341 add is the half-up rounding input. -/
def FmhaPMovSummary : Prop :=
  (fmhaParsedAt 1341).bind parseTlaAluInstr = some add8000 ∧
  (∀ (st st' : TlaState), tlaAluStateStep? st add8000 = some st' →
    bf16RoundHalfUp (st.regs 37 0) = (st'.regs 38 0 >>> 16).truncate 16)

theorem fmha_pmov_summary : FmhaPMovSummary :=
  ⟨parseAdd8000, add8000_rounds⟩

/-- The 16-bit word view used by the P packing moves. -/
def FmhaWordViewSummary : Prop :=
  (∀ (rf : RegFile) (r w : Nat) (v : Word), v &&& 0xFFFF = v →
    wordAt (setWord rf r w v) r w = v) ∧
  (∀ (rf : RegFile) (r w r' w' : Nat) (v : Word),
    r' ≠ r ∨ w' / 2 ≠ w / 2 →
    wordAt (setWord rf r w v) r' w' = wordAt rf r' w')

theorem fmha_wordview_summary : FmhaWordViewSummary :=
  ⟨wordAt_setWord_same, wordAt_setWord_frame⟩

/-- Packing and splitting two 32-bit words into one 64-bit word. -/
def FmhaWordPackSummary : Prop :=
  (∀ lo hi : Word, packWords lo hi = hi ++ lo) ∧
  (∀ lo hi : Word, (packWords lo hi).truncate 32 = lo) ∧
  (∀ lo hi : Word, ((packWords lo hi) >>> 32).truncate 32 = hi) ∧
  (∀ v : Addr, packWords (v.truncate 32) ((v >>> 32).truncate 32) = v)

theorem fmha_wordpack_summary : FmhaWordPackSummary :=
  ⟨packWords_eq_append, packWords_truncate, packWords_shift_truncate, packWords_id⟩

/-- The workgroup/Q-tile and KV-tile scheduler enumeration. -/
def FmhaSchedulerSummary : Prop :=
  (∀ (batchCount headCount qBlockCount : Nat) (w : FmhaWorkgroup),
    w ∈ fmhaWorkgroups batchCount headCount qBlockCount ↔
      w.batch < batchCount ∧ w.head < headCount ∧ w.qBlock < qBlockCount) ∧
  (∀ batchCount headCount qBlockCount : Nat,
    (fmhaWorkgroups batchCount headCount qBlockCount).length =
      batchCount * (headCount * qBlockCount)) ∧
  (∀ (kvTileCount i : Nat), i ∈ fmhaKvTiles kvTileCount ↔ i < kvTileCount) ∧
  (∀ kvTileCount : Nat, (fmhaKvTiles kvTileCount).length = kvTileCount) ∧
  (∀ qBlocks vBlocks heads z y x : Nat,
    let c := fmhaIndividualCoord qBlocks vBlocks heads z y x
    c.batch * heads + c.head = z) ∧
  (∀ qBlocks vBlocks heads batchCount z y x : Nat,
    0 < heads → x < vBlocks → y < qBlocks → z < batchCount * heads →
      let c := fmhaIndividualCoord qBlocks vBlocks heads z y x
      c.vBlock < vBlocks ∧ c.qBlock < qBlocks ∧ c.head < heads ∧
        c.batch < batchCount)

theorem fmha_scheduler_summary : FmhaSchedulerSummary :=
  ⟨mem_fmhaWorkgroups, fmhaWorkgroups_length, mem_fmhaKvTiles,
    fmhaKvTiles_length, fmhaIndividualCoord_batch_head,
    fmhaIndividualCoord_bounds⟩

/-- The scheduler's KV-tile count is the decoded loop bound. -/
def FmhaKvLoopSummary : Prop :=
  (∀ seqKv : Nat, fmhaKvTileCount seqKv = seqKv / 32) ∧
  (∀ seqKv : Word, (seqKv >>> 5).toNat = fmhaKvTileCount seqKv.toNat) ∧
  (∀ (st st' : TlaState), tlaAluStateStep? st fmhaLoopBound = some st' →
    (st'.regs 2 2).toNat = fmhaKvTileCount (st.regs 1 14).toNat) ∧
  (fmhaKvTileCount 256 = 8 ∧ fmhaKvTileCount 512 = 16 ∧
    fmhaKvTileCount 1024 = 32)

theorem fmha_kvloop_summary : FmhaKvLoopSummary :=
  ⟨fmhaKvTileCount_eq_div, fmhaKvTileCount_word, fmhaLoopBound_kvTileCount,
    fmhaKvTileCount_samples⟩

/-- Closed value coverage of the 272-word A window. -/
def FmhaAWindowClosedSummary : Prop :=
  residualValueWords = awindowResidual ∧
  ((List.range 272).filter valueCoveredClosed).length = 264 ∧
  (List.range 272).all (fun i =>
    valueCoveredClosed i || decide (addDepth i == 0)) = true

theorem fmha_awindowclosed_summary : FmhaAWindowClosedSummary :=
  ⟨residualValueWords_eq, valueCoveredClosed_count, awindow_value_or_load_closed⟩

/-- The concrete scheduler instance for the hardware-tested 256x256 shape. -/
def FmhaScheduler256Summary : Prop :=
  fmhaWorkgroups 1 1 1 = [⟨0, 0, 0⟩] ∧
  fmhaKvTiles 8 = [0, 1, 2, 3, 4, 5, 6, 7] ∧
  fmhaIndividualCoord 1 1 1 0 0 0 = ⟨0, 0, 0, 0⟩

theorem fmha_scheduler256_summary : FmhaScheduler256Summary :=
  fmha_scheduler_256

/-- The persistent prefill scheduler's batch-head split and KV-slice bounds. -/
def FmhaPersistentSchedulerSummary : Prop :=
  (∀ (qBlock vBlock heads batchHead : Nat),
    (fmhaPersistentCoord qBlock vBlock heads batchHead).batch * heads +
        (fmhaPersistentCoord qBlock vBlock heads batchHead).head = batchHead) ∧
  (∀ (qBlock vBlock heads batchCount batchHead : Nat), 0 < heads →
    batchHead < batchCount * heads →
      (fmhaPersistentCoord qBlock vBlock heads batchHead).head < heads ∧
        (fmhaPersistentCoord qBlock vBlock heads batchHead).batch < batchCount) ∧
  (∀ (computed budget localK : Nat), computed ≤ localK →
    let r := fmhaKvSlice computed budget localK
    r.1.start ≤ r.1.stop ∧ r.1.stop ≤ localK ∧
      (r.1.stop = localK ∨ r.2 = 0)) ∧
  (∀ wg blocksPerWg localK : Nat,
    fmhaNumComputedBlocks wg blocksPerWg localK =
      wg * blocksPerWg - fmhaStartBatchHead wg blocksPerWg localK * localK) ∧
  (∀ wg blocksPerWg localK : Nat, 0 < localK →
    fmhaNumComputedBlocks wg blocksPerWg localK < localK) ∧
  (∀ wg blocksPerWg localK : Nat, 0 < localK →
    let c := fmhaNumComputedBlocks wg blocksPerWg localK
    let r := fmhaKvSlice c blocksPerWg localK
    r.1.start ≤ r.1.stop ∧ r.1.stop ≤ localK ∧
      (r.1.stop = localK ∨ r.2 = 0))

theorem fmha_persistent_scheduler_summary : FmhaPersistentSchedulerSummary := by
  refine ⟨fmhaPersistentCoord_batch_head, ?_, fmhaKvSlice_bounds,
    fmhaNumComputedBlocks_eq_sub, fmhaNumComputedBlocks_lt,
    fmhaNumComputedBlocks_slice_bounds⟩
  intro qBlock vBlock heads batchCount batchHead hh hb
  exact ⟨fmhaPersistentCoord_head_lt qBlock vBlock heads batchHead hh,
    fmhaPersistentCoord_batch_lt qBlock vBlock heads batchCount batchHead hh hb⟩

/-- Consequences of the remaining assembly-to-scheduler launch bridge. -/
def FmhaLaunchBridgeSummary : Prop :=
  (∀ (st : TlaState) (wg blocksPerWg localK : Nat),
    FmhaLaunchBridge st wg blocksPerWg localK →
      (st.regs 1 10).toNat = fmhaNumComputedBlocks wg blocksPerWg localK ∧
      (st.regs 1 10).toNat < localK ∧
      (st.regs 1 14).toNat = localK ∧
      ((st.regs 1 14) >>> 5).toNat = fmhaKvTileCount localK)

theorem fmha_launchbridge_summary : FmhaLaunchBridgeSummary := by
  intro st wg blocksPerWg localK h
  exact ⟨fmhaLaunchBridge_counter_toNat st wg blocksPerWg localK h,
    fmhaLaunchBridge_counter_lt st wg blocksPerWg localK h,
    fmhaLaunchBridge_bound_toNat st wg blocksPerWg localK h,
    fmhaLaunchBridge_kvTileCount st wg blocksPerWg localK h⟩

/-- Consequences of the dumped Individual-scheduler zero-start bridge. -/
def FmhaIndividualLaunchBridgeSummary : Prop :=
  (∀ (st : TlaState) (localK : Nat),
    FmhaIndividualLaunchBridge st localK →
      (st.regs 1 10).toNat = 0 ∧
      (st.regs 1 14).toNat = localK ∧
      ((st.regs 1 14) >>> 5).toNat = fmhaKvTileCount localK)

theorem fmha_individual_launchbridge_summary : FmhaIndividualLaunchBridgeSummary := by
  intro st localK h
  exact ⟨fmhaIndividualLaunchBridge_counter st localK h,
    fmhaIndividualLaunchBridge_bound st localK h,
    fmhaIndividualLaunchBridge_kvTileCount st localK h⟩

/-- The first prologue writes to the launch counter and bound registers. -/
def FmhaLaunchFirstWritesSummary : Prop :=
  (fmhaParsedAt 24).bind parseTlaAluInstr = some fmhaCounterNot ∧
  (fmhaParsedAt 26).bind parseTlaAluInstr = some fmhaBoundAdd ∧
  (∀ (st st1 st2 : TlaState),
    tlaAluStateStep? st fmhaCounterNot = some st1 →
    tlaAluStateStep? st1 fmhaBoundAdd = some st2 →
      st2.regs 1 14 = ~~~ (st.regs 6 6) + st.regs 10 7)

theorem fmha_launchfirstwrites_summary : FmhaLaunchFirstWritesSummary :=
  ⟨parseFmhaCounterNot, parseFmhaBoundAdd, fmhaCounterBound_first⟩

/-- The Individual-path problem-shape inputs and the cache-tile loop entry. -/
def FmhaLaunchEntrySummary : Prop :=
  fmhaCacheTileCount 0 = 0 ∧ fmhaCacheTileCount 32 = 1 ∧
    fmhaCacheTileCount 33 = 2 ∧ fmhaCacheTileCount 256 = 8 ∧
  (∀ (st st1 st2 st3 st4 st5 : TlaState) (seqKv seqKvCache : Nat),
    FmhaIndividualInputs st seqKv seqKvCache →
    tlaAluStateStep? st fmhaBoundFinal = some st1 →
    tlaAluStateStep? st1 fmhaCacheRound = some st2 →
    tlaAluStateStep? st2 fmhaCacheShift = some st3 →
    st4 = fmhaEntrySel.step st3 →
    tlaAluStateStep? st4 fmhaEntryDelta = some st5 →
      FmhaIndividualLoopBridge st5 seqKv seqKvCache) ∧
  (∀ (st : TlaState) (seqKv : Nat),
    FmhaIndividualLoopBridge st seqKv 0 → 0 < seqKv → seqKv < 2 ^ 32 →
      FmhaIndividualLaunchBridge st seqKv) ∧
  (fmhaParsedAt 477).bind parseTlaAluInstr = some fmhaCacheRound ∧
  (fmhaParsedAt 482).bind parseTlaAluInstr = some fmhaCacheShift ∧
  (fmhaParsedAt 487).bind parseTlaSelInstr = some fmhaEntrySel ∧
  (fmhaParsedAt 492).bind parseTlaAluInstr = some fmhaEntryDelta

theorem fmha_launch_entry_summary : FmhaLaunchEntrySummary :=
  ⟨fmhaCacheTileCount_samples.1, fmhaCacheTileCount_samples.2.1,
    fmhaCacheTileCount_samples.2.2.1, fmhaCacheTileCount_samples.2.2.2,
    fmhaIndividualInputs_entry, fmhaIndividualLoopBridge_zeroCache,
    parseFmhaCacheRound, parseFmhaCacheShift, parseFmhaEntrySel, parseFmhaEntryDelta⟩

/-- The zero cache-relative start takes the `_0_030` branch. -/
def FmhaStartBranchSummary : Prop :=
  (fmhaParsedAt 496).bind parseTlaCmpInstr = some fmhaStartCmp ∧
  (fmhaParsedAt 503).bind parseTlaJmpInstr = some fmhaStartJmp ∧
  fmhaLabelPc "_0_030" = some 577 ∧
  fmhaLabelPc "_0_031" = some 504 ∧
  (∀ (st st' : TlaState) (seqKv seqKvCache : Nat),
    FmhaIndividualLoopBridge st seqKv seqKvCache →
    TlaCmp.step st fmhaStartCmp = st' →
      (parseTlaCond fmhaStartJmp.predicate).taken st' = true)

theorem fmha_start_branch_summary : FmhaStartBranchSummary :=
  ⟨parseFmhaStartCmp, parseFmhaStartJmp, fmhaStartJmp_target, fmhaSkippedBlock,
    fmhaStartBranch⟩

/-- The Q-tile early guard passes for valid Individual coordinates. -/
def FmhaQGuardSummary : Prop :=
  (fmhaParsedAt 42).bind parseTlaAluInstr = some fmhaQGuardShift ∧
  (fmhaParsedAt 43).bind parseTlaCmpInstr = some fmhaQGuardCmp ∧
  (fmhaParsedAt 44).bind parseTlaJmpInstr = some fmhaQGuardJmp ∧
  fmhaLabelPc "_0_025" = some 1957 ∧ fmhaLabelPc "_0_026" = some 45 ∧
  (∀ (st st1 st2 : TlaState) (qBlock qBlocks seqLenQo : Nat),
    FmhaQGuardInputs st qBlock qBlocks seqLenQo →
    tlaAluStateStep? st fmhaQGuardShift = some st1 →
    TlaCmp.step st1 fmhaQGuardCmp = st2 →
      st2.flags 1 1 ≠ 0 ∧
        (parseTlaCond fmhaQGuardJmp.predicate).taken st2 = false)

theorem fmha_q_guard_summary : FmhaQGuardSummary :=
  ⟨parseFmhaQGuardShift, parseFmhaQGuardCmp, parseFmhaQGuardJmp,
    fmhaQGuard_targets.1, fmhaQGuard_targets.2, fmhaQGuard_passes⟩

/-- The one-head launch path reaches the Q guard, which passes. -/
def FmhaQBlockSummary : Prop :=
  (fmhaParsedAt 20).bind parseTlaCmpInstr = some fmhaHeadsCmp ∧
  (fmhaParsedAt 27).bind parseTlaAluInstr = some fmhaDivMacl ∧
  (fmhaParsedAt 28).bind parseTlaAluInstr = some fmhaDivAdd ∧
  (fmhaParsedAt 31).bind parseTlaMovInstr = some fmhaDivMov ∧
  fmhaLabelPc "_0_024" = some 41 ∧
  (∀ (st st1 st2 st3 st4 st5 st6 st7 st8 : TlaState)
      (qBlocks seqLenQo y : Nat),
    FmhaQBlockInputs st qBlocks seqLenQo y →
    TlaCmp.step st fmhaHeadsCmp = st1 →
    tlaAluStateStep? st1 fmhaCounterNot = some st2 →
    tlaAluStateStep? st2 fmhaBoundAdd = some st3 →
    tlaAluStateStep? st3 fmhaDivMacl = some st4 →
    tlaAluStateStep? st4 fmhaDivAdd = some st5 →
    st6.regs = tlaMovStep st5.regs fmhaDivMov →
    tlaAluStateStep? st6 fmhaQGuardShift = some st7 →
    TlaCmp.step st7 fmhaQGuardCmp = st8 →
      st8.flags 1 1 ≠ 0 ∧
        (parseTlaCond fmhaQGuardJmp.predicate).taken st8 = false)

theorem fmha_q_block_summary : FmhaQBlockSummary :=
  ⟨parseFmhaHeadsCmp, parseFmhaDivMacl, parseFmhaDivAdd, parseFmhaDivMov,
    fmhaPathAJmp_target, fmhaQGuard_from_inputs⟩

/-- A non-empty zero-start KV loop enters the body at `_0_032`. -/
def FmhaPreLoopSummary : Prop :=
  (fmhaParsedAt 580).bind parseTlaAluInstr = some fmhaPreLoopBound ∧
  (fmhaParsedAt 583).bind parseTlaCmpInstr = some fmhaPreLoopCmp ∧
  (fmhaParsedAt 588).bind parseTlaJmpInstr = some fmhaPreLoopJmp ∧
  fmhaLabelPc "_0_032" = some 773 ∧
  (∀ (st st1 st2 : TlaState) (seqKv : Nat),
    FmhaIndividualLoopBridge st seqKv 0 → 32 ≤ seqKv → seqKv < 2 ^ 32 →
    tlaAluStateStep? st fmhaPreLoopBound = some st1 →
    TlaCmp.step st1 fmhaPreLoopCmp = st2 →
      st2.flags 0 0 ≠ 0 ∧
        (parseTlaCond fmhaPreLoopJmp.predicate).taken st2 = true)

theorem fmha_pre_loop_summary : FmhaPreLoopSummary :=
  ⟨parseFmhaPreLoopBound, parseFmhaPreLoopCmp, parseFmhaPreLoopJmp,
    fmhaPreLoop_target, fmhaPreLoop_enters⟩

/-- The prologue zero-fill covers the full accumulator fragment. -/
def FmhaZeroFillSummary : Prop :=
  (fmhaZeroFillMoves 773 959).length = 144 ∧
  fmhaZeroFillRegs = 4 :: (List.range 128).map (fun i => 74 + i) ∧
  (List.range 128).all (fun i => fmhaZeroFillRegs.contains (74 + i)) = true ∧
  (∀ (rf : RegFile) (g : Grf) (j : Nat), g.hstride = 1 →
    g.row * 8 + g.col ≤ j → j < g.row * 8 + g.col + 16 →
      tlaMovStep rf ⟨⟨16, 0, true⟩, .reg g, .imm 0 .ud⟩ g.num j = 0#32)

theorem fmha_zero_fill_summary : FmhaZeroFillSummary :=
  ⟨fmhaZeroFill_count, fmhaZeroFill_regs, fmhaZeroFill_accCovered,
    fun rf g j hs hb hj => tlaMovStep_zero16 rf g j hs hb hj⟩

/-- The straight-line prologue zeroes the full accumulator fragment. -/
def FmhaZeroFillRunSummary : Prop :=
  fmhaPrologueJumpCount = 0 ∧ fmhaPrologueAfter.isSome = true ∧
    fmhaPrologueZeroLanes = true

theorem fmha_zero_fill_run_summary : FmhaZeroFillRunSummary :=
  ⟨fmhaPrologueSlice_noJumps, fmhaPrologueAfter_some, fmhaZeroFill_run⟩

/-- The masked-score select keeps the score or writes minus infinity. -/
def FmhaMaskSummary : Prop :=
  (fmhaParsedAt 1169).bind parseTlaCmpInstr = some fmhaMaskCmp ∧
  (fmhaParsedAt 1170).bind parseTlaSelInstr = some fmhaMaskSel ∧
  (∀ (st st' : TlaState),
    TlaCmp.step st fmhaMaskCmp = st' → fmhaMaskCmp.holds st = true →
      (fmhaMaskSel.step st').acc 0 0 = st.regs 2 2) ∧
  (∀ (st st' : TlaState),
    TlaCmp.step st fmhaMaskCmp = st' → fmhaMaskCmp.holds st = false →
      (fmhaMaskSel.step st').acc 0 0 = (4286578688 : Word))

theorem fmha_mask_summary : FmhaMaskSummary :=
  ⟨parseFmhaMaskCmp, parseFmhaMaskSel,
    fun st st' hcmp h => fmhaMask_keep st st' hcmp h,
    fun st st' hcmp h => fmhaMask_kill st st' hcmp h⟩

/-- The mask broadcast covers the 32 score registers r42-r73. -/
def FmhaMaskApplySummary : Prop :=
  ((fmhaPrefillPc.filter (fun p => 1171 ≤ p.1 ∧ p.1 ≤ 1202)).filterMap
    (fun p => fmhaMaskApplyReg p.2)).length = 32 ∧
  fmhaMaskApplyRegs = (List.range 32).map (fun i => 42 + i) ∧
  (fmhaParsedAt 1171).bind parseTlaSelInstr = some (fmhaMaskApplySel 66) ∧
  (∀ (st : TlaState) (reg : Nat),
    (st.regs reg 0).toInt ≤ (st.acc 0 0).toInt →
      TlaSel.value st (fmhaMaskApplySel reg) 0 = st.regs reg 0) ∧
  (∀ (st : TlaState) (reg : Nat),
    (st.acc 0 0).toInt ≤ (st.regs reg 0).toInt →
      TlaSel.value st (fmhaMaskApplySel reg) 0 = st.acc 0 0)

theorem fmha_mask_apply_summary : FmhaMaskApplySummary :=
  ⟨fmhaMaskApply_count, fmhaMaskApply_regs, parseFmhaMaskApply,
    fun st reg h => fmhaMaskApplySel_keep st reg h,
    fun st reg h => fmhaMaskApplySel_takeMask st reg h⟩

/-- The row max and running max selects. -/
def FmhaRowMaxSummary : Prop :=
  (fmhaParsedAt 1266).bind parseTlaSelInstr = some fmhaRowMaxSel ∧
  (fmhaParsedAt 1268).bind parseTlaSelInstr = some fmhaRunningMaxSel ∧
  ((fmhaPrefillPc.filter (fun p => 1204 ≤ p.1 ∧ p.1 ≤ 1236)).filterMap
    (fun p => fmhaPairMaxReg p.2)).length = 16 ∧
  fmhaPairMaxRegs = (List.range 16).map (fun i => 26 + i) ∧
  (∀ (st : TlaState), (st.regs 7 0).toInt ≥ (st.regs 4 0).toInt →
    TlaSel.value st fmhaRowMaxSel 0 = st.regs 7 0) ∧
  (∀ (st : TlaState), (st.regs 251 0).toInt ≥ (st.acc 0 0).toInt →
    TlaSel.value st fmhaRunningMaxSel 0 = st.regs 251 0)

theorem fmha_row_max_summary : FmhaRowMaxSummary :=
  ⟨parseFmhaRowMaxSel, parseFmhaRunningMaxSel, fmhaPairMax_count,
    fmhaPairMax_regs, fun st h => fmhaRowMaxSel_ge st h,
    fun st h => fmhaRunningMaxSel_ge st h⟩

/-- The final sum and reciprocal. -/
def FmhaSumInvSummary : Prop :=
  (fmhaParsedAt 1773).bind parseTlaAluInstr = some fmhaSumFinal ∧
  (fmhaParsedAt 1774).bind parseTlaMath = some fmhaSumInv ∧
  (∀ (st : TlaState), ∃ st',
    tlaAluStateStep? st fmhaSumFinal = some st' ∧
      st'.regs 4 0 = st.regs 7 0 + st.regs 4 0) ∧
  (∀ (model : MufuModel) (rf : RegFile) (i : Nat), i < 16 →
    TlaMath.step model rf fmhaSumInv 4 i = model.invFun (rf 4 i))

theorem fmha_sum_inv_summary : FmhaSumInvSummary :=
  ⟨parseFmhaSumFinal, parseFmhaSumInv, fmhaSumFinal_value,
    fun model rf i hi => fmhaSumInv_step model rf i hi⟩

/-- The epilogue normalization by the reciprocal. -/
def FmhaEpilogueNormSummary : Prop :=
  (fmhaParsedAt 1777).bind parseTlaAluPlain = some fmhaNormMul ∧
  (∀ (st : TlaState) (k : Nat), k < 16 → ∃ st',
    tlaAluStateStep? st fmhaNormMul = some st' ∧
      st'.regs 218 k = st.regs 74 k * st.regs 4 0) ∧
  ((fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1880)).filterMap
    (fun p => fmhaNormMulDst p.2)).length = 76 ∧
  fmhaNormDsts = (List.range 52).map (fun i => 7 + i) ++
    (List.range 24).map (fun i => 202 + i)

theorem fmha_epilogue_norm_summary : FmhaEpilogueNormSummary :=
  ⟨parseFmhaNormMul, fmhaNormMul_value, fmhaNorm_count, fmhaNorm_dsts⟩

/-- The epilogue O stores (16 window stores). -/
def FmhaOStoreSummary : Prop :=
  (fmhaParsedAt 1787).bind parseTlaBlock2dPlainStore = some store1787 ∧
  fmhaOStoreRegs.length = 16 ∧
  fmhaOStoreRegs =
    ["r218:8", "r210:8", "r202:8", "r7:8", "r15:8", "r23:8", "r31:8",
     "r39:8", "r47:8", "r55:8", "r63:8", "r71:8", "r79:8", "r87:8",
     "r95:8", "r103:8"] ∧
  (∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
      (b : TlaBlock2d) (p : TlaState × TlaMem),
    tlaBlock2dStoreW? st mem bti ⟨218, 8⟩ b = some p →
    ∀ (a : TlaAddr), parseTlaAddr b.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
    b.exec.elementActive (row * 8 + col) = true →
      p.2.loadTile (a.effAddr st bti) (row * 8 + col) =
        readTileC st.regs 218 row col)

theorem fmha_o_store_summary : FmhaOStoreSummary :=
  ⟨parseStore1787, fmhaOStore_count, fmhaOStore_regs,
    fun st mem bti b p h a hp row col hr hc ha =>
      store218_readTileC st mem bti b p h a hp row col hr hc ha⟩

/-- The first O store writes the normalized accumulator element. -/
def FmhaOStoreValueSummary : Prop :=
  (∀ (st : TlaState) (dst src rec k : Nat), k < 16 → ∃ st',
    tlaAluStateStep? st (fmhaNormMulAt dst src rec) = some st' ∧
      st'.regs dst k = st.regs src k * st.regs rec 0) ∧
  (∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
      (b : TlaBlock2d) (p : TlaState × TlaMem),
    tlaBlock2dStoreW? st mem bti ⟨218, 8⟩ b = some p →
    ∀ (a : TlaAddr), parseTlaAddr b.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
    b.exec.elementActive (row * 8 + col) = true →
    st.regs (218 + row) col = st.regs (74 + row) col * st.regs (4 + row) 0 →
      p.2.loadTile (a.effAddr st bti) (row * 8 + col) =
        st.regs (74 + row) col * st.regs (4 + row) 0)

theorem fmha_o_store_value_summary : FmhaOStoreValueSummary :=
  ⟨fun st dst src rec k hk => fmhaNormMulAt_value st dst src rec k hk,
    fun st mem bti b p h a hp row col hr hc ha hn =>
      store1787_norm_value st mem bti b p h a hp row col hr hc ha hn⟩

/-- The generic eight-register output store window. -/
def FmhaOStoreAllSummary : Prop :=
  (∀ (base row col : Nat), col < 8 →
    (⟨base, 8⟩ : TlaWindow).laneReg (row * 8 + col) = base + row) ∧
  (∀ (base : Nat) (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
      (b : TlaBlock2d) (p : TlaState × TlaMem),
    tlaBlock2dStoreW? st mem bti ⟨base, 8⟩ b = some p →
    ∀ (a : TlaAddr), parseTlaAddr b.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
    b.exec.elementActive (row * 8 + col) = true →
      p.2.loadTile (a.effAddr st bti) (row * 8 + col) =
        readTileC st.regs base row col) ∧
  (∀ (base : Nat) (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
      (b : TlaBlock2d) (p : TlaState × TlaMem),
    tlaBlock2dStoreW? st mem bti ⟨base, 8⟩ b = some p →
    ∀ (a : TlaAddr), parseTlaAddr b.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
    b.exec.elementActive (row * 8 + col) = true →
    st.regs (base + row) col = st.regs (74 + row) col →
      p.2.loadTile (a.effAddr st bti) (row * 8 + col) =
        st.regs (74 + row) col)

theorem fmha_o_store_all_summary : FmhaOStoreAllSummary :=
  ⟨fun base row col hc => laneReg_window base row col hc,
    fun base st mem bti b p h a hp row col hr hc ha =>
      storeWindow_readTileC base st mem bti b p h a hp row col hr hc ha,
    fun base st mem bti b p h a hp row col hr hc ha hn =>
      storeWindow_norm_value base st mem bti b p h a hp row col hr hc ha hn⟩

/-- The first LSE log and its MufuModel value. -/
def FmhaLseLogSummary : Prop :=
  (lseParsedAt 1946).bind parseTlaMath = some lseLog ∧
  (lsePc.filter (fun p => match parseTlaMath p.2 with
    | some m => m.op = .log | none => false)).length = 16 ∧
  (∀ (model : MufuModel) (rf : RegFile),
    TlaMath.step model rf lseLog 2 4 = model.logFun (rf 2 2))

theorem fmha_lse_log_summary : FmhaLseLogSummary :=
  ⟨parseLseLog, lse_log_count, fun model rf => lseLog_value model rf⟩

/-- The final LSE store writes the r3 LSE values. -/
def FmhaLseStoreSummary : Prop :=
  (lseParsedAt 2683).bind parseTlaBlock2dPlainStore = some lseStore ∧
  (∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
      (b : TlaBlock2d) (p : TlaState × TlaMem),
    tlaBlock2dStoreW? st mem bti ⟨3, 1⟩ b = some p →
    ∀ (a : TlaAddr), parseTlaAddr b.addr = some a →
    ∀ (col : Nat), col < 8 →
    b.exec.elementActive col = true →
      p.2.loadTile (a.effAddr st bti) col = readTileC st.regs 3 0 col)

theorem fmha_lse_store_summary : FmhaLseStoreSummary :=
  ⟨parseLseStore, fun st mem bti b p h a hp col hc ha =>
    store3_readTileC st mem bti b p h a hp col hc ha⟩

/-- The LSE input reciprocal. -/
def FmhaLseInvSummary : Prop :=
  (lseParsedAt 1940).bind parseTlaMath = some lseInv ∧
  (lsePc.filter (fun p => match parseTlaMath p.2 with
    | some m => m.op = .inv | none => false)).length = 17 ∧
  (∀ (model : MufuModel) (rf : RegFile),
    TlaMath.step model rf lseInv 2 2 = model.invFun (rf 4 0))

theorem fmha_lse_inv_summary : FmhaLseInvSummary :=
  ⟨parseLseInv, lse_inv_count, fun model rf => lseInv_value model rf⟩

/-- The LSE combination and its first store. -/
def FmhaLseMadSummary : Prop :=
  (lseParsedAt 1975).bind parseTlaAluInstr = some lseMad ∧
  (lseParsedAt 1977).bind parseTlaMovPlain = some lseMov ∧
  (lseParsedAt 1979).bind parseTlaBlock2dPlainStore = some lseStore5 ∧
  (∀ (st : TlaState), ∃ st',
    tlaAluStateStep? st lseMad = some st' ∧
      st'.regs 2 1 = st.regs 7 0 * st.regs 2 4 + st.regs 1 2) ∧
  (∀ (rf : RegFile) (col : Nat), col < 16 →
    tlaMovStep rf lseMov 5 col = rf 2 1) ∧
  (∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
      (b : TlaBlock2d) (p : TlaState × TlaMem),
    tlaBlock2dStoreW? st mem bti ⟨5, 1⟩ b = some p →
    ∀ (a : TlaAddr), parseTlaAddr b.addr = some a →
    ∀ (col : Nat), col < 8 →
    b.exec.elementActive col = true →
    st.regs 5 col = st.regs 2 1 →
      p.2.loadTile (a.effAddr st bti) col = st.regs 2 1)

theorem fmha_lse_mad_summary : FmhaLseMadSummary :=
  ⟨parseLseMad, parseLseMov, parseLseStore5, lseMad_value,
    fun rf col hc => lseMov_value rf col hc,
    fun st mem bti b p h a hp col hc ha hv =>
      lseStore5_value st mem bti b p h a hp col hc ha hv⟩

/-- Control-flow census: labels, jumps and target validity. -/
def FmhaCfgSummary : Prop :=
  fmhaJmps.length = 11 ∧ fmhaLabels.length = 19 ∧
  (fmhaJmps.filter (fun j => j.predicate ≠ "(W) jmpi")).length = 7 ∧
  fmhaJmps.all (fun j => fmhaLabels.contains j.target) = true ∧
  fmhaLabels.Nodup

theorem fmha_cfg_summary : FmhaCfgSummary :=
  ⟨fmhaJmps_length, fmhaLabels_length, fmhaJmps_predicated,
   fmhaJmp_targets_valid, fmhaLabels_nodup⟩

/-- The KV-tile loop: back edge 1684 -> label at 959, with all phases inside. -/
def FmhaLoopSummary : Prop :=
  fmhaLabelPc "_0_035" = some 959 ∧
  (fmhaParsedAt 1684).bind parseTlaJmpInstr =
    some ⟨"(W) jmpi", "_0_035"⟩ ∧
  (fmhaParsedAt 1680).bind parseTlaJmpInstr =
    some ⟨"(W&~f3.0) jmpi", "_0_034"⟩ ∧
  qkDpasPcs.all (fun pc => 959 ≤ pc && pc ≤ 1684) = true ∧
  pvDpasPcs.all (fun pc => 959 ≤ pc && pc ≤ 1684) = true ∧
  expPcs.all (fun pc => 959 ≤ pc && pc ≤ 1684) = true

theorem fmha_loop_summary : FmhaLoopSummary :=
  ⟨fmhaLoop_label_035, fmhaLoop_backedge, fmhaLoop_exit,
   fmhaLoop_qk_inside, fmhaLoop_pv_inside, fmhaLoop_exp_inside⟩

/-- The loop tail: exit iff the counter has reached the bound. -/
def FmhaLoopTailSummary : Prop :=
  (∀ st : TlaState,
    (parseTlaCond fmhaExitJmp.predicate).taken st = true ↔ st.flags 3 0 = 0) ∧
  (∀ st : TlaState, (parseTlaCond fmhaBackJmp.predicate).taken st = true) ∧
  (∀ st : TlaState,
    (parseTlaCond fmhaExitJmp.predicate).taken (TlaCmp.step st fmhaLoopCmp) = true ↔
      ¬ st.regs 1 10 < st.regs 2 2)

theorem fmha_looptail_summary : FmhaLoopTailSummary :=
  ⟨fmhaExitJmp_taken, fmhaBackJmp_taken, fmhaLoopExit_iff⟩

/-- The loop counter/bound: exit iff `(seq_kv >> 5) <= counter + 1`. -/
def FmhaLoopCounterSummary : Prop :=
  (fmhaParsedAt 1675).bind parseTlaAluInstr = some fmhaLoopInc ∧
  (fmhaParsedAt 1677).bind parseTlaAluInstr = some fmhaLoopBound ∧
  (∀ (st st1 st2 : TlaState), tlaAluStateStep? st fmhaLoopInc = some st1 →
    tlaAluStateStep? st1 fmhaLoopBound = some st2 →
    ((¬ st2.regs 1 10 < st2.regs 2 2) ↔
      (st.regs 1 14 >>> 5) ≤ st.regs 1 10 + 1))

theorem fmha_loopcounter_summary : FmhaLoopCounterSummary :=
  ⟨parseFmhaLoopInc, parseFmhaLoopBound, fmhaLoopExit_counter⟩

/-- The loop's initial tile counter comes from the prologue sum `r10.0 + r9.0`. -/
def FmhaLoopInitSummary : Prop :=
  (fmhaParsedAt 39).bind parseTlaAluInstr = some fmhaLoopInit ∧
  (∀ st : TlaState, ∃ st', tlaAluStateStep? st fmhaLoopInit = some st' ∧
    st'.regs 1 10 = st.regs 10 0 + st.regs 9 0)

theorem fmha_loopinit_summary : FmhaLoopInitSummary :=
  ⟨parseFmhaLoopInit, fmhaLoopInit_value⟩

/-- Half-ulp bound for the P rounding on the 24-bit significand. -/
def FmhaHalfUlpSummary : Prop :=
  (∀ m : BitVec 24, halfUpRoundBits m ≤ m.zeroExtend 25 + 0x8000) ∧
  (∀ m : BitVec 24, m.zeroExtend 25 ≤ halfUpRoundBits m + 0x8000) ∧
  (∀ m : BitVec 24, halfUpRoundBits m &&& 0xFFFF = 0)

theorem fmha_halfulp_summary : FmhaHalfUlpSummary :=
  ⟨halfUpRoundBits_upper, halfUpRoundBits_lower, halfUpRoundBits_low_zero⟩

/-- `join` reconvergence: 16 in the LSE dump, none in the prefill dump. -/
def FmhaJoinSummary : Prop :=
  lseJoins.length = 16 ∧
  (fmhaPrefillPc.filter (fun p => (parseTlaJoin p.2).isSome)).length = 0 ∧
  (∀ m : TlaFullMachine, ∀ ops : List String,
    tlaStep? m (.plain "join" ops) = some (m, .next))

theorem fmha_join_summary : FmhaJoinSummary :=
  ⟨lseJoins_length, fmhaJoin_count, tlaStep?_join⟩

/-- The P `:uw` repack: 16 moves per dump, exact A-window mapping, and the
DPAS A bases it feeds. -/
def FmhaWordRepackSummary : Prop :=
  prefillPWordMoves.length = 16 ∧ lsePWordMoves.length = 16 ∧
  (∀ (st : WordState) (i : Nat), i < 272 →
    pRun st prefillPWordMoveList (14 * 16 + i) = st (prefillPvATrace.getD i 0)) ∧
  prefillPvATrace.all pvASourceOK = true ∧
  pvDpas.all (fun d => d.srcA = 14 || d.srcA = 18 || d.srcA = 22 || d.srcA = 26) = true

theorem fmha_wordrepack_summary : FmhaWordRepackSummary :=
  ⟨prefillPWordMoves_length, lsePWordMoves_length, pRun_prefillPvA,
   prefillPvATrace_rounded, pvDpas_srcA_repx⟩

/-- The dispatcher executes the sixteen real repack instructions as the
`pRunReg` word-move block. -/
def FmhaWordExecSummary : Prop :=
  (∀ (m : TlaFullMachine),
    (runFmha m prefillPWordInstrs).state.regs = pRunReg m.state.regs prefillPWordMoveList) ∧
  (∀ (m : TlaFullMachine) (i : Nat), i < 272 →
    gWordAt (runFmha m prefillPWordInstrs).state.regs (14 * 16 + i) =
      gWordAt m.state.regs (prefillPvATrace.getD i 0)) ∧
  (∀ (i : TlaInstr) (wm : PWordMove),
    parsePWordMove i = some wm → classifyOp i = .wordMov wm)

theorem fmha_wordexec_summary : FmhaWordExecSummary :=
  ⟨runFmha_prefillPWord, runFmha_prefillPvA, classifyOp_wordMov⟩

/-- The repacked dwords read through the physical A layout. -/
def FmhaWordAReadSummary : Prop :=
  (∀ (rf : RegFile) (d : Nat), d < 136 →
    pRepackDword rf d =
      packBf16Words (gWordAt rf (prefillPvATrace.getD (2 * d) 0))
        (gWordAt rf (prefillPvATrace.getD (2 * d + 1) 0))) ∧
  (∀ (rf : RegFile) (b m k : Nat), 14 ≤ b + m → b + m ≤ 30 → k < 16 →
    readA16 (pRunReg rf prefillPWordMoveList) b m k =
      bf16Half (pRepackDword rf (8 * (b + m - 14) + k / 2)) k) ∧
  (([14, 18, 22].all (fun b => (List.range 8).all (fun m => b + m ≤ 30)) &&
    (List.range 5).all (fun m => 26 + m ≤ 30)) = true)

theorem fmha_wordaread_summary : FmhaWordAReadSummary :=
  ⟨pRepackDword_eq, readA16_pRunReg, pvA_rows_in_window⟩

/-- The first PV atom over the repacked A window and the untouched V window. -/
def FmhaWordPvSummary : Prop :=
  pvDpas.head? = some pvFirst ∧
  (∀ (rf : RegFile) (d : FmhaDpas) (m n : Nat),
    14 ≤ d.srcA + m → d.srcA + m ≤ 30 → 31 ≤ d.srcB →
    physSlab (pRunReg rf prefillPWordMoveList) d m n =
      dpasSlab 16
        (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
        (fun k n' => readB16 rf d.srcB k n') m n) ∧
  (∀ (rf : RegFile) (m n : Nat), m < 8 → n < 8 →
    physSlab (pRunReg rf prefillPWordMoveList) pvFirst m n =
      dpasSlab 16
        (fun k m' => bf16Half (packBf16Words
          (gWordAt rf (prefillPvATrace.getD (2 * (8 * (22 + m' - 14) + k / 2)) 0))
          (gWordAt rf (prefillPvATrace.getD
            (2 * (8 * (22 + m' - 14) + k / 2) + 1) 0))) k)
        (fun k n' => readB16 rf 54 k n') m n)

theorem fmha_wordpv_summary : FmhaWordPvSummary :=
  ⟨pvFirst_head, physSlab_pRunReg, pvFirst_physSlab_table⟩

/-- Every PV atom's four-register A window lies in the surviving repack
window, and the B split is 24 above the block plus 8 at the loaded window. -/
def FmhaWordPvAllSummary : Prop :=
  (∀ d ∈ pvDpas, d.srcA = 14 ∨ d.srcA = 18 ∨ d.srcA = 22 ∨ d.srcA = 26) ∧
  (∀ d ∈ pvDpas, ∀ m < 4, 14 ≤ d.srcA + m ∧ d.srcA + m ≤ 29) ∧
  (∀ (rf : RegFile) (d : FmhaDpas) (m k : Nat), d ∈ pvDpas → m < 4 → k < 16 →
    readA16 (pRunReg rf prefillPWordMoveList) d.srcA m k =
      bf16Half (pRepackDword rf (8 * (d.srcA + m - 14) + k / 2)) k) ∧
  (pvDpas.filter (fun d => 31 ≤ d.srcB)).length = 24 ∧
  (pvDpas.filter (fun d => d.srcB = 30)).length = 8

theorem fmha_wordpvall_summary : FmhaWordPvAllSummary :=
  ⟨pvDpas_srcA_mem, pvDpas_A_in_window,
   (fun rf d m k hd hm hk => readA16_pvDpas rf d hd m k hm hk), pvDpas_B_above, pvDpas_B30⟩

/-- The repack reads only registers covered by the 32 half-up add windows. -/
def FmhaWordHalfUpSummary : Prop :=
  prefillHalfUpAdds.length = 32 ∧
  ((List.range 45).all (fun r =>
    decide ((decide (7 ≤ r) && decide (r ≤ 44) &&
      (!decide (27 ≤ r) || decide (30 ≤ r))) = true →
      pAddCovers prefillHalfUpAddList r = true))) = true ∧
  prefillPvATrace.all (fun g => pAddCovers prefillHalfUpAddList (g / 16)) = true

theorem fmha_wordhalfup_summary : FmhaWordHalfUpSummary :=
  ⟨prefillHalfUpAdds_length, prefillHalfUpAdds_cover, prefillPvATrace_halfUp⟩

/-- The eight B=30 PV atoms read the V window restored at PC 1402. -/
def FmhaWordPv30Summary : Prop :=
  ((List.range 16).all (fun k => (List.range 8).all (fun n =>
      readB16 (runFmha pvMachine pvLoadSlice).state.regs 30 k n == 128)) = true) ∧
  ((List.range 16).all (fun k => (List.range 8).all (fun n =>
      readB16 (runFmha (runFmha pvMachine pvLoadSlice) pvSlice).state.regs 30 k n == 128)) = true) ∧
  ((pvDpas.filter (fun d => d.srcB = 30)).all (fun d =>
      (List.range 16).all (fun k => (List.range 8).all (fun n =>
        readB16 (runFmha (runFmha pvMachine pvLoadSlice) pvSlice).state.regs d.srcB k n == 128))) = true)

theorem fmha_wordpv30_summary : FmhaWordPv30Summary :=
  ⟨pv_vload30_values, pv_vload30_survives, pvDpas_B30_V⟩

/-- The exponent-scaled half-ulp bound and its next-binade carry. -/
def FmhaHalfUlpBinadeSummary : Prop :=
  (∀ (neg : Bool) (m : BitVec 24) (E : Nat),
    fp32Scaled neg (halfUpRoundBits m).toNat E - fp32Scaled neg m.toNat E ≤
      (2 : Int) ^ (E + 15) ∧
    fp32Scaled neg m.toNat E - fp32Scaled neg (halfUpRoundBits m).toNat E ≤
      (2 : Int) ^ (E + 15)) ∧
  (∀ (neg : Bool) (m : BitVec 24) (E : Nat), (halfUpRoundBits m).toNat = 2 ^ 24 →
    fp32Scaled neg (2 ^ 24) E - fp32Scaled neg m.toNat E ≤ (2 : Int) ^ (E + 16) ∧
    fp32Scaled neg m.toNat E - fp32Scaled neg (2 ^ 24) E ≤ (2 : Int) ^ (E + 16))

theorem fmha_halfulpbinade_summary : FmhaHalfUlpBinadeSummary :=
  ⟨fp32Scaled_halfUlp, fp32Scaled_carry⟩

/-- The FP32 word-level significand/exponent extraction and half-ulp bound. -/
def FmhaHalfUlpBitsSummary : Prop :=
  (∀ (x : Word), ((x >>> 23) &&& 0xFF) ≤ (254 : Word) →
    ((halfUpRoundBits (fpSigBV x)).toNat : Int) * (2 : Int) ^ (f32Exp x) =
      ((fpRSigBV x).toNat : Int) * (2 : Int) ^ (fpRExp x)) ∧
  (∀ (x : Word), ((x >>> 23) &&& 0xFF) ≤ (254 : Word) →
    fp32Scaled (fpNeg x) (fpRSig x) (fpRExp x) -
        fp32Scaled (fpNeg x) (fpSig x) (f32Exp x) ≤ (2 : Int) ^ (f32Exp x + 15) ∧
    fp32Scaled (fpNeg x) (fpSig x) (f32Exp x) -
        fp32Scaled (fpNeg x) (fpRSig x) (fpRExp x) ≤ (2 : Int) ^ (f32Exp x + 15))

theorem fmha_halfulpbits_summary : FmhaHalfUlpBitsSummary :=
  ⟨fp32Scaled_roundBits_eq, bf16RoundHalfUp_word_halfUlp⟩

/-- The machine `add 0x8000` step and its high-half bound. -/
def FmhaHalfUpAddSummary : Prop :=
  (∀ (st : TlaState) (dst src lane : Nat), lane < 16 →
    (tlaAluStateStep? st (add8000Instr dst src)).map (fun s' => s'.regs dst lane) =
      some (st.regs src lane + 0x8000)) ∧
  (∀ (st : TlaState) (dst src lane : Nat), lane < 16 →
    (tlaAluStateStep? st (add8000Instr dst src)).map
        (fun s' => (((s'.regs dst lane : Word) >>> 16)).truncate 16) =
      some (bf16RoundHalfUp (st.regs src lane))) ∧
  (∀ (st : TlaState) (dst src lane : Nat),
    ((st.regs src lane >>> 23) &&& 0xFF) ≤ (254 : Word) →
    fp32Scaled (fpNeg (st.regs src lane)) (fpRSig (st.regs src lane))
        (fpRExp (st.regs src lane)) -
      fp32Scaled (fpNeg (st.regs src lane)) (fpSig (st.regs src lane))
        (f32Exp (st.regs src lane)) ≤ (2 : Int) ^ (f32Exp (st.regs src lane) + 15) ∧
    fp32Scaled (fpNeg (st.regs src lane)) (fpSig (st.regs src lane))
        (f32Exp (st.regs src lane)) -
      fp32Scaled (fpNeg (st.regs src lane)) (fpRSig (st.regs src lane))
        (fpRExp (st.regs src lane)) ≤ (2 : Int) ^ (f32Exp (st.regs src lane) + 15))

theorem fmha_halfupadd_summary : FmhaHalfUpAddSummary :=
  ⟨add8000_step_value, add8000_high_eq, add8000_high_bound⟩

/-- The subnormal half-ulp bound at the `2^-150` scale. -/
def FmhaHalfUlpSubSummary : Prop :=
  (∀ (neg : Bool) (m : BitVec 24),
    fp32SubScaled neg (halfUpRoundBits m).toNat - fp32SubScaled neg m.toNat ≤
      (2 : Int) ^ 16 ∧
    fp32SubScaled neg m.toNat - fp32SubScaled neg (halfUpRoundBits m).toNat ≤
      (2 : Int) ^ 16) ∧
  (∀ (x : Word), ((x >>> 23) &&& 0xFF) = 0 →
    fp32SubScaled (fpNeg x) (halfUpRoundBits (fpSubSigBV x)).toNat -
        fp32SubScaled (fpNeg x) (fpSubSigBV x).toNat ≤ (2 : Int) ^ 16 ∧
    fp32SubScaled (fpNeg x) (fpSubSigBV x).toNat -
        fp32SubScaled (fpNeg x) (halfUpRoundBits (fpSubSigBV x)).toNat ≤
      (2 : Int) ^ 16) ∧
  (∀ neg : Bool, fp32SubScaled neg 0 = 0)

theorem fmha_halfulpsub_summary : FmhaHalfUlpSubSummary :=
  ⟨fp32SubScaled_halfUlp, bf16Subnormal_halfUlp, fp32SubScaled_zero⟩

/-- Infinity and NaN edge cases of the half-up conversion. -/
def FmhaHalfUpSpecialSummary : Prop :=
  bf16RoundHalfUp 0x7F800000 = 0x7F80 ∧
  bf16RoundHalfUp 0xFF800000 = 0xFF80 ∧
  (∀ (x : Word), ((x >>> 23) &&& 0xFF) = 0xFF →
    ((x >>> 16) &&& 0x7F) ≠ 0 → (x &&& 0x7FFFFF) < (0x7F8000 : Word) →
    ((bf16RoundHalfUp x >>> 7) &&& 0xFF) = 0xFF ∧
    (bf16RoundHalfUp x &&& 0x7F) ≠ 0) ∧
  bf16RoundHalfUp 0x7F800001 = 0x7F80 ∧
  bf16RoundHalfUp 0x7FFFFFFF = 0x8000

theorem fmha_halfupspecial_summary : FmhaHalfUpSpecialSummary :=
  ⟨bf16RoundHalfUp_posInf, bf16RoundHalfUp_negInf, bf16RoundHalfUp_nan_high,
   bf16RoundHalfUp_nan_payload_lost, bf16RoundHalfUp_nan_wrap⟩

/-- Last-writer provenance of the P slice: 264 of 272 words are half-up
results and the remaining eight are the PC 1367 load. -/
def FmhaPRepackProvSummary : Prop :=
  prefillPEvents.length = 64 ∧
  (prefillPEvents.filterMap (fun e => match e with
    | .add _ _ _ => some () | _ => none)).length = 32 ∧
  (prefillPEvents.filterMap (fun e => match e with
    | .mov _ _ _ => some () | _ => none)).length = 16 ∧
  prefillAProv.length = 272 ∧
  prefillAProv.all (fun p =>
    match p with
    | .addHigh _ _ _ => true
    | .other pc => pc == 1367
    | _ => false) = true ∧
  (prefillAProv.filter (fun p => match p with
    | .addHigh _ _ _ => true | _ => false)).length = 264 ∧
  (List.range 272).filter (fun i => match prefillAProv.getD i (.init 0 0) with
    | .other _ => true | _ => false) = [5, 34, 180, 181, 182, 183, 266, 267]

theorem fmha_prepackprov_summary : FmhaPRepackProvSummary :=
  ⟨prefillPEvents_length,
   by decide,
   by decide,
   prefillAProv_length, prefillA_prov, prefillAProv_addHigh_count,
   prefillA_other_positions⟩

/-- Coordinates of the eight non-half-up A words relative to the four A4
operand windows: six inside, two outside. -/
def FmhaPRepackProvASummary : Prop :=
  ([5, 34, 180, 181, 182, 183].map a4Coord) =
      [some (14, 0, 2, 1), some (14, 2, 1, 0), some (22, 3, 2, 0),
       some (22, 3, 2, 1), some (22, 3, 3, 0), some (22, 3, 3, 1)] ∧
  ([266, 267].map a4Coord) = [none, none] ∧
  prefillAOtherPositions.filter (fun i => (a4Coord i).isSome) =
    [5, 34, 180, 181, 182, 183]

theorem fmha_prepackprova_summary : FmhaPRepackProvASummary :=
  ⟨prefillA_A4_nonHalfUp, prefillA_outside_A4, prefillA_A4_filter⟩

/-- Sources of the 32 half-up adds: 356 initial, 140 earlier add results,
16 from the PC 1375 exponential. -/
def FmhaPRepackProvSrcSummary : Prop :=
  prefillAddIndices.length = 32 ∧
  prefillAddSourceProvs.length = 512 ∧
  (prefillAddSourceProvs.filter (fun p => match p with
    | .init _ _ => true | _ => false)).length = 356 ∧
  (prefillAddSourceProvs.filter (fun p => match p with
    | .addHigh _ _ _ => true | _ => false)).length = 140 ∧
  (prefillAddSourceProvs.filter (fun p => match p with
    | .other _ => true | _ => false)).length = 16 ∧
  (prefillAddSourceProvs.filterMap (fun p => match p with
    | .other pc => some pc | _ => none)).all (fun pc => pc == 1375) = true ∧
  ((List.range 16).map (fun lane => addSourceKind 42 lane)) =
    List.replicate 16 (.other 1375)

theorem fmha_prepackprovsrc_summary : FmhaPRepackProvSrcSummary :=
  ⟨prefillAddIndices_length, prefillAddSourceProvs_length,
   prefillAddSourceProvs_init, prefillAddSourceProvs_addHigh,
   prefillAddSourceProvs_other, prefillAddSourceProvs_other_pc, add1378_source⟩

/-- Full source census with the 1269-1335 producer block: no init sources,
140 earlier add results, 372 producer outputs. -/
def FmhaPRepackProvFullSummary : Prop :=
  prefillProducerEvents.length = 67 ∧
  prefillAllEvents.length = 131 ∧
  prefillAllAddSourceProvs.length = 512 ∧
  (prefillAllAddSourceProvs.filter (fun p => match p with
    | .init _ _ => true | _ => false)).length = 0 ∧
  (prefillAllAddSourceProvs.filter (fun p => match p with
    | .addHigh _ _ _ => true | _ => false)).length = 140 ∧
  (prefillAllAddSourceProvs.filter (fun p => match p with
    | .other _ => true | _ => false)).length = 372 ∧
  (prefillAllAddSourceProvs.filterMap (fun p => match p with
    | .other pc => some pc | _ => none)).all
      (fun pc => prefillProducerPcs.contains pc) = true

theorem fmha_prepackprovfull_summary : FmhaPRepackProvFullSummary :=
  ⟨prefillProducerEvents_length, prefillAllEvents_length,
   prefillAllAddSourceProvs_length, prefillAllAddSourceProvs_init,
   prefillAllAddSourceProvs_addHigh, prefillAllAddSourceProvs_other,
   prefillAllAddSourceProvs_pcs⟩

/-- Producer chain of the 264 A-window add sources: 82 earlier adds,
174 exp outputs, 8 mad outputs. -/
def FmhaPRepackProvChainSummary : Prop :=
  aWordSourceProvs.length = 264 ∧
  (aWordSourceProvs.filter (fun p => match p with
    | .addHigh _ _ _ => true | _ => false)).length = 82 ∧
  (aWordSourceProvs.filter (fun p => match p with
    | .other _ => true | _ => false)).length = 182 ∧
  (aWordSourceProvs.filter (fun p => match p with
    | .other pc => prefillAExpPcs.contains pc | _ => false)).length = 174 ∧
  (aWordSourceProvs.filter (fun p => match p with
    | .other pc => pc == 1313 | _ => false)).length = 8 ∧
  (aWordSourceProvs.filterMap (fun p => match p with
    | .other pc => some pc | _ => none)).all
      (fun pc => prefillAExpPcs.contains pc || pc == 1313) = true

theorem fmha_prepackprovchain_summary : FmhaPRepackProvChainSummary :=
  ⟨aWordSourceProvs_length, aWordSourceProvs_addHigh, aWordSourceProvs_other,
   aWordSourceProvs_exp, aWordSourceProvs_mad, aWordSourceProvs_pcs⟩

/-- The twelve exp producers of the A window parse to their exp forms, and
the MUFU value lemma holds. -/
def FmhaPRepackProvSpecSummary : Prop :=
  prefillAExpSpecs.length = 12 ∧
  prefillAExpSpecs.all (fun s =>
    ((fmhaParsedAt s.pc).bind parseTlaMath) == some (mkExp s.dst s.src)) = true ∧
  prefillAExpSpecs.map (fun s => s.pc) = prefillAExpPcs ∧
  (∀ (model : MufuModel) (rf : RegFile) (e : Exec) (dst : Grf) (src : TlaSrc)
      (i : Nat),
    TlaMath.value model rf ⟨.exp, e, dst, src⟩ i = model.expFun (readTlaSrc rf src i))

theorem fmha_prepackprovspec_summary : FmhaPRepackProvSpecSummary :=
  ⟨prefillAExpSpecs_length, prefillAExpSpecs_parse, prefillAExpSpecs_pcs,
   TlaMath.value_exp⟩

/-- The global exp(1375) -> add(1378) -> repack(1381) value chain. -/
def FmhaPExpChainSummary : Prop :=
  (∀ (model : MufuModel) (rf : RegFile) (l : Nat), l < 16 →
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + l) =
      (model.expFun (rf (7 + l / 8) (l % 8)) + 0x8000) >>> 16) ∧
  (∀ (model : MufuModel) (rf : RegFile) (l : Nat), l < 16 →
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + l) =
      (bf16RoundHalfUp (model.expFun (rf (7 + l / 8) (l % 8)))).zeroExtend 32)

theorem fmha_pexpchain_summary : FmhaPExpChainSummary :=
  ⟨exp1375_add1378_mov1381, exp1375_add1378_mov1381_bf16⟩

/-- The generic exp -> add -> move chain and its four parsed instances. -/
def FmhaPExpChainAllSummary : Prop :=
  (∀ (model : MufuModel) (rf : RegFile) (eDst eSrc aDst mDst l : Nat), l < 16 →
    gWordAt (pMoveReg (pAddStep (pExpStep model rf eDst eSrc) aDst eDst) ⟨mDst, aDst⟩)
        (mDst * 16 + l) =
      (model.expFun (rf (eSrc + l / 8) (l % 8)) + 0x8000) >>> 16) ∧
  (∀ (model : MufuModel) (rf : RegFile) (l : Nat), l < 16 →
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 29 41) 30 29) ⟨14, 30⟩) (14 * 16 + l) =
      (model.expFun (rf (41 + l / 8) (l % 8)) + 0x8000) >>> 16) ∧
  (∀ (model : MufuModel) (rf : RegFile) (l : Nat), l < 16 →
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 44 8) 14 44) ⟨21, 14⟩) (21 * 16 + l) =
      (model.expFun (rf (8 + l / 8) (l % 8)) + 0x8000) >>> 16) ∧
  (∀ (model : MufuModel) (rf : RegFile) (l : Nat), l < 16 →
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) (25 * 16 + l) =
      (model.expFun (rf (10 + l / 8) (l % 8)) + 0x8000) >>> 16) ∧
  [(1375, 7, 7), (1318, 29, 41), (1323, 44, 8), (1308, 45, 10)].all
    (fun p => prefillAExpSpecs.contains ⟨p.1, p.2.1, p.2.2⟩) = true ∧
  (([1378, 1388, 1376, 1379].all (fun pc => prefillHalfUpAddPcs.contains pc) &&
    [1381, 1394, 1389, 1390].all (fun pc => prefillPWordMovePcs.contains pc)) = true)

theorem fmha_pexpchainall_summary : FmhaPExpChainAllSummary :=
  ⟨exp_add_move_chain, exp1318_add1388_mov1394, exp1323_add1376_mov1389,
   exp1308_add1379_mov1390, prefillSimpleChains_specs, prefillSimpleChains_pcs⟩

/-- Census of the 64 simple chains: 56 exp chains with the generic value
form and 8 mad chains. -/
def FmhaPExpChainCensusSummary : Prop :=
  ((List.range 272).filterMap simpleExpChainParams).length = 56 ∧
  ((List.range 272).filter simpleMadChain?).length = 8 ∧
  (∀ (model : MufuModel) (rf : RegFile) (i eDst eSrc aDst mDst l : Nat),
    simpleExpChainParams i = some (eDst, eSrc, aDst, mDst) → l < 16 →
    gWordAt (pMoveReg (pAddStep (pExpStep model rf eDst eSrc) aDst eDst) ⟨mDst, aDst⟩)
        (mDst * 16 + l) =
      (model.expFun (rf (eSrc + l / 8) (l % 8)) + 0x8000) >>> 16)

theorem fmha_pexpchaincensus_summary : FmhaPExpChainCensusSummary :=
  ⟨simpleExpChainCount, simpleMadChainCount, simpleExpChain_value⟩

/-- The mad(1313) -> add(1387) -> repack(1393) value chain for the eight
mad-sourced lanes. -/
def FmhaPExpChainMadSummary : Prop :=
  (∀ (rf : RegFile) (lane : Nat), lane < 16 →
    pMad1313 rf (49 + lane / 8) (lane % 8) =
      -(rf 4 7) * rf (49 + lane / 8) (lane % 8) + rf 9 2) ∧
  (∀ (rf : RegFile) (j : Nat), j < 8 →
    gWordAt (pMoveReg (pAddStep (pMad1313 rf) 40 48) ⟨27, 40⟩) (27 * 16 + (8 + j)) =
      ((-(rf 4 7) * rf (49 + j / 8) (j % 8) + rf 9 2) + 0x8000) >>> 16)

theorem fmha_pexpchainmad_summary : FmhaPExpChainMadSummary :=
  ⟨pMad1313_value, mad1313_add1387_mov1393⟩

/-- Add-depth census of the 272 A-window words: 8 load, 182/50/32 at
depths 1/2/3, sum 378. -/
def FmhaPRepackDepthSummary : Prop :=
  prefillADepths.length = 272 ∧
  (prefillADepths.filter (fun d => d == 0)).length = 8 ∧
  (prefillADepths.filter (fun d => d == 1)).length = 182 ∧
  (prefillADepths.filter (fun d => d == 2)).length = 50 ∧
  (prefillADepths.filter (fun d => d == 3)).length = 32 ∧
  prefillADepths.sum = 378

theorem fmha_prepackdepth_summary : FmhaPRepackDepthSummary :=
  ⟨prefillADepths_length, prefillADepths_zero, prefillADepths_one,
   prefillADepths_two, prefillADepths_three, prefillADepths_sum⟩

/-- The first depth-2 value chain: exp 1330 -> add 1352 -> add 1384 ->
repacks 1394/1399. -/
def FmhaPExpChain2Summary : Prop :=
  ∀ (model : MufuModel) (rf : RegFile),
    let rf1 := pExpStep model rf 13 10
    let rf2 := pAddStep rf1 31 12
    let rf3 := pAddStep rf2 32 32
    let rf4 := pMoveReg rf3 ⟨14, 30⟩
    let rf5 := pMoveReg rf4 ⟨15, 12⟩
    gWordAt rf5 (16 * 16 + 8) =
      ((model.expFun (rf 10 1) + 0x8000) + 0x8000) >>> 16

theorem fmha_pexpchain2_summary : FmhaPExpChain2Summary :=
  exp1330_add1352_add1384_mov1394_mov1399

/-- The eight non-half-up A words are a PC 566 spill / PC 1367 reload from
the same 0xF800 scratch slot. -/
def FmhaPRepackSpillSummary : Prop :=
  (fmhaParsedAt 566).bind parseTlaBlock2dInstr =
      some ⟨"(W) store.ugm.d32x64t.a32", ⟨32, 0, true⟩, "r10:4",
        "ss[a0.2][r2:1-0xF800]"⟩ ∧
  (fmhaParsedAt 1367).bind parseTlaBlock2dInstr =
      some ⟨"(W) load.ugm.d32x32t.a32", ⟨16, 0, true⟩, "r10:2",
        "ss[a0.2][r2:1-0xF800]"⟩ ∧
  (∀ (m : TlaMem) (ea : Word) (f : Nat → Word) (lane : Nat),
    (m.storeTile ea f).loadTile ea lane = f lane)

theorem fmha_prepackspill_summary : FmhaPRepackSpillSummary :=
  ⟨store566_spec, load1367_spec, load1367_store566_roundtrip⟩

/-- The global register-view layer: read/frame laws and the identification of
the global P-steps. -/
def FmhaGlobalViewSummary : Prop :=
  (∀ (rf : RegFile) (base lanes lane : Nat) (f : Nat → Word),
    lane < lanes → lane < 16 →
    gWrite rf base lanes f (base + lane / 8) (lane % 8) = f lane) ∧
  (∀ (rf : RegFile) (base lanes r e : Nat) (f : Nat → Word),
    r < base ∨ 8 ≤ e ∨ lanes ≤ (r - base) * 8 + e →
    gWrite rf base lanes f r e = rf r e) ∧
  (∀ (rf : RegFile) (base lane : Nat), lane < 8 → gRead rf base lane = rf base lane) ∧
  (∀ (rf : RegFile) (base lane : Nat), 8 ≤ lane → lane < 16 →
    gRead rf base lane = rf (base + 1) (lane - 8)) ∧
  (∀ (model : MufuModel) (rf : RegFile) (dst src : Nat),
    pExpStep model rf dst src =
      gWrite rf dst 16 (fun lane => model.expFun (gRead rf src lane))) ∧
  (∀ (rf : RegFile) (dst src : Nat),
    pAddStep rf dst src =
      gWrite rf dst 16 (fun lane => gRead rf src lane + 0x8000))

theorem fmha_globalview_summary : FmhaGlobalViewSummary :=
  ⟨gWrite_read, gWrite_frame, gRead_first8, gRead_cross,
   pExpStep_eq_gWrite, pAddStep_eq_gWrite⟩

/-- Flat and global views agree on windows of at most eight lanes. -/
def FmhaGlobalViewFlatSummary : Prop :=
  (∀ (rf : RegFile) (base lanes lane : Nat) (f : Nat → Word),
    lane < lanes → flatWrite rf base lanes f base lane = f lane) ∧
  (∀ (rf : RegFile) (base lanes r e : Nat) (f : Nat → Word),
    r ≠ base ∨ lanes ≤ e → flatWrite rf base lanes f r e = rf r e) ∧
  (∀ (rf : RegFile) (base lanes : Nat) (f : Nat → Word),
    lanes ≤ 8 → flatWrite rf base lanes f = gWrite rf base lanes f) ∧
  (∀ (rf : RegFile) (base lane : Nat), lane < 8 → rf base lane = gRead rf base lane)

theorem fmha_globalviewflat_summary : FmhaGlobalViewFlatSummary :=
  ⟨flatWrite_read, flatWrite_frame, flatWrite_eq_gWrite_of_le8,
   flatRead_eq_gRead_of_lt8⟩

/-- The 16-lane flat and global writers genuinely diverge. -/
def FmhaGlobalViewDivergeSummary : Prop :=
  flatWrite (fun _ _ => 0) 0 16 (fun lane => if lane = 8 then 1 else 0) ≠
    gWrite (fun _ _ => 0) 0 16 (fun lane => if lane = 8 then 1 else 0)

theorem fmha_globalviewdiverge_summary : FmhaGlobalViewDivergeSummary :=
  flatWrite_ne_gWrite_16

/-- The KV loop executes `max 1 (bound - init)` bodies. -/
def FmhaLoopCountSummary : Prop :=
  ∀ init bound : Nat, kvBodyCount init bound = max 1 (bound - init)

theorem fmha_loopcount_summary : FmhaLoopCountSummary :=
  kvBodyCount_eq

/-- The physical pv98 PV group over the repacked A window. -/
def FmhaPv98Summary : Prop :=
  pv98.length = 2 ∧
  pv98.all (fun d => 31 ≤ d.srcB) = true ∧
  (∀ (rf : RegFile) (m n : Nat), m < 8 → n < 8 →
    readTileC (physRun pv98 rf) 98 m n =
      readTileC rf 98 m n + (pv98.map (fun d => physSlab rf d m n)).sum) ∧
  (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
    readTileC (physRun pv98 (pRunReg rf prefillPWordMoveList)) 98 m n =
      readTileC (pRunReg rf prefillPWordMoveList) 98 m n +
        (pv98.map (fun d => dpasSlab 16
          (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf d.srcB k n') m n)).sum)

theorem fmha_pv98_summary : FmhaPv98Summary :=
  ⟨pv98_length, pv98_B_above, pv98_phys_sum, pv98_phys_sum_repacked⟩

/-- Generic PV group with repacked A reads, instantiated at pv90. -/
def FmhaPvGroupSummary : Prop :=
  (∀ (acc : Nat) (steps : List FmhaDpas),
    (∀ d ∈ steps, d.acc0 = acc) →
    steps.all (fun d => d.srcA + 8 ≤ acc && d.srcB + 8 ≤ acc) = true →
    steps.all (fun d => 31 ≤ d.srcB) = true →
    steps.all (fun d => 14 ≤ d.srcA && d.srcA + 3 ≤ 30) = true →
    (∀ d ∈ steps, d ∈ pvDpas) →
    ∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun steps (pRunReg rf prefillPWordMoveList)) acc m n =
        readTileC (pRunReg rf prefillPWordMoveList) acc m n +
          (steps.map (fun d => dpasSlab 16
            (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
            (fun k n' => readB16 rf d.srcB k n') m n)).sum) ∧
  ((pvGroup 90).all (fun d => 31 ≤ d.srcB) = true) ∧
  ((pvGroup 90).all (fun d => 14 ≤ d.srcA && d.srcA + 3 ≤ 30) = true) ∧
  (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
    readTileC (physRun (pvGroup 90) (pRunReg rf prefillPWordMoveList)) 90 m n =
      readTileC (pRunReg rf prefillPWordMoveList) 90 m n +
        ((pvGroup 90).map (fun d => dpasSlab 16
          (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf d.srcB k n') m n)).sum)

theorem fmha_pvgroup_summary : FmhaPvGroupSummary :=
  ⟨pvGroup_phys_sum_repacked, pv90_B_above, pv90_A_window,
   pv90_phys_sum_repacked⟩

/-- All eight B-above PV groups have the repacked accumulator form. -/
def FmhaPvGroupsSummary : Prop :=
  pvAboveGroups.all (fun a => (pvGroup a).all (fun d => 31 ≤ d.srcB)) = true ∧
  pvAboveGroups.all (fun a =>
    (pvGroup a).all (fun d => 14 ≤ d.srcA && d.srcA + 3 ≤ 30)) = true ∧
  pvAboveGroups.all (fun a =>
    (pvGroup a).all (fun d => d.srcA + 8 ≤ a && d.srcB + 8 ≤ a)) = true ∧
  (∀ (a : Nat), a ∈ pvAboveGroups → ∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
    readTileC (physRun (pvGroup a) (pRunReg rf prefillPWordMoveList)) a m n =
      readTileC (pRunReg rf prefillPWordMoveList) a m n +
        ((pvGroup a).map (fun d => dpasSlab 16
          (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf d.srcB k n') m n)).sum)

theorem fmha_pvgroups_summary : FmhaPvGroupsSummary :=
  ⟨pvAboveGroups_B, pvAboveGroups_A, pvAboveGroups_sources,
   pvAboveGroups_phys_sum⟩

/-- The eight B=30 atoms have the constant-128 B slab in the V state. -/
def FmhaPvB30Summary : Prop :=
  pvB30Atoms.length = 8 ∧
  pvB30Atoms.all (fun d => d.srcB = 30) = true ∧
  (∀ (d : FmhaDpas), d ∈ pvB30Atoms → ∀ (m n : Nat), n < 8 →
    physSlab pvVState.state.regs d m n =
      dpasSlab 16 (fun k m' => readA16 pvVState.state.regs d.srcA m' k)
        (fun _ _ => 128) m n)

theorem fmha_pvb30_summary : FmhaPvB30Summary :=
  ⟨pvB30Atoms_length, pvB30Atoms_srcB, pvB30Atoms_slab⟩

/-- The eight mixed PV groups: one repacked slab and one constant-128 slab. -/
def FmhaPvMixedSummary : Prop :=
  pvMixedGroups.length = 8 ∧
  pvMixedGroups.all (fun a => ((pvGroup a).filter (fun d => d.srcB = 30)).length = 1) = true ∧
  pvMixedGroups.all (fun a =>
    ((pvGroup a).filter (fun d => 31 ≤ d.srcB)).length = 1) = true ∧
  MixedGroupSpec (pvGroup 74) 74 46 26 18 ∧
  MixedGroupSpec (pvGroup 82) 82 46 22 14 ∧
  MixedGroupSpec (pvGroup 106) 106 46 26 18 ∧
  MixedGroupSpec (pvGroup 114) 114 46 22 14 ∧
  MixedGroupSpec (pvGroup 138) 138 46 26 18 ∧
  MixedGroupSpec (pvGroup 146) 146 46 22 14 ∧
  MixedGroupSpec (pvGroup 170) 170 46 26 18 ∧
  MixedGroupSpec (pvGroup 178) 178 46 22 14

/-- The whole PV phase: sixteen independent accumulators. -/
def FmhaPvPhaseSummary : Prop :=
  PvSourceOk pvDpas ∧
  (∀ (a : Nat), a ∈ pvAccs → PvAccOk pvDpas a) ∧
  (∀ (a : Nat), a ∈ pvAccs → ∀ (rf : RegFile) (m n : Nat), m < 8 → n < 8 →
    readTileC (physRun pvDpas rf) a m n =
      readTileC rf a m n + ((pvGroup a).map (fun d => physSlab rf d m n)).sum)

/-- The PV phase under the V load: sixteen uniform two-slab groups. -/
def FmhaPvVStateSummary : Prop := PvGroupsVAll ∧ PvPhaseVAll

/-- FP32 field accessors at the Nat level. -/
def FmhaPBf16FieldsSummary : Prop :=
  (∀ (x : Word), ((x >>> 23) &&& 0xFF).toNat = (x.toNat / 2 ^ 23) % 256) ∧
  (∀ (x : Word), (x &&& 0x7FFFFF).toNat = x.toNat % 2 ^ 23) ∧
  (∀ (x : Word), ((x >>> 16) &&& 0x7F).toNat = (x.toNat / 2 ^ 16) % 128) ∧
  (∀ (x : Word),
    (bf16RoundHalfUp x).toNat = ((x.toNat + 32768) % 2 ^ 32) / 2 ^ 16 % 2 ^ 16)

theorem fmha_pbf16fields_summary : FmhaPBf16FieldsSummary :=
  ⟨word_exp_toNat, word_mant_toNat, word_hi7_toNat, bf16_toNat⟩

/-- The KV loop counter sequence and tile coverage. -/
def FmhaPKvTilesSummary : Prop :=
  (∀ (n : Nat) (st : TlaState),
    (loopIncN n st).regs 1 10 = st.regs 1 10 + BitVec.ofNat 32 n) ∧
  (∀ (n : Nat) (st : TlaState), (st.regs 1 10).toNat + n < 2 ^ 32 →
    ((loopIncN n st).regs 1 10).toNat = (st.regs 1 10).toNat + n) ∧
  (∀ (init bound : Nat), init < bound →
    ∀ i, i < kvBodyCount init bound → init + i < bound)

theorem fmha_pkvtiles_summary : FmhaPKvTilesSummary :=
  ⟨loopIncN_value, loopIncN_toNat, kvTiles_in_range⟩

/-- Unrolling the KV loop into the tile fold. -/
def FmhaPIterStepSummary : Prop :=
  (∀ (n : Nat) (p : Nat → Rat × Tile) (T : Tile),
    iterStep n p T = tileRun ((List.range n).map p) T) ∧
  (∀ (n : Nat) (p : Nat → Rat × Tile) (T : Tile) (m k : Nat),
    iterStep n p T m k =
      ((List.range n).map (fun i => (p i).1)).prod * T m k +
        tileRun ((List.range n).map p) (fun _ _ => 0) m k) ∧
  (∀ (init bound : Nat) (p : Nat → Rat × Tile) (T : Tile),
    iterStep (kvBodyCount init bound) p T =
      tileRun ((List.range (kvBodyCount init bound)).map p) T)

theorem fmha_piterstep_summary : FmhaPIterStepSummary :=
  ⟨iterStep_eq, iterStep_prod, iterStep_kvBody⟩

/-- The telescoping of the online-softmax rescale factors. -/
def FmhaPRescaleSummary : Prop :=
  (∀ (e : Rat → Rat), (∀ a b, e a * e b = e (a + b)) →
    ∀ (m0 : Rat) (ms : List Rat), ms ≠ [] →
      (rescalesFrom e m0 ms).prod = e (m0 - lastOf ms)) ∧
  (∀ (e : Rat → Rat), (∀ a b, e a * e b = e (a + b)) →
    ∀ (m0 : Rat) (ms : List Rat), ms ≠ [] → ∀ (S : List Tile),
      ms.length ≤ S.length → ∀ (T : Tile) (m n : Nat),
        tileRun ((rescalesFrom e m0 ms).zip S) T m n =
          e (m0 - lastOf ms) * T m n +
            tileRun ((rescalesFrom e m0 ms).zip S) (fun _ _ => 0) m n)

theorem fmha_prescale_summary : FmhaPRescaleSummary :=
  ⟨fun e hLaw => rescales_prod e hLaw, fun e hLaw => tileRun_maxima e hLaw⟩

/-- The loop-carried tile accumulator laws. -/
def FmhaPTileAccSummary : Prop :=
  (∀ (l₁ l₂ : List (Rat × Tile)) (T : Tile),
    tileRun (l₁ ++ l₂) T = tileRun l₂ (tileRun l₁ T)) ∧
  (∀ (l : List (Rat × Tile)) (T : Tile) (m n : Nat),
    tileRun l T m n = (l.map Prod.fst).prod * T m n + tileRun l (fun _ _ => 0) m n) ∧
  (∀ (p : Rat × Tile) (T : Tile) (m n : Nat),
    tileRun [p] T m n = p.1 * T m n + p.2 m n)

theorem fmha_ptileacc_summary : FmhaPTileAccSummary :=
  ⟨tileRun_append, tileRun_decomp, tileRun_single⟩

/-- The eight PC 1367 load words and the load-window lemma. -/
def FmhaPLoadWordsSummary : Prop :=
  (∀ (rf : RegFile) (base : Nat) (e : Exec) (f : Nat → Word),
    (∀ i, i < 16 → e.elementActive i = true) →
    ∀ (w : Nat), w < 16 →
      gWordAt (writeWindow rf ⟨base, 2⟩ e f) (base * 16 + w) =
        (if w % 2 = 0 then f (w / 2) &&& 0xFFFF else f (w / 2) >>> 16)) ∧
  (List.range 272).filter (fun i => addDepth i == 0) =
    [5, 2 * 16 + 2, 11 * 16 + 4, 11 * 16 + 5, 11 * 16 + 6, 11 * 16 + 7,
     16 * 16 + 10, 16 * 16 + 11]

theorem fmha_ploadwords_summary : FmhaPLoadWordsSummary :=
  ⟨gWordAt_writeWindow2, loadWords_residual⟩

/-- The nine exp-1308/1327 residual words. -/
def FmhaPExp1308Summary : Prop :=
  (∀ (model : MufuModel) (rf : RegFile),
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩)
        (14 * 16 + 6) = (model.expFun (rf 11 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩)
        (14 * 16 + 7) = (model.expFun (rf 11 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩) ⟨15, 12⟩)
        (16 * 16 + 3) = (model.expFun (rf 11 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 12) = (model.expFun (rf 11 1) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 13) = (model.expFun (rf 11 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 14) = (model.expFun (rf 11 5) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 45 10) 18 45) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 15) = (model.expFun (rf 11 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14, 30⟩) ⟨15, 12⟩)
        (16 * 16 + 0) = (model.expFun (rf 25 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 36 25) 23 35) ⟨29, 22⟩) ⟨14, 30⟩) ⟨15, 12⟩)
        (16 * 16 + 1) = (model.expFun (rf 25 7) + 0x8000) >>> 16)

theorem fmha_pexp1308_summary : FmhaPExp1308Summary :=
  fun model rf => row1308_value model rf

/-- The five exp-1332 residual words. -/
def FmhaPExp1332Summary : Prop :=
  (∀ (model : MufuModel) (rf : RegFile),
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21, 14⟩) ⟨29, 22⟩)
        (29 * 16 + 0) = (model.expFun (rf 15 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 10 27) ⟨16, 10⟩) ⟨21, 14⟩) ⟨29, 22⟩)
        (29 * 16 + 1) = (model.expFun (rf 15 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25, 18⟩) ⟨29, 22⟩) ⟨14, 30⟩)
        (14 * 16 + 4) = (model.expFun (rf 15 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 8) = (model.expFun (rf 15 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 27 15) 8 26) ⟨17, 7⟩) ⟨25, 18⟩) ⟨29, 22⟩)
        (30 * 16 + 9) = (model.expFun (rf 15 7) + 0x8000) >>> 16)

theorem fmha_pexp1332_summary : FmhaPExp1332Summary :=
  fun model rf => row1332_value model rf

/-- The four exp-1375 residual words. -/
def FmhaPExpFragsSummary : Prop :=
  (∀ (model : MufuModel) (rf : RegFile),
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩) (29 * 16 + 4) = (model.expFun (rf 7 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩) (29 * 16 + 5) = (model.expFun (rf 7 7) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩) (29 * 16 + 6) = (model.expFun (rf 8 3) + 0x8000) >>> 16 ∧
    gWordAt (pMoveReg (pMoveReg (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) ⟨21, 14⟩)
        ⟨29, 22⟩) (29 * 16 + 7) = (model.expFun (rf 8 7) + 0x8000) >>> 16)

theorem fmha_pexpfrags_summary : FmhaPExpFragsSummary :=
  fun model rf => row29exp_value model rf

/-- The A-window closure census. -/
def FmhaPAWindowCensusSummary : Prop :=
  ((List.range 272).filter valueCovered).length = 246 ∧
  (List.range 272).all (fun i =>
    valueCovered i || decide (addDepth i == 0) || expSourced i) = true ∧
  awindowResidual.length = 18 ∧
  awindowResidual.all (fun i =>
    match aWordSourceProv i with
    | some (.other pc) => [1308, 1327, 1332, 1375].contains pc
    | _ => false) = true

theorem fmha_pawindow_summary : FmhaPAWindowCensusSummary :=
  ⟨valueCovered_count, awindow_classified, awindowResidual_length, awindowResidual_exp⟩

/-- The two-move fragments at r14 and r16. -/
def FmhaPFragsSummary : Prop :=
  (∀ (rf : RegFile) (l : Nat), l < 4 →
    gWordAt (pMoveReg (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) ⟨14, 30⟩) (14 * 16 + l) =
      (rf 36 (1 + 2 * l) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), 4 ≤ l → l < 8 →
    gWordAt (pMoveReg (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩) ⟨15, 12⟩) (16 * 16 + l) =
      (rf 30 (2 * l - 7) + 0x8000) >>> 16)

theorem fmha_pfrags_summary : FmhaPFragsSummary :=
  ⟨row14frag, row16frag⟩

/-- The rows-25/30 move-plus-add words. -/
def FmhaPRows2530Summary : Prop :=
  (∀ (rf : RegFile) (l : Nat), l < 4 →
    gWordAt (pMoveReg (pAddStep rf 18 45) ⟨25, 18⟩) (25 * 16 + l) =
      (rf 45 l + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), l < 8 →
    gWordAt (pMoveReg (pAddStep rf 23 35) ⟨29, 22⟩) (30 * 16 + l) =
      (rf 36 l + 0x8000) >>> 16)

theorem fmha_prows2530_summary : FmhaPRows2530Summary :=
  ⟨row25deep, row30deep⟩

/-- The rows-18/20/22/24 move-plus-add words. -/
def FmhaPRows1824Summary : Prop :=
  (∀ (rf : RegFile) (l : Nat), l < 8 →
    gWordAt (pMoveReg (pAddStep rf 33 17) ⟨18, 34⟩) (18 * 16 + l) =
      (rf 18 l + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), 8 ≤ l → l < 16 →
    gWordAt (pMoveReg (pAddStep rf 35 30) ⟨18, 34⟩) (18 * 16 + l) =
      (rf 30 (l - 8) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), l < 8 →
    gWordAt (pMoveReg (pAddStep rf 33 17) ⟨19, 32⟩) (20 * 16 + l) =
      (rf 18 l + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), 8 ≤ l → l < 16 →
    gWordAt (pMoveReg (pAddStep rf 35 30) ⟨19, 32⟩) (20 * 16 + l) =
      (rf 30 (l - 8) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), l < 8 →
    gWordAt (pMoveReg (pAddStep rf 37 21) ⟨22, 38⟩) (22 * 16 + l) =
      (rf 22 l + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), 8 ≤ l → l < 16 →
    gWordAt (pMoveReg (pAddStep rf 39 34) ⟨22, 38⟩) (22 * 16 + l) =
      (rf 34 (l - 8) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), l < 8 →
    gWordAt (pMoveReg (pAddStep rf 37 21) ⟨23, 36⟩) (24 * 16 + l) =
      (rf 22 l + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), 8 ≤ l → l < 16 →
    gWordAt (pMoveReg (pAddStep rf 39 34) ⟨23, 36⟩) (24 * 16 + l) =
      (rf 34 (l - 8) + 0x8000) >>> 16)

theorem fmha_prows1824_summary : FmhaPRows1824Summary :=
  ⟨row18lo, row18hi, row20lo, row20hi, row22lo, row22hi, row24lo, row24hi⟩

/-- The first 56 depth-1 move-plus-add words. -/
def FmhaPMoveAddSummary : Prop :=
  (∀ (rf : RegFile) (l : Nat), l < 16 →
    gWordAt (pMoveReg (pAddStep rf 14 44) ⟨21, 14⟩) (21 * 16 + l) =
      (rf (44 + l / 8) (l % 8) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), l < 16 →
    gWordAt (pMoveReg (pAddStep rf 40 48) ⟨27, 40⟩) (27 * 16 + l) =
      (rf (48 + l / 8) (l % 8) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), 8 ≤ l → l < 16 →
    gWordAt (pMoveReg (pAddStep rf 30 29) ⟨14, 30⟩) (14 * 16 + l) =
      (rf 30 (l - 8) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), l < 8 →
    gWordAt (pMoveReg (pAddStep rf 11 8) ⟨15, 12⟩) (15 * 16 + l) =
      (rf 9 l + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), 8 ≤ l → l < 16 →
    gWordAt (pMoveReg (pAddStep rf 13 10) ⟨15, 12⟩) (15 * 16 + l) =
      (rf 10 (l - 8) + 0x8000) >>> 16)

theorem fmha_pmoveadd_summary : FmhaPMoveAddSummary :=
  ⟨fun rf => row21deep rf, fun rf => row27deep rf, fun rf => row14high rf,
   fun rf => row15low rf, fun rf => row15high rf⟩

/-- The 32 depth-3 words. -/
def FmhaPDeep3Summary : Prop :=
  (∀ (rf : RegFile) (w : Nat), w < 8 →
    gWordAt (row23deepFinal rf) (23 * 16 + w) =
      (((rf 12 w + 0x8000) + 0x8000) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (w : Nat), 8 ≤ w → w < 16 →
    gWordAt (pMoveReg (row2628deepMid rf) ⟨26, 42⟩) (26 * 16 + w) =
      (((rf 35 (w - 8) + 0x8000) + 0x8000) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (w : Nat), 8 ≤ w → w < 16 →
    gWordAt (pMoveReg (row2628deepMid rf) ⟨27, 40⟩) (28 * 16 + w) =
      (((rf 35 (w - 8) + 0x8000) + 0x8000) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (w : Nat), 8 ≤ w → w < 16 →
    gWordAt (pMoveReg (row29deepMid rf) ⟨29, 22⟩) (29 * 16 + w) =
      (((rf 34 (w - 8) + 0x8000) + 0x8000) + 0x8000) >>> 16)

theorem fmha_pdeep3_summary : FmhaPDeep3Summary :=
  ⟨fun rf => row23deep rf, fun rf => row26deep rf, fun rf => row28deep rf,
   fun rf => row29deep rf⟩

/-- The two row-29 words, in packed-dword form. -/
def FmhaPRow29Summary : Prop :=
  (∀ (rf : RegFile),
    gWordAt (row29Final rf) (29 * 16 + 2) =
      ((((((rf 47 6 + 0x8000) >>> 16) &&& 0xFFFF) |||
            ((((rf 47 7 + 0x8000) >>> 16) &&& 0xFFFF) <<< 16))
          + 0x8000) >>> 16)) ∧
  (∀ (rf : RegFile),
    gWordAt (row29Final rf) (29 * 16 + 3) =
      ((((((rf 48 6 + 0x8000) >>> 16) &&& 0xFFFF) |||
            ((((rf 48 7 + 0x8000) >>> 16) &&& 0xFFFF) <<< 16))
          + 0x8000) >>> 16))

theorem fmha_prow29_summary : FmhaPRow29Summary :=
  ⟨fun rf => row29_w2 rf, fun rf => row29_w3 rf⟩

/-- The row-16 double-add chains. -/
def FmhaPRow16Summary : Prop :=
  (∀ (rf : RegFile) (w : Nat), 8 ≤ w → w < 12 →
    gWordAt (row16Final rf) (16 * 16 + w) =
      ((rf 13 (2 * w - 15) + 0x8000) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (w : Nat), 12 ≤ w → w < 16 →
    gWordAt (row16Final rf) (16 * 16 + w) =
      ((rf 17 (2 * w - 23) + 0x8000) + 0x8000) >>> 16)

theorem fmha_prow16_summary : FmhaPRow16Summary :=
  ⟨fun rf => row16_lo11 rf, fun rf => row16_hi15 rf⟩

/-- The row-23, row-26 and row-28 double-add chains. -/
def FmhaPRows2328Summary : Prop :=
  (∀ (rf : RegFile) (l : Nat), 8 ≤ l → l < 16 →
    gWordAt (row23Final rf) (23 * 16 + l) =
      ((rf 21 (l - 8) + 0x8000) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), l < 8 →
    gWordAt (pMoveReg (row2628Mid rf) ⟨26, 42⟩) (26 * 16 + l) =
      ((rf 40 l + 0x8000) + 0x8000) >>> 16) ∧
  (∀ (rf : RegFile) (l : Nat), l < 8 →
    gWordAt (pMoveReg (row2628Mid rf) ⟨27, 40⟩) (28 * 16 + l) =
      ((rf 40 l + 0x8000) + 0x8000) >>> 16)

theorem fmha_prows2328_summary : FmhaPRows2328Summary :=
  ⟨fun rf => row23_hi rf, fun rf => row26_lo rf, fun rf => row28_lo rf⟩

/-- The PV phase at the word level. -/
def FmhaPvWordSummary : Prop := PvPhaseWordAll

theorem fmha_pvword_summary : FmhaPvWordSummary :=
  pvPhaseWord_all

theorem fmha_pvvstate_summary : FmhaPvVStateSummary :=
  ⟨pvGroupsV_all, pvPhaseV_all⟩

theorem fmha_pvphase_summary : FmhaPvPhaseSummary :=
  ⟨pvDpas_sourceOk, fun a ha => pvDpas_accOk a ha,
   fun a ha rf m n hm hn => pvPhase_sum a ha rf m n hm hn⟩

theorem fmha_pvmixed_summary : FmhaPvMixedSummary :=
  ⟨pvMixedGroups_length, pvMixedGroups_B30, pvMixedGroups_Babove,
   pv74_mixed_sum, pv82_mixed_sum, pv106_mixed_sum, pv114_mixed_sum,
   pv138_mixed_sum, pv146_mixed_sum, pv170_mixed_sum, pv178_mixed_sum⟩

/-- The LSE software log2 path anchors. -/
def FmhaLseLogPolySummary : Prop :=
  (lseParsedAt 1955).bind parseTlaAluInstr = some lseLogMant ∧
  (lseParsedAt 1957).bind parseTlaAluInstr = some lseLogExp ∧
  (lseParsedAt 1972).bind parseTlaAluInstr = some lseLogFinal ∧
  (∀ (st : TlaState), ∃ st',
    tlaAluStateStep? st lseLogMant = some st' ∧
      st'.regs 2 1 = st.regs 2 2 &&& 8388607) ∧
  (∀ (st : TlaState), ∃ st',
    tlaAluStateStep? st lseLogExp = some st' ∧
      st'.regs 2 1 = (st.regs 2 2).sshiftRight 23) ∧
  (∀ (st : TlaState), ∃ st',
    tlaAluStateStep? st lseLogFinal = some st' ∧
      st'.regs 2 4 = st.regs 2 1 * st.regs 1 3 + st.regs 2 3)

theorem fmha_lse_log_poly_summary : FmhaLseLogPolySummary :=
  ⟨parseLseLogMant, parseLseLogExp, parseLseLogFinal,
    lseLogMant_value, lseLogExp_value, lseLogFinal_value⟩

/-- The LSE log2 Horner chain (PCs 1962-1968). -/
def FmhaLseHornerSummary : Prop :=
  (lseParsedAt 1962).bind parseTlaAluInstr = some (fmhaHornerStep 12) ∧
  (lseParsedAt 1963).bind parseTlaAluInstr = some (fmhaHornerStep 13) ∧
  (lseParsedAt 1964).bind parseTlaAluInstr = some (fmhaHornerStep 11) ∧
  (lseParsedAt 1965).bind parseTlaAluInstr = some (fmhaHornerStep 10) ∧
  (lseParsedAt 1966).bind parseTlaAluInstr = some (fmhaHornerStep 7) ∧
  (lseParsedAt 1967).bind parseTlaAluInstr = some (fmhaHornerStep 6) ∧
  (lseParsedAt 1968).bind parseTlaAluInstr = some (fmhaHornerStep 5) ∧
  (∀ (st st' : TlaState),
    runHornerSteps st [12, 13, 11, 10, 7, 6, 5] = some st' →
      st'.regs 2 1 = hornerEval
        [st.regs 1 12, st.regs 1 13, st.regs 1 11, st.regs 1 10,
          st.regs 1 7, st.regs 1 6, st.regs 1 5]
        (st.regs 2 2) (st.regs 2 1))

theorem fmha_lse_horner_summary : FmhaLseHornerSummary :=
  ⟨parseHorner1962, parseHorner1963, parseHorner1964, parseHorner1965,
    parseHorner1966, parseHorner1967, parseHorner1968,
    fun st st' h => lseHornerChain_value st st' h⟩

/-- The software log2 bit-level polynomial and its contract boundary. -/
def FmhaLseLog2ModelSummary : Prop :=
  (∀ (st st' : TlaState),
    runHornerSteps st [12, 13, 11, 10, 7, 6, 5] = some st' →
      st'.regs 2 1 = hornerEval
        [st.regs 1 12, st.regs 1 13, st.regs 1 11, st.regs 1 10,
          st.regs 1 7, st.regs 1 6, st.regs 1 5]
        (st.regs 2 2) (st.regs 2 1))

theorem fmha_lse_log2_model_summary : FmhaLseLog2ModelSummary :=
  fun st st' h => lseLog2_poly st st' h

/-- The FP32 decode classes and field bounds. -/
def Fp32DecodeSummary : Prop :=
  (∀ x : Word, f32Exp x ≤ 255) ∧
  (∀ x : Word, f32Frac x < 2 ^ 23) ∧
  (∀ x : Word, 1 ≤ f32Exp x → f32Exp x ≤ 254 →
    decodeF32 x = .normal (f32Sign x) (f32Exp x) (f32Frac x)) ∧
  (∀ x : Word, f32Exp x = 255 → f32Frac x = 0 →
    decodeF32 x = .inf (f32Sign x)) ∧
  (∀ x : Word, f32Exp x = 255 → f32Frac x ≠ 0 →
    decodeF32 x = .nan (f32Sign x) (f32Frac x)) ∧
  (∀ x : Word, f32Exp x = 0 → f32Frac x = 0 →
    decodeF32 x = .zero (f32Sign x)) ∧
  (∀ x : Word, f32Exp x = 0 → f32Frac x ≠ 0 →
    decodeF32 x = .subnormal (f32Sign x) (f32Frac x))

theorem fp32_decode_summary : Fp32DecodeSummary :=
  ⟨f32Exp_le, f32Frac_lt, decodeF32_normal, decodeF32_inf, decodeF32_nan,
    decodeF32_zero, decodeF32_subnormal⟩

/-- The FP32 multiply significand bounds and shift. -/
def Fp32MulBaseSummary : Prop :=
  (∀ x : Word, 2 ^ 23 ≤ f32Sig x ∧ f32Sig x < 2 ^ 24) ∧
  (∀ a b : Word, 2 ^ 46 ≤ fpMulSig a b ∧ fpMulSig a b < 2 ^ 48) ∧
  (∀ p : Nat, 2 ^ 46 ≤ p → p < 2 ^ 48 →
    2 ^ 23 ≤ p >>> fpMulShift p ∧ p >>> fpMulShift p < 2 ^ 25)

theorem fp32_mul_base_summary : Fp32MulBaseSummary :=
  ⟨f32Sig_bounds, fpMulSig_bounds, fpMulShift_bounds⟩

/-- The FP32 rounded multiply core. -/
def Fp32MulRoundSummary : Prop :=
  (∀ p : Nat, 0 < fpMulShift p) ∧
  (∀ p : Nat, 2 ^ fpMulShift p ∣ fpMulRoundNat p) ∧
  (∀ p : Nat, fpMulRoundNat p ≤ p + 2 ^ (fpMulShift p - 1) ∧
    p ≤ fpMulRoundNat p + 2 ^ (fpMulShift p - 1)) ∧
  (∀ p : Nat, 2 ^ fpMulShift p ∣ p → fpMulRoundNat p = p) ∧
  (∀ p : Nat, 2 ^ fpMulShift p ∣ p →
    fpMulRoundSig p = p / 2 ^ fpMulShift p) ∧
  (∀ p : Nat, 2 ^ 46 ≤ p → p < 2 ^ 48 →
    2 ^ 23 ≤ fpMulRoundSig p ∧ fpMulRoundSig p ≤ 2 ^ 24)

theorem fp32_mul_round_summary : Fp32MulRoundSummary :=
  ⟨fpMulShift_pos, fpMulRoundNat_dvd, fpMulRoundNat_half,
    fpMulRoundNat_exact, fpMulRoundSig_exact, fpMulRoundSig_range⟩

/-- The FP32 normal encoder. -/
def Fp32EncodeSummary : Prop :=
  (∀ (sign : Bool) (e f : Nat), e ≤ 255 → f < 2 ^ 23 →
    (encodeF32Normal sign e f).toNat =
      (if sign then 1 else 0) * 2 ^ 31 + e * 2 ^ 23 + f) ∧
  (∀ (sign : Bool) (e f : Nat), e ≤ 255 → f < 2 ^ 23 →
    f32Frac (encodeF32Normal sign e f) = f) ∧
  (∀ (sign : Bool) (e f : Nat), e ≤ 255 → f < 2 ^ 23 →
    f32Sign (encodeF32Normal sign e f) = sign) ∧
  (∀ (sign : Bool) (e f : Nat), e ≤ 255 → f < 2 ^ 23 →
    f32Exp (encodeF32Normal sign e f) = e)

theorem fp32_encode_summary : Fp32EncodeSummary :=
  ⟨encodeF32Normal_toNat, f32Frac_encodeF32Normal,
    f32Sign_encodeF32Normal, f32Exp_encodeF32Normal⟩

/-- The FP32 multiply result composition. -/
def Fp32MulResultSummary : Prop :=
  (∀ p : Nat, fpMulCarry p ≤ 1) ∧
  (∀ p : Nat, 2 ^ 46 ≤ p → p < 2 ^ 48 →
    2 ^ 23 ≤ fpMulSigFinal p ∧ fpMulSigFinal p < 2 ^ 24) ∧
  (∀ p : Nat, 2 ^ 46 ≤ p → p < 2 ^ 48 →
    fpMulSigFinal p - 2 ^ 23 < 2 ^ 23)

theorem fp32_mul_result_summary : Fp32MulResultSummary :=
  ⟨fpMulCarry_le, fpMulSigFinal_range, fpMulSigFinal_frac_lt⟩

/-- The FP32 product of two normal values decodes to its fields. -/
def Fp32MulSummary : Prop :=
  (∀ (a b : Word), 1 ≤ f32Exp a → f32Exp a ≤ 254 →
    1 ≤ f32Exp b → f32Exp b ≤ 254 →
    1 ≤ fp32MulExp a b → fp32MulExp a b ≤ 254 →
      decodeF32 (fp32Mul a b) =
        .normal (fpMulSign a b) (fp32MulExp a b)
          (fpMulSigFinal (fpMulSig a b) - 2 ^ 23))

theorem fp32_mul_summary : Fp32MulSummary :=
  fun a b ha ha2 hb hb2 he he2 => decodeF32_fp32Mul a b ha ha2 hb hb2 he he2

/-- The stage 371-389 coverage as one audited structure. -/
structure FmhaStage371to389Summary where
  launchEntry : FmhaLaunchEntrySummary
  startBranch : FmhaStartBranchSummary
  qGuard : FmhaQGuardSummary
  qBlock : FmhaQBlockSummary
  preLoop : FmhaPreLoopSummary
  zeroFill : FmhaZeroFillSummary
  zeroFillRun : FmhaZeroFillRunSummary
  mask : FmhaMaskSummary
  maskApply : FmhaMaskApplySummary
  rowMax : FmhaRowMaxSummary
  sumInv : FmhaSumInvSummary
  epilogueNorm : FmhaEpilogueNormSummary
  oStore : FmhaOStoreSummary
  oStoreValue : FmhaOStoreValueSummary
  oStoreAll : FmhaOStoreAllSummary
  lseLog : FmhaLseLogSummary
  lseStore : FmhaLseStoreSummary
  lseInv : FmhaLseInvSummary
  lseMad : FmhaLseMadSummary
  lseLogPoly : FmhaLseLogPolySummary
  lseHorner : FmhaLseHornerSummary
  lseLog2Model : FmhaLseLog2ModelSummary
  fp32Decode : Fp32DecodeSummary
  fp32MulBase : Fp32MulBaseSummary
  fp32MulRound : Fp32MulRoundSummary
  fp32Encode : Fp32EncodeSummary
  fp32MulResult : Fp32MulResultSummary
  fp32Mul : Fp32MulSummary

theorem fmha_stage371_389_summary : FmhaStage371to389Summary :=
  { launchEntry := fmha_launch_entry_summary
    startBranch := fmha_start_branch_summary
    qGuard := fmha_q_guard_summary
    qBlock := fmha_q_block_summary
    preLoop := fmha_pre_loop_summary
    zeroFill := fmha_zero_fill_summary
    zeroFillRun := fmha_zero_fill_run_summary
    mask := fmha_mask_summary
    maskApply := fmha_mask_apply_summary
    rowMax := fmha_row_max_summary
    sumInv := fmha_sum_inv_summary
    epilogueNorm := fmha_epilogue_norm_summary
    oStore := fmha_o_store_summary
    oStoreValue := fmha_o_store_value_summary
    oStoreAll := fmha_o_store_all_summary
    lseLog := fmha_lse_log_summary
    lseStore := fmha_lse_store_summary
    lseInv := fmha_lse_inv_summary
    lseMad := fmha_lse_mad_summary
    lseLogPoly := fmha_lse_log_poly_summary
    lseHorner := fmha_lse_horner_summary
    lseLog2Model := fmha_lse_log2_model_summary
    fp32Decode := fp32_decode_summary
    fp32MulBase := fp32_mul_base_summary
    fp32MulRound := fp32_mul_round_summary
    fp32Encode := fp32_encode_summary
    fp32MulResult := fp32_mul_result_summary
    fp32Mul := fp32_mul_summary }

set_option maxRecDepth 10000000 in
/-- The FP32 value monomials. -/
def Fp32ValueSummary : Prop :=
  (∀ (sign : Bool) (e f : Nat), e ≤ 255 → f < 2 ^ 23 →
    f32Value (encodeF32Normal sign e f) =
      ((2 ^ 23 + f : Nat) : Rat) * (2 : Rat) ^ e / (2 : Rat) ^ 150) ∧
  (∀ (a b : Word), fp32MulExp a b ≤ 254 →
    f32Value (fp32Mul a b) =
      (fpMulSigFinal (fpMulSig a b) : Rat) * (2 : Rat) ^ fp32MulExp a b /
        (2 : Rat) ^ 150) ∧
  (∀ p : Nat,
    (fpMulRoundNat p : Int) - (p : Int) ≤ (2 ^ (fpMulShift p - 1) : Nat) ∧
    (p : Int) - (fpMulRoundNat p : Int) ≤ (2 ^ (fpMulShift p - 1) : Nat)) ∧
  f32Exp (fp32Mul f32One f32Two) = 128 ∧
  f32Frac (fp32Mul f32One f32Two) = 0 ∧
  f32Sign (fp32Mul f32One f32Two) = false ∧
  f32Frac (fp32Mul f32OneHalf f32Two) = 2 ^ 22 ∧
  f32Exp (fp32Mul f32OneHalf f32Two) = 128 ∧
  f32Sig (fp32Mul f32OneHalf f32Two) = 2 ^ 23 + 2 ^ 22 ∧
  f32Exp (fp32Mul f32Three f32Half) = 127 ∧
  f32Frac (fp32Mul f32Three f32Half) = 2 ^ 22 ∧
  f32Sign (fp32Mul f32NegOne f32Two) = true ∧
  f32Exp (fp32Mul f32NegOne f32Two) = 128 ∧
  f32Frac (fp32Mul f32NegOne f32Two) = 0 ∧
  f32Exp (fp32Mul f32Three f32Three) = 130 ∧
  f32Frac (fp32Mul f32Three f32Three) = 2 ^ 20

theorem fp32_value_summary : Fp32ValueSummary :=
  ⟨f32Value_encodeF32Normal, f32Value_fp32Mul, fpMulRoundNat_error,
    f32Exp_mul_one_two, f32Frac_mul_one_two, f32Sign_mul_one_two,
    f32Frac_mul_onehalf_two, f32Exp_mul_onehalf_two,
    f32Sig_mul_onehalf_two, f32Exp_mul_three_half, f32Frac_mul_three_half,
    f32Sign_mul_negone_two, f32Exp_mul_negone_two, f32Frac_mul_negone_two,
    f32Exp_mul_three_three, f32Frac_mul_three_three⟩

set_option maxRecDepth 10000000 in
/-- The scaled-value bridge and the concrete value checks. -/
def Fp32ValueAlgSummary : Prop :=
  (∀ x : Word,
    f32Value x = ((f32Scaled x : Nat) : Rat) / (2 : Rat) ^ 150) ∧
  (∀ (x : Word) (n : Nat), f32Scaled x = n * 2 ^ 150 →
    f32Value x = n) ∧
  f32Scaled (fp32Mul f32One f32Two) = 2 * 2 ^ 150 ∧
  f32Value (fp32Mul f32One f32Two) = 2 ∧
  f32Scaled (fp32Mul f32OneHalf f32Two) = 3 * 2 ^ 150 ∧
  f32Value (fp32Mul f32OneHalf f32Two) = 3 ∧
  f32Scaled (fp32Mul f32Three f32Three) = 9 * 2 ^ 150 ∧
  f32Value (fp32Mul f32Three f32Three) = 9 ∧
  f32Scaled (fp32Mul f32NegOne f32Two) = 2 * 2 ^ 150 ∧
  f32Value (fp32Mul f32NegOne f32Two) = 2

theorem fp32_value_alg_summary : Fp32ValueAlgSummary :=
  ⟨f32Value_eq_scaled_div, fun _ _ h => f32Value_of_scaled_eq h,
    f32Scaled_mul_one_two, f32Value_mul_one_two,
    f32Scaled_mul_onehalf_two, f32Value_mul_onehalf_two,
    f32Scaled_mul_three_three, f32Value_mul_three_three,
    f32Scaled_mul_negone_two, f32Value_mul_negone_two⟩

set_option maxRecDepth 10000000 in
/-- The scaled integer and rational half-ulp bounds for the FP32 product. -/
def Fp32ValueErrorSummary : Prop :=
  (∀ (a b : Word), 127 ≤ f32Exp a + f32Exp b →
    1 ≤ fp32MulExp a b → fp32MulExp a b ≤ 254 →
      f32Scaled300 (fp32Mul a b) ≤
          f32Scaled a * f32Scaled b + 2 ^ (fp32MulExp a b + 149) ∧
        f32Scaled a * f32Scaled b ≤
          f32Scaled300 (fp32Mul a b) + 2 ^ (fp32MulExp a b + 149)) ∧
  (∀ (a b : Word), 127 ≤ f32Exp a + f32Exp b →
    1 ≤ fp32MulExp a b → fp32MulExp a b ≤ 254 →
      f32Value (fp32Mul a b) - f32Value a * f32Value b ≤
          ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) / (2 : Rat) ^ 300 ∧
        f32Value a * f32Value b - f32Value (fp32Mul a b) ≤
          ((2 ^ (fp32MulExp a b + 149) : Nat) : Rat) / (2 : Rat) ^ 300) ∧
  (∀ x : Word,
    f32HalfUlp x = (2 : Rat) ^ f32Exp x / (2 : Rat) ^ 151) ∧
  (∀ (a b : Word), 127 ≤ f32Exp a + f32Exp b →
    1 ≤ fp32MulExp a b → fp32MulExp a b ≤ 254 →
      f32Value (fp32Mul a b) - f32Value a * f32Value b ≤
          f32HalfUlp (fp32Mul a b) ∧
        f32Value a * f32Value b - f32Value (fp32Mul a b) ≤
          f32HalfUlp (fp32Mul a b))

theorem fp32_value_error_summary : Fp32ValueErrorSummary :=
  ⟨f32Scaled300_fp32Mul_error, f32Value_fp32Mul_error,
    f32HalfUlp_eq_div, f32Value_fp32Mul_halfUlp⟩

set_option maxRecDepth 10000000 in
/-- The signed value domain and the signed product half-ulp bound. -/
def Fp32SignedValueSummary : Prop :=
  (∀ (a b : Word), fp32MulExp a b ≤ 254 →
    f32Sign (fp32Mul a b) = fpMulSign a b) ∧
  (∀ x : Word, (f32SignedValue x).abs = f32Value x) ∧
  (∀ (a b : Word), 127 ≤ f32Exp a + f32Exp b →
    1 ≤ fp32MulExp a b → fp32MulExp a b ≤ 254 →
      (f32SignedValue (fp32Mul a b) -
          f32SignedValue a * f32SignedValue b).abs ≤
        f32HalfUlp (fp32Mul a b)) ∧
  f32SignedValue (fp32Mul f32NegOne f32Two) = -2

theorem fp32_signed_value_summary : Fp32SignedValueSummary :=
  ⟨f32Sign_fp32Mul, f32SignedValue_abs, f32SignedValue_fp32Mul_halfUlp,
    f32SignedValue_mul_negone_two⟩

set_option maxRecDepth 10000000 in
/-- The FP32 scalar ALU model and its epilogue/LSE applications. -/
def Fp32AluModelSummary : Prop :=
  (∀ a b : Word, f32MulOk a b →
    (f32SignedValue (fp32Mul a b) -
      f32SignedValue a * f32SignedValue b).abs ≤ f32HalfUlp (fp32Mul a b)) ∧
  (∀ (M : Fp32AluModel) (st : TlaState) (k : Nat), k < 16 →
    M.mulOk (st.regs 74 k) (st.regs 4 0) →
      ∃ st', tlaAluFloatStateStep? M st fmhaNormMul = some st' ∧
        (f32SignedValue (st'.regs 218 k) -
          f32SignedValue (st.regs 74 k) * f32SignedValue (st.regs 4 0)).abs ≤
          M.mulErr (st.regs 74 k) (st.regs 4 0)) ∧
  (∀ (M : Fp32AluModel) (st : TlaState),
    M.madOk (st.regs 7 0) (st.regs 2 4) (st.regs 1 2) →
      ∃ st', tlaAluFloatStateStep? M st lseMad = some st' ∧
        (f32SignedValue (st'.regs 2 1) -
          (f32SignedValue (st.regs 7 0) * f32SignedValue (st.regs 2 4) +
            f32SignedValue (st.regs 1 2))).abs ≤
          M.madErr (st.regs 7 0) (st.regs 2 4) (st.regs 1 2))

theorem fp32_alu_model_summary : Fp32AluModelSummary :=
  ⟨fun a b h => fp32MulModel.mul_value a b h,
    fmhaNormMul_float_value, lseMad_float_value⟩

set_option maxRecDepth 10000000 in
/-- Finite-normal FP32 addition: exact scaling, normal result and half-ulp. -/
def Fp32AddSummary : Prop :=
  (∀ a b : Word, f32AddOk a b →
    (f32SignedValue (f32AddNormal a b) -
      (f32SignedValue a + f32SignedValue b)).abs ≤
        f32HalfUlp (f32AddNormal a b)) ∧
  (∀ a b : Word, 2 ^ 174 ≤ f32AddMag a b →
    f32AddExp (f32AddMag a b) ≤ 254 → f32Normal (f32AddNormal a b)) ∧
  (∀ a b : Word, 174 ≤ Nat.log2 (f32AddMag a b) →
    f32AddExp (f32AddMag a b) ≤ 254 →
      f32Scaled300 (f32AddNormal a b) = f32AddRounded (f32AddMag a b))

theorem fp32_add_summary : Fp32AddSummary :=
  ⟨fp32Add_value, f32AddNormal_normal, f32AddNormal_scaled300⟩

set_option maxRecDepth 10000000 in
/-- Finite-normal FP32 FMA: exact sum, normal encoding and half-ulp bound. -/
def Fp32FmaSummary : Prop :=
  (∀ a b c : Word,
    ((fmaScaledInt a b c : Int) : Rat) / (2 : Rat) ^ 300 =
      f32SignedValue a * f32SignedValue b + f32SignedValue c) ∧
  (∀ (a b c : Word), FmaNormalInputs a b c →
    2 ^ 174 ≤ (fmaScaledInt a b c).natAbs →
    fmaRoundedFine (fmaScaledInt a b c).natAbs < 2 ^ 428 →
      (f32SignedValue (fmaResultWord a b c) -
        (f32SignedValue a * f32SignedValue b + f32SignedValue c)).abs ≤
          f32HalfUlp (fmaResultWord a b c)) ∧
  (∀ Z : Int, 2 ^ 174 ≤ Z.natAbs →
    fmaRoundedFine Z.natAbs < 2 ^ 428 →
      decodeF32 (fmaResultWordOfZ Z) =
        .normal (decide (Z < 0)) (fmaResultExp Z.natAbs)
          (fmaResultSig Z.natAbs - 2 ^ 23))

theorem fp32_fma_summary : Fp32FmaSummary :=
  ⟨fmaScaledInt_value, fmaResult_halfUlp, fmaResult_normal⟩

set_option maxRecDepth 10000000 in
/-- The concrete FP32 ALU model and its mul/FMA applications. -/
def Fp32AluConcreteSummary : Prop :=
  (∀ (a b c : Word), f32FmaOk a b c →
    (f32SignedValue (fmaResultWord a b c) -
      (f32SignedValue a * f32SignedValue b + f32SignedValue c)).abs ≤
        f32HalfUlp (fmaResultWord a b c)) ∧
  (∀ (st : TlaState) (k : Nat), k < 16 → f32MulOk (st.regs 74 k) (st.regs 4 0) →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st fmhaNormMul = some st' ∧
      (f32SignedValue (st'.regs 218 k) -
        f32SignedValue (st.regs 74 k) * f32SignedValue (st.regs 4 0)).abs ≤
          f32HalfUlp (fp32Mul (st.regs 74 k) (st.regs 4 0))) ∧
  (∀ st : TlaState, f32FmaOk (st.regs 7 0) (st.regs 2 4) (st.regs 1 2) →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseMad = some st' ∧
      (f32SignedValue (st'.regs 2 1) -
        (f32SignedValue (st.regs 7 0) * f32SignedValue (st.regs 2 4) +
          f32SignedValue (st.regs 1 2))).abs ≤
        f32HalfUlp (fmaResultWord (st.regs 7 0) (st.regs 2 4) (st.regs 1 2)))

theorem fp32_alu_concrete_summary : Fp32AluConcreteSummary :=
  ⟨fp32Fma_value, fmhaNormMul_value_concrete, lseMad_value_concrete⟩

set_option maxRecDepth 10000000 in
/-- The softmax denominator add under the concrete FP32 model. -/
def FmhaSumFloatSummary : Prop :=
  ∀ (st : TlaState) (k : Nat), k < 16 →
    f32AddOk (st.regs 7 k) (st.regs 4 k) →
      ∃ st', tlaAluFloatStateStep? fp32AluModel st fmhaSumFinal = some st' ∧
        (f32SignedValue (st'.regs 4 k) -
          (f32SignedValue (st.regs 7 k) + f32SignedValue (st.regs 4 k))).abs ≤
          f32HalfUlp (f32AddNormal (st.regs 7 k) (st.regs 4 k))

theorem fmha_sum_float_summary : FmhaSumFloatSummary :=
  fmhaSumFinal_float_value

set_option maxRecDepth 10000000 in
/-- All 76 epilogue normalization muls under the concrete FP32 model. -/
def FmhaNormAllFloatSummary : Prop :=
  fmhaNormMulEntries = fmhaNormMulEntriesExtracted ∧
  fmhaNormMulEntries.length = 76 ∧
  fmhaNormMulEntries.all fmhaNormMulEntryMatches = true ∧
  fmhaNormMulEntries.all (fun e => e.src2Sub < 16) = true ∧
  (∀ (st : TlaState) (a : TlaAlu) (g g1 g2 : Grf) (i : Nat),
    a.op = .mul → a.dst = .r g → a.src1 = .reg g1 → a.src2 = .reg g2 →
    a.src3 = none → g.hstride = 1 →
    a.exec.laneActive (if a.exec.noMask then i else a.exec.offset + i) = true →
    f32MulOk (st.regs g1.num (srcIndex g1 i))
      (st.regs g2.num (srcIndex g2 i)) →
      ∃ st', tlaAluFloatStateStep? fp32AluModel st a = some st' ∧
        st'.regs g.num (g.dstIndex i) =
          fp32Mul (st.regs g1.num (srcIndex g1 i))
            (st.regs g2.num (srcIndex g2 i)) ∧
        (f32SignedValue (st'.regs g.num (g.dstIndex i)) -
          f32SignedValue (st.regs g1.num (srcIndex g1 i)) *
            f32SignedValue (st.regs g2.num (srcIndex g2 i))).abs ≤
          f32HalfUlp (fp32Mul (st.regs g1.num (srcIndex g1 i))
            (st.regs g2.num (srcIndex g2 i))))

theorem fmha_norm_all_float_summary : FmhaNormAllFloatSummary :=
  ⟨fmhaNormMulEntries_eq_extracted, fmhaNormMulEntries_length,
    fmhaNormMulEntries_parse, fmhaNormMulEntries_src2Sub_lt,
    fp32AluMul_lane_value⟩

set_option maxRecDepth 10000000 in
/-- The LSE MUFU specs and the software log2 anchors. -/
def Fp32LseLogSummary : Prop :=
  (∀ (m : MufuModel), m.Spec → ∀ rf : RegFile,
    m.toRat (rf 4 0) ≠ 0 →
      (m.toRat (TlaMath.step m rf lseInv 2 2) -
        m.invRef (m.toRat (rf 4 0))).abs ≤ m.invErr) ∧
  (∀ (m : MufuModel), m.Spec → ∀ rf : RegFile,
    0 < m.toRat (rf 2 2) →
      (m.toRat (TlaMath.step m rf lseLog 2 4) -
        m.logRef (m.toRat (rf 2 2))).abs ≤ m.logErr) ∧
  (∀ st : TlaState,
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogMant = some st' ∧
      st'.regs 2 1 = st.regs 2 2 &&& 8388607) ∧
  (∀ st : TlaState,
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogExp = some st' ∧
      st'.regs 2 1 = (st.regs 2 2).sshiftRight 23) ∧
  (∀ st : TlaState, f32FmaOk (st.regs 2 1) (st.regs 1 3) (st.regs 2 3) →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogFinal = some st' ∧
      st'.regs 2 4 = fmaResultWord (st.regs 2 1) (st.regs 1 3) (st.regs 2 3) ∧
      (f32SignedValue (st'.regs 2 4) -
        (f32SignedValue (st.regs 2 1) * f32SignedValue (st.regs 1 3) +
          f32SignedValue (st.regs 2 3))).abs ≤
        f32HalfUlp (fmaResultWord (st.regs 2 1) (st.regs 1 3) (st.regs 2 3)))

theorem fp32_lse_log_summary : Fp32LseLogSummary :=
  ⟨lseInv_spec, lseLog_spec, lseLogMant_float_value, lseLogExp_float_value,
    lseLogFinal_float_value⟩

set_option maxRecDepth 10000000 in
/-- The LSE `mad` word law and the `mad`-move-store composition. -/
def Fp32LseStoreSummary : Prop :=
  (∀ (M : Fp32AluModel) (st : TlaState),
    ∃ st', tlaAluFloatStateStep? M st lseMad = some st' ∧
      st'.regs 2 1 = M.mad (st.regs 7 0) (st.regs 2 4) (st.regs 1 2)) ∧
  (∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word),
    f32FmaOk (st.regs 7 0) (st.regs 2 4) (st.regs 1 2) →
    ∀ (st1 : TlaState),
      tlaAluFloatStateStep? fp32AluModel st lseMad = some st1 →
    ∀ (st2 : TlaState),
      st2 = { st1 with regs := tlaMovStep st1.regs lseMov } →
    ∀ (a : TlaAddr), parseTlaAddr lseStore5.addr = some a →
    ∀ (p : TlaState × TlaMem),
      tlaBlock2dStoreW? st2 mem bti ⟨5, 1⟩ lseStore5 = some p →
    ∀ (col : Nat), col < 8 → lseStore5.exec.elementActive col = true →
      p.2.loadTile (a.effAddr st2 bti) col =
        fmaResultWord (st.regs 7 0) (st.regs 2 4) (st.regs 1 2))

theorem fp32_lse_store_summary : Fp32LseStoreSummary :=
  ⟨lseMad_float_word, lseMad_mov_store5_concrete⟩

set_option maxRecDepth 10000000 in
/-- The LSE Horner chain under the concrete FP32 model. -/
def Fp32LseHornerSummary : Prop :=
  (∀ (st : TlaState) (c : Nat), f32FmaOk (st.regs 1 c) (st.regs 2 2) (st.regs 2 1) →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 1 c) (st.regs 2 2) (st.regs 2 1) ∧
      (f32SignedValue (st'.regs 2 1) -
        (f32SignedValue (st.regs 1 c) * f32SignedValue (st.regs 2 2) +
          f32SignedValue (st.regs 2 1))).abs ≤
        f32HalfUlp (fmaResultWord (st.regs 1 c) (st.regs 2 2) (st.regs 2 1))) ∧
  (∀ (st : TlaState) (c : Nat),
    ∃ st', tlaAluFloatStateStep? fp32AluModel st (fmhaHornerStep c) = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 1 c) (st.regs 2 2) (st.regs 2 1)) ∧
  (∀ (st st' : TlaState) (cs : List Nat), cs.all (fun c => c ≠ 2) →
    runHornerStepsFloat st cs = some st' →
      st'.regs 2 1 =
        hornerEvalConcrete (cs.map (fun c => st.regs 1 c)) (st.regs 2 2)
          (st.regs 2 1)) ∧
  (∀ (st st' : TlaState),
    runHornerStepsFloat st [12, 13, 11, 10, 7, 6, 5] = some st' →
      st'.regs 2 1 =
        hornerEvalConcrete [st.regs 1 12, st.regs 1 13, st.regs 1 11,
          st.regs 1 10, st.regs 1 7, st.regs 1 6, st.regs 1 5]
          (st.regs 2 2) (st.regs 2 1))

theorem fp32_lse_horner_summary : Fp32LseHornerSummary :=
  ⟨fmhaHornerStep_float_value, fmhaHornerStep_float_word,
    runHornerStepsFloat_value, lseHornerChain_float_value⟩

set_option maxRecDepth 10000000 in
/-- The accumulated LSE Horner chain-error bound. -/
def Fp32LseHornerErrSummary : Prop :=
  (∀ (st st' : TlaState) (cs : List Nat), HornerOK st cs →
    runHornerStepsFloat st cs = some st' →
      (f32SignedValue (st'.regs 2 1) -
        hornerEvalRat (cs.map (fun c => f32SignedValue (st.regs 1 c)))
          (f32SignedValue (st.regs 2 2)) (f32SignedValue (st.regs 2 1))).abs
        ≤ hornerErrBound st cs) ∧
  (∀ (st st' : TlaState), HornerOK st [12, 13, 11, 10, 7, 6, 5] →
    runHornerStepsFloat st [12, 13, 11, 10, 7, 6, 5] = some st' →
      (f32SignedValue (st'.regs 2 1) -
        hornerEvalRat [f32SignedValue (st.regs 1 12), f32SignedValue (st.regs 1 13),
          f32SignedValue (st.regs 1 11), f32SignedValue (st.regs 1 10),
          f32SignedValue (st.regs 1 7), f32SignedValue (st.regs 1 6),
          f32SignedValue (st.regs 1 5)]
          (f32SignedValue (st.regs 2 2)) (f32SignedValue (st.regs 2 1))).abs
        ≤ hornerErrBound st [12, 13, 11, 10, 7, 6, 5])

theorem fp32_lse_horner_err_summary : Fp32LseHornerErrSummary :=
  ⟨runHornerStepsFloat_error, lseHornerChain_error⟩

set_option maxRecDepth 10000000 in
/-- The seven software-log2 float arithmetic sites. -/
structure Fp32LseLogPathSummary where
  scale : ∀ st : TlaState, f32MulOk (st.regs 2 2) lseTwoPow23 →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogScale = some st' ∧
      st'.regs 2 3 = fp32Mul (st.regs 2 2) lseTwoPow23
  oneSub : ∀ st : TlaState, f32AddOk (st.regs 2 6) lseNegOneWord →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogOneSub = some st' ∧
      st'.regs 2 2 = f32AddNormal (st.regs 2 6) lseNegOneWord
  expAdd : ∀ st : TlaState, f32AddOk (st.regs 2 7) (st.regs 2 1) →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogExpAdd = some st' ∧
      st'.regs 2 3 = f32AddNormal (st.regs 2 7) (st.regs 2 1)
  initMad : ∀ st : TlaState,
    f32FmaOk (st.regs 1 14) (st.regs 1 15) (st.regs 2 2) →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogInitMad = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 1 14) (st.regs 1 15) (st.regs 2 2)
  square : ∀ st : TlaState, f32MulOk (st.regs 2 2) (st.regs 2 1) →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogSquare = some st' ∧
      st'.regs 2 1 = fp32Mul (st.regs 2 2) (st.regs 2 1)
  squareMad : ∀ st : TlaState,
    f32FmaOk (st.regs 2 2) (st.regs 2 2) (st.regs 2 1) →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogSquareMad = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 2 2) (st.regs 2 2) (st.regs 2 1)
  finalMad : ∀ st : TlaState,
    f32FmaOk (st.regs 2 1) (st.regs 1 4) (st.regs 2 3) →
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogFinalMad = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 2 1) (st.regs 1 4) (st.regs 2 3)

theorem fp32_lse_log_path_summary : Fp32LseLogPathSummary :=
  { scale := fun st hok => by
      obtain ⟨st', hstep, hword, _⟩ := lseLogScale_float_value st hok
      exact ⟨st', hstep, hword⟩
    oneSub := fun st hok => by
      obtain ⟨st', hstep, hword, _⟩ := lseLogOneSub_float_value st hok
      exact ⟨st', hstep, hword⟩
    expAdd := fun st hok => by
      obtain ⟨st', hstep, hword, _⟩ := lseLogExpAdd_float_value st hok
      exact ⟨st', hstep, hword⟩
    initMad := fun st hok => by
      obtain ⟨st', hstep, hword, _⟩ := lseLogInitMad_float_value st hok
      exact ⟨st', hstep, hword⟩
    square := fun st hok => by
      obtain ⟨st', hstep, hword, _⟩ := lseLogSquare_float_value st hok
      exact ⟨st', hstep, hword⟩
    squareMad := fun st hok => by
      obtain ⟨st', hstep, hword, _⟩ := lseLogSquareMad_float_value st hok
      exact ⟨st', hstep, hword⟩
    finalMad := fun st hok => by
      obtain ⟨st', hstep, hword, _⟩ := lseLogFinalMad_float_value st hok
      exact ⟨st', hstep, hword⟩ }

set_option maxRecDepth 10000000 in
/-- The LSE software-path control predicates and remaining data sites. -/
structure Fp32LseControlSummary where
  posCmp : ∀ st : TlaState,
    TlaCmp.step st lsePosCmp =
      { st with flags := (writeBank st.flags 3 0
          (if lsePosCmp.holds st then 1 else 0)) }
  finiteCmp : ∀ st : TlaState, st.flags 3 0 ≠ 0 →
    TlaCmp.step st lseFiniteCmp =
      { st with flags := (writeBank st.flags 3 0
          (if lseFiniteCmp.holds st then 1 else 0)) }
  absMask : ∀ st : TlaState,
    ∃ st', tlaAluStateStep? st lseAbsMask = some st' ∧
      st'.regs 2 1 = st.regs 2 2 &&& 0x7FFFFFFF
  sel7 : ∀ st : TlaState,
    TlaSel.value st lseLogSel7 0 =
      (if st.flags 3 1 = 0 then (0#32 : Word) else st.regs 2 1)
  sel1 : ∀ st : TlaState,
    TlaSel.value st lseLogSel1 0 =
      (if st.flags 3 1 = 0 then st.regs 2 2 else st.regs 2 3)
  biasSub : ∀ st : TlaState,
    ∃ st', tlaAluStateStep? st lseLogBiasSub = some st' ∧
      st'.regs 2 2 = st.regs 2 1 + (BitVec.ofInt 32 (-1059760811))
  biasAdd : ∀ st : TlaState,
    ∃ st', tlaAluStateStep? st lseLogBiasAdd = some st' ∧
      st'.regs 2 6 = st.regs 2 1 + (BitVec.ofInt 32 1059760811)
  mov : ∀ rf : RegFile, tlaMovStep rf lseLogMov 2 1 = rf 2 1
  jumpTarget : tlaLabelPc lseCode "_0_136" = some 1948
  softwarePath : ∀ st st1 st2 st3 : TlaState,
    0#32 < st.regs 2 2 →
    (st.regs 2 2 &&& 0x7FFFFFFF) < (0x7F800000 : Word) →
    TlaCmp.step st lsePosCmp = st1 →
    tlaAluStateStep? st1 lseAbsMask = some st2 →
    TlaCmp.step st2 lseFiniteCmp = st3 →
    (parseTlaCond lseFiniteJmp.predicate).taken st3 = true

theorem fp32_lse_control_summary : Fp32LseControlSummary :=
  { posCmp := lsePosCmp_step
    finiteCmp := lseFiniteCmp_step
    absMask := lseAbsMask_value
    sel7 := lseLogSel7_value
    sel1 := lseLogSel1_value
    biasSub := lseLogBiasSub_value
    biasAdd := lseLogBiasAdd_value
    mov := lseLogMov_value
    jumpTarget := lseFiniteJmp_target
    softwarePath := lseSoftwarePath }

set_option maxRecDepth 10000000 in
/-- The 1950-1953 exponent select chain. -/
structure Fp32LseSelectChainSummary where
  neg23 : ∀ rf : RegFile,
    tlaMovStep rf lseLogNeg23 2 1 = BitVec.ofInt 32 (0xC1B80000 : Int)
  sel7 : ∀ st : TlaState,
    (TlaSel.step st lseLogSel7).regs 2 7 = TlaSel.value st lseLogSel7 0
  sel1 : ∀ st : TlaState,
    (TlaSel.step st lseLogSel1).regs 2 1 = TlaSel.value st lseLogSel1 0
  chain : ∀ st st1 st2 st3 : TlaState,
    st1 = { st with regs := tlaMovStep st.regs lseLogNeg23 } →
    st2 = TlaSel.step st1 lseLogSel7 →
    st3 = TlaSel.step st2 lseLogSel1 →
    st2.regs 2 7 =
        (if st.flags 3 1 = 0 then (0#32 : Word)
          else BitVec.ofInt 32 (0xC1B80000 : Int)) ∧
      st3.regs 2 1 =
        (if st.flags 3 1 = 0 then st.regs 2 2 else st.regs 2 3)

theorem fp32_lse_select_chain_summary : Fp32LseSelectChainSummary :=
  { neg23 := lseLogNeg23_value
    sel7 := lseLogSel7_step
    sel1 := lseLogSel1_step
    chain := lseLogSelectChain }

set_option maxRecDepth 10000000 in
/-- The state-threaded LSE software-log2 chain. -/
structure Fp32LseChainSummary where
  alu : ∀ st : TlaState,
    ∃ st', runLseOps st lseAluOps = some st' ∧
      st'.regs 2 4 = lseAluWord st
  software : ∀ st st1 st2 st3 : TlaState,
    st1 = { st with regs := tlaMovStep st.regs lseLogNeg23 } →
    st2 = TlaSel.step st1 lseLogSel7 →
    st3 = TlaSel.step st2 lseLogSel1 →
    ∃ st', runLseOps st3 lseAluOps = some st' ∧
      st'.regs 2 4 = lseAluWord st3 ∧
      st3.regs 2 1 =
        (if st.flags 3 1 = 0 then st.regs 2 2 else st.regs 2 3) ∧
      st3.regs 2 7 =
        (if st.flags 3 1 = 0 then (0#32 : Word)
          else BitVec.ofInt 32 (0xC1B80000 : Int))

theorem fp32_lse_chain_summary : Fp32LseChainSummary :=
  { alu := lseAluChain
    software := lseSoftwareChain }

set_option maxRecDepth 10000000 in
/-- The LSE output chain through the PC 1979 store. -/
structure Fp32LseOutputSummary where
  value : ∀ (st4 st5 st6 : TlaState) (mem : TlaMem) (bti : Nat → Word),
    f32FmaOk (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2) →
    tlaAluFloatStateStep? fp32AluModel st4 lseMad = some st5 →
    st6 = { st5 with regs := tlaMovStep st5.regs lseMov } →
    ∀ (a : TlaAddr), parseTlaAddr lseStore5.addr = some a →
    ∀ (p : TlaState × TlaMem),
      tlaBlock2dStoreW? st6 mem bti ⟨5, 1⟩ lseStore5 = some p →
    ∀ (col : Nat), col < 8 → lseStore5.exec.elementActive col = true →
      p.2.loadTile (a.effAddr st6 bti) col =
        fmaResultWord (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2)
  ofAlu : ∀ (st3 st4 st5 st6 : TlaState) (mem : TlaMem) (bti : Nat → Word),
    runLseOps st3 lseAluOps = some st4 →
    f32FmaOk (st4.regs 7 0) (lseAluWord st3) (st4.regs 1 2) →
    tlaAluFloatStateStep? fp32AluModel st4 lseMad = some st5 →
    st6 = { st5 with regs := tlaMovStep st5.regs lseMov } →
    ∀ (a : TlaAddr), parseTlaAddr lseStore5.addr = some a →
    ∀ (p : TlaState × TlaMem),
      tlaBlock2dStoreW? st6 mem bti ⟨5, 1⟩ lseStore5 = some p →
    ∀ (col : Nat), col < 8 → lseStore5.exec.elementActive col = true →
      p.2.loadTile (a.effAddr st6 bti) col =
        fmaResultWord (st4.regs 7 0) (lseAluWord st3) (st4.regs 1 2)
  error : ∀ (st4 st5 st6 : TlaState) (mem : TlaMem) (bti : Nat → Word),
    f32FmaOk (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2) →
    tlaAluFloatStateStep? fp32AluModel st4 lseMad = some st5 →
    st6 = { st5 with regs := tlaMovStep st5.regs lseMov } →
    ∀ (a : TlaAddr), parseTlaAddr lseStore5.addr = some a →
    ∀ (p : TlaState × TlaMem),
      tlaBlock2dStoreW? st6 mem bti ⟨5, 1⟩ lseStore5 = some p →
    ∀ (col : Nat), col < 8 → lseStore5.exec.elementActive col = true →
      (f32SignedValue (p.2.loadTile (a.effAddr st6 bti) col) -
        (f32SignedValue (st4.regs 7 0) * f32SignedValue (st4.regs 2 4) +
          f32SignedValue (st4.regs 1 2))).abs ≤
        f32HalfUlp (fmaResultWord (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2))

theorem fp32_lse_output_summary : Fp32LseOutputSummary :=
  { value := lseOutputChain
    ofAlu := lseOutputChain_ofAlu
    error := lseOutputChain_error }

set_option maxRecDepth 10000000 in
/-- The full PC 1940-1979 LSE chain for the software-log2 path. -/
def Fp32LseFullChainSummary : Prop :=
  ∀ (M : MufuModel) (hm : M.Spec)
    (st0 st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 : TlaState)
    (mem : TlaMem) (bti : Nat → Word),
    M.toRat (st0.regs 4 0) ≠ 0 →
    st1 = { st0 with regs := TlaMath.step M st0.regs lseInv } →
    0#32 < st1.regs 2 2 →
    (st1.regs 2 2 &&& 0x7FFFFFFF) < (0x7F800000 : Word) →
    TlaCmp.step st1 lsePosCmp = st2 →
    tlaAluStateStep? st2 lseAbsMask = some st3 →
    TlaCmp.step st3 lseFiniteCmp = st4 →
    st5 = { st4 with regs := tlaMovStep st4.regs lseLogNeg23 } →
    st6 = TlaSel.step st5 lseLogSel7 →
    st7 = TlaSel.step st6 lseLogSel1 →
    runLseOps st7 lseAluOps = some st8 →
    f32FmaOk (st8.regs 7 0) (lseAluWord st7) (st8.regs 1 2) →
    tlaAluFloatStateStep? fp32AluModel st8 lseMad = some st9 →
    st10 = { st9 with regs := tlaMovStep st9.regs lseMov } →
    ∀ (a : TlaAddr), parseTlaAddr lseStore5.addr = some a →
    ∀ (p : TlaState × TlaMem),
      tlaBlock2dStoreW? st10 mem bti ⟨5, 1⟩ lseStore5 = some p →
    ∀ (col : Nat), col < 8 → lseStore5.exec.elementActive col = true →
      (M.toRat (st1.regs 2 2) - M.invRef (M.toRat (st0.regs 4 0))).abs ≤
          M.invErr ∧
        (parseTlaCond lseFiniteJmp.predicate).taken st4 = true ∧
        st6.regs 2 7 =
          (if st4.flags 3 1 = 0 then (0#32 : Word)
            else BitVec.ofInt 32 (0xC1B80000 : Int)) ∧
        st7.regs 2 1 =
          (if st4.flags 3 1 = 0 then st4.regs 2 2 else st4.regs 2 3) ∧
        st8.regs 2 4 = lseAluWord st7 ∧
        p.2.loadTile (a.effAddr st10 bti) col =
          fmaResultWord (st8.regs 7 0) (lseAluWord st7) (st8.regs 1 2)

theorem fp32_lse_full_chain_summary : Fp32LseFullChainSummary := lseFullChain

set_option maxRecDepth 10000000 in
/-- The PC 1940-1944 inv/branch prefix. -/
structure Fp32LseInvBranchSummary where
  run : ∀ (M : MufuModel), M.Spec → ∀ st0 : TlaState,
    M.toRat (st0.regs 4 0) ≠ 0 →
    0#32 < (TlaMath.step M st0.regs lseInv) 2 2 →
    (((TlaMath.step M st0.regs lseInv) 2 2) &&& 0x7FFFFFFF) < (0x7F800000 : Word) →
      ∃ st4, runLseOpsM M st0 lseBranchOps = some st4 ∧
        (M.toRat (st4.regs 2 2) - M.invRef (M.toRat (st0.regs 4 0))).abs ≤ M.invErr ∧
        (parseTlaCond lseFiniteJmp.predicate).taken st4 = true

theorem fp32_lse_inv_branch_summary : Fp32LseInvBranchSummary :=
  { run := lseInvBranchPrefix }

set_option maxRecDepth 10000000 in
/-- Model-aware LSE runner composition laws. -/
structure Fp32LseRunComposeSummary where
  op : ∀ (M : MufuModel) (st : TlaState) (ops : List LseOp),
    runLseOpsM M st (ops.map .op) = runLseOps st ops
  append : ∀ (M : MufuModel) (st : TlaState) (a b : List LseOpM),
    runLseOpsM M st (a ++ b) =
      (runLseOpsM M st a).bind (fun st' => runLseOpsM M st' b)
  prefixRun : ∀ (M : MufuModel) (st4 st5 st6 st7 : TlaState),
    st5 = { st4 with regs := tlaMovStep st4.regs lseLogNeg23 } →
    st6 = TlaSel.step st5 lseLogSel7 →
    st7 = TlaSel.step st6 lseLogSel1 →
      runLseOpsM M st4 lsePrefixOps = some st7
  appendRun : ∀ (M : MufuModel) (st4 st7 stF : TlaState)
    (tail : List LseOpM),
    runLseOpsM M st4 lsePrefixOps = some st7 →
    runLseOpsM M st7 tail = some stF →
      runLseOpsM M st4 (lsePrefixOps ++ tail) = some stF

theorem fp32_lse_run_compose_summary : Fp32LseRunComposeSummary :=
  { op := runLseOpsM_op
    append := runLseOpsM_append
    prefixRun := lsePrefixRun
    appendRun := lsePrefixRun_append }

set_option maxRecDepth 10000000 in
/-- Generic full-run composition laws for the LSE runner. -/
structure Fp32LseFullRunSummary where
  branchPrefix : ∀ (M : MufuModel) (st0 st4 st7 stF : TlaState)
    (tail : List LseOpM),
    runLseOpsM M st0 lseBranchOps = some st4 →
    runLseOpsM M st4 lsePrefixOps = some st7 →
    runLseOpsM M st7 tail = some stF →
      runLseOpsM M st0 (lseBranchOps ++ (lsePrefixOps ++ tail)) = some stF
  tail : ∀ (M : MufuModel) (st7 st8 stF : TlaState) (tail : List LseOpM),
    runLseOpsM M st7 (lseAluOps.map .op) = some st8 →
    runLseOpsM M st8 tail = some stF →
      runLseOpsM M st7 (lseAluOps.map .op ++ tail) = some stF

theorem fp32_lse_full_run_summary : Fp32LseFullRunSummary :=
  { branchPrefix := lseFullRunCompose
    tail := lseTailCompose }

set_option maxRecDepth 10000000 in
/-- The single-run LSE chain over an abstract full op list. -/
structure Fp32LseFullRunChainSummary where
  run : ∀ (M : MufuModel) (st0 st4 st7 st8 stF : TlaState)
    (ops : List LseOpM),
    ops = lseBranchOps ++ (lsePrefixOps ++ (lseAluOps.map .op ++ lseOutputOps)) →
    runLseOpsM M st0 lseBranchOps = some st4 →
    runLseOpsM M st4 lsePrefixOps = some st7 →
    runLseOpsM M st7 (lseAluOps.map .op) = some st8 →
    runLseOpsM M st8 lseOutputOps = some stF →
      runLseOpsM M st0 ops = some stF

theorem fp32_lse_full_run_chain_summary : Fp32LseFullRunChainSummary :=
  { run := lseFullRunChain }

set_option maxRecDepth 10000000 in
/-- FP32 value bound for any epilogue O-store window. -/
structure Fp32OStoreWindowSummary where
  value : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (base : Nat)
    (srcOf recOf : Nat → Nat),
    tlaBlock2dStoreW? st mem bti ⟨base, 8⟩ b = some p →
    ∀ (a : TlaAddr), parseTlaAddr b.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
    b.exec.elementActive (row * 8 + col) = true →
    st.regs (base + row) col =
      fp32Mul (st.regs (srcOf row) col) (st.regs (recOf row) 0) →
    f32MulOk (st.regs (srcOf row) col) (st.regs (recOf row) 0) →
      (f32SignedValue (p.2.loadTile (a.effAddr st bti) (row * 8 + col)) -
        f32SignedValue (st.regs (srcOf row) col) *
          f32SignedValue (st.regs (recOf row) 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs (srcOf row) col) (st.regs (recOf row) 0))

theorem fp32_o_store_window_summary : Fp32OStoreWindowSummary :=
  { value := storeWindow_fp32_value }

set_option maxRecDepth 1000000 in
/-- Coverage census of the epilogue O-store normalization table. -/
structure Fp32OStoreCoverageSummary where
  coverage : fmhaOStoreBases.map (fun b => (b, storeCovered b)) =
    [(218, 8), (210, 8), (202, 8), (7, 8), (15, 8), (23, 8), (31, 8),
     (39, 8), (47, 8), (55, 4), (63, 0), (71, 0), (79, 0), (87, 0),
     (95, 0), (103, 0)]
  total : (fmhaOStoreBases.map storeCovered).sum = 76
  full : (fmhaOStoreBases.filter (fun b => storeCovered b = 8)).length = 9
  missing : (fmhaOStoreBases.map (fun b => 8 - storeCovered b)).sum = 52

theorem fp32_o_store_coverage_summary : Fp32OStoreCoverageSummary :=
  { coverage := fmhaOStoreCoverage
    total := fmhaOStoreCoverage_total
    full := fmhaOStoreCoverage_full
    missing := fmhaOStoreCoverage_missing }

set_option maxRecDepth 1000000 in
/-- The complete 128-mul epilogue normalization table and full coverage. -/
structure Fp32OStoreCoverageAllSummary where
  eqExtracted : fmhaNormMulEntriesAll = fmhaNormMulEntriesAllExtracted
  length : fmhaNormMulEntriesAll.length = 128
  parse : fmhaNormMulEntriesAll.all fmhaNormMulEntryMatches = true
  src2Sub : fmhaNormMulEntriesAll.all (fun e => e.src2Sub < 16) = true
  coverage : fmhaOStoreBases.map (fun b => (b, storeCoveredAll b)) =
    [(218, 8), (210, 8), (202, 8), (7, 8), (15, 8), (23, 8), (31, 8),
     (39, 8), (47, 8), (55, 8), (63, 8), (71, 8), (79, 8), (87, 8),
     (95, 8), (103, 8)]
  total : (fmhaOStoreBases.map storeCoveredAll).sum = 128
  missing : (fmhaOStoreBases.map (fun b => 8 - storeCoveredAll b)).sum = 0

theorem fp32_o_store_coverage_all_summary : Fp32OStoreCoverageAllSummary :=
  { eqExtracted := fmhaNormMulEntriesAll_eq_extracted
    length := fmhaNormMulEntriesAll_length
    parse := fmhaNormMulEntriesAll_parse
    src2Sub := fmhaNormMulEntriesAll_src2Sub_lt
    coverage := fmhaOStoreCoverageAll
    total := fmhaOStoreCoverageAll_total
    missing := fmhaOStoreCoverageAll_missing }

set_option maxRecDepth 1000000 in
/-- FP32 value laws for the complete normalization table. -/
structure Fp32OStoreNormAllValueSummary where
  aluParse : ∀ e : FmhaNormMulEntry, e ∈ fmhaNormMulEntriesAll →
    (fmhaParsedAt e.pc).bind parseTlaAluPlain = some (fmhaNormMulEntryAlu e)
  value : ∀ (e : FmhaNormMulEntry), e ∈ fmhaNormMulEntriesAll →
    ∀ (st : TlaState) (k : Nat), k < 16 →
    f32MulOk (st.regs e.src1Reg (e.src1Sub + k)) (st.regs 4 e.src2Sub) →
      ∃ st', tlaAluFloatStateStep? fp32AluModel st (fmhaNormMulEntryAlu e) = some st' ∧
        st'.regs e.dstReg k =
          fp32Mul (st.regs e.src1Reg (e.src1Sub + k)) (st.regs 4 e.src2Sub) ∧
        (f32SignedValue (st'.regs e.dstReg k) -
          f32SignedValue (st.regs e.src1Reg (e.src1Sub + k)) *
            f32SignedValue (st.regs 4 e.src2Sub)).abs ≤
          f32HalfUlp (fp32Mul (st.regs e.src1Reg (e.src1Sub + k)) (st.regs 4 e.src2Sub))

theorem fp32_o_store_norm_all_value_summary : Fp32OStoreNormAllValueSummary :=
  { aluParse := fmhaNormMulEntriesAll_alu_spec
    value := fun e _ => fmhaNormMulEntryAlu_float_value e }

set_option maxRecDepth 1000000 in
/-- Scheduling properties of the 128 normalization muls. -/
structure Fp32OStoreNormOrderSummary where
  dstRange : fmhaNormDstRegsAll.all (fun d =>
    decide (7 ≤ d ∧ d ≤ 110 ∨ 202 ≤ d ∧ d ≤ 225)) = true
  dstNodup : fmhaNormDstRegsAll.Nodup
  readBeforeWrite : fmhaNormMulEntriesAll.all (fun e =>
    fmhaNormMulEntriesAll.all (fun e' =>
      if e'.dstReg = e.src1Reg then decide (e.pc < e'.pc) else true)) = true

theorem fp32_o_store_norm_order_summary : Fp32OStoreNormOrderSummary :=
  { dstRange := fmhaNormDstRegsAll_range
    dstNodup := fmhaNormDstRegsAll_nodup
    readBeforeWrite := fmhaNorm_read_before_write }

set_option maxRecDepth 1000000 in
/-- The 128-entry normalization op list and its PC ordering. -/
structure Fp32OStoreNormOpsSummary where
  length : fmhaNormMulOps.length = 128
  sorted : sortedNat fmhaNormPcsAll = true
  nodup : fmhaNormPcsAll.Nodup

theorem fp32_o_store_norm_ops_summary : Fp32OStoreNormOpsSummary :=
  { length := fmhaNormMulOps_length
    sorted := fmhaNormPcsAll_sorted
    nodup := fmhaNormPcsAll_nodup }

set_option maxRecDepth 1000000 in
/-- The first epilogue window runs end to end. -/
structure Fp32OStoreFirstWindowSummary where
  run : ∀ st : TlaState,
    ∃ st', runLseOps st firstNormOps = some st' ∧
      (∀ k < 16, st'.regs 218 k = fp32Mul (st.regs 74 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 219 k = fp32Mul (st.regs 75 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 220 k = fp32Mul (st.regs 76 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 221 k = fp32Mul (st.regs 77 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 222 k = fp32Mul (st.regs 78 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 223 k = fp32Mul (st.regs 79 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 224 k = fp32Mul (st.regs 80 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 225 k = fp32Mul (st.regs 81 k) (st.regs 4 7))

theorem fp32_o_store_first_window_summary : Fp32OStoreFirstWindowSummary :=
  { run := firstNormRun }

set_option maxRecDepth 1000000 in
/-- The second epilogue window runs end to end and matches the table slice. -/
structure Fp32OStoreSecondWindowSummary where
  table : (fmhaNormMulEntriesAll.drop 8).take 8 = secondNormEntries
  run : ∀ st : TlaState,
    ∃ st', runLseOps st secondNormOps = some st' ∧
      (∀ k < 16, st'.regs 210 k = fp32Mul (st.regs 82 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 211 k = fp32Mul (st.regs 83 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 212 k = fp32Mul (st.regs 84 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 213 k = fp32Mul (st.regs 85 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 214 k = fp32Mul (st.regs 86 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 215 k = fp32Mul (st.regs 87 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 216 k = fp32Mul (st.regs 88 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 217 k = fp32Mul (st.regs 89 k) (st.regs 4 15))

theorem fp32_o_store_second_window_summary : Fp32OStoreSecondWindowSummary :=
  { table := secondNormEntries_eq_table
    run := secondNormRun }

set_option maxRecDepth 1000000 in
/-- The full 128-mul normalization table runs end to end. -/
structure FmhaNormAllRunSummary where
  run : ∀ st : TlaState,
    ∃ st', runLseOps st fmhaNormMulOps = some st' ∧
      ∀ e ∈ fmhaNormMulEntriesAll, ∀ k < 16,
        st'.regs e.dstReg k = fp32Mul (st.regs e.src1Reg k) (st.regs 4 e.src2Sub)

theorem fmha_norm_all_run_summary : FmhaNormAllRunSummary :=
  { run := fmhaNormAllRun }

set_option maxRecDepth 1000000 in
/-- The sixteen epilogue store PCs and their parsed instructions. -/
structure FmhaOStorePcsSummary where
  pcs : fmhaOStorePcs =
    [1787, 1798, 1809, 1821, 1832, 1844, 1855, 1867,
     1878, 1890, 1901, 1913, 1924, 1936, 1947, 1956]
  sorted : sortedNat fmhaOStorePcs = true
  table : fmhaOStoreTable =
    [(1787, store1787), (1798, store1798), (1809, store1809), (1821, store1821),
     (1832, store1832), (1844, store1844), (1855, store1855), (1867, store1867),
     (1878, store1878), (1890, store1890), (1901, store1901), (1913, store1913),
     (1924, store1924), (1936, store1936), (1947, store1947), (1956, store1956)]
  windows : fmhaOStoreTable.filterMap (fun q => q.2.window?) =
    fmhaOStoreBases.map (fun b => (⟨b, 8⟩ : TlaWindow))
  opcode : fmhaOStoreTable.all
    (fun q => q.2.opcode = "store_block2d.ugm.d32.a64") = true
  addr : fmhaOStoreTable.all (fun q => q.2.addr = "[r1:1]") = true

theorem fmha_o_store_pcs_summary : FmhaOStorePcsSummary :=
  { pcs := fmhaOStorePcs_eq
    sorted := fmhaOStorePcs_sorted
    table := fmhaOStoreTable_eq
    windows := fmhaOStoreTable_windows
    opcode := fmhaOStoreTable_opcode
    addr := fmhaOStoreTable_addr }

set_option maxRecDepth 1000000 in
/-- The epilogue PC-range census: 128 muls, 16 stores, 42 housekeeping ops. -/
structure FmhaEpilogueCensusSummary where
  length : fmhaEpilogueRangePcs.length = 188
  alu : fmhaEpilogueAluPcs = fmhaNormPcsAll
  store : fmhaEpilogueStorePcs = fmhaOStorePcs
  other : fmhaEpilogueOtherPcs.length = 44
  coverage : fmhaEpilogueRangePcs.all (fun p =>
    fmhaEpilogueAluPcs.contains p || fmhaEpilogueStorePcs.contains p ||
    fmhaEpilogueOtherPcs.contains p) = true
  movs : (fmhaEpilogueOtherInstrs.filter (fun i =>
    match i with
    | .predicated op _ => op = "(W) mov"
    | _ => false)).length = 35
  dsts : fmhaEpilogueOtherDsts.eraseDups =
    ["r1.5<1>:d", "r1.6<1>:d", "r1.11<1>:d", "r1.10<1>:d",
     "r240.0<1>:f", "null", "null<1>:ud"]
  dstRegs : (fmhaEpilogueOtherDsts.filterMap fmhaDstRegNum).all (fun r =>
    decide (r < 7 ∨ (110 < r ∧ r < 202) ∨ 225 < r)) = true

theorem fmha_epilogue_census_summary : FmhaEpilogueCensusSummary :=
  { length := fmhaEpilogueRangePcs_length
    alu := fmhaEpilogueAluPcs_eq
    store := fmhaEpilogueStorePcs_eq
    other := fmhaEpilogueOtherPcs_length
    coverage := fmhaEpilogueCoverage
    movs := fmhaEpilogueOther_movs
    dsts := fmhaEpilogueOtherDsts_eq
    dstRegs := fmhaEpilogueOtherDstRegs }

/-- The IEEE-class FP32 multiply laws. -/
structure Fp32MulClassSummary where
  nanLeft : ∀ (a b : Word) (s : Bool) (p : Nat),
    decodeF32 a = .nan s p → fp32MulClass a b = fp32QNaN
  nanRight : ∀ (a b : Word) (s : Bool) (p : Nat),
    decodeF32 b = .nan s p → fp32MulClass a b = fp32QNaN
  infZero : ∀ (a b : Word) (sa sb : Bool),
    decodeF32 a = .inf sa → decodeF32 b = .zero sb → fp32MulClass a b = fp32QNaN
  zeroInf : ∀ (a b : Word) (sa sb : Bool),
    decodeF32 a = .zero sa → decodeF32 b = .inf sb → fp32MulClass a b = fp32QNaN
  infInf : ∀ (a b : Word) (sa sb : Bool),
    decodeF32 a = .inf sa → decodeF32 b = .inf sb →
      fp32MulClass a b = fp32Inf (sa != sb)
  zeroZero : ∀ (a b : Word) (sa sb : Bool),
    decodeF32 a = .zero sa → decodeF32 b = .zero sb →
      fp32MulClass a b = fp32Zero (sa != sb)
  zeroNormal : ∀ (a b : Word) (sa sb : Bool) (e f : Nat),
    decodeF32 a = .zero sa → decodeF32 b = .normal sb e f →
      fp32MulClass a b = fp32Zero (sa != sb)
  normalZero : ∀ (a b : Word) (sa sb : Bool) (e f : Nat),
    decodeF32 a = .normal sa e f → decodeF32 b = .zero sb →
      fp32MulClass a b = fp32Zero (sa != sb)
  normalNormal : ∀ (a b : Word) (sa sb : Bool) (ea eb fa fb : Nat),
    decodeF32 a = .normal sa ea fa → decodeF32 b = .normal sb eb fb →
      fp32MulClass a b = fp32Mul a b

theorem fp32_mul_class_summary : Fp32MulClassSummary :=
  { nanLeft := fp32MulClass_nan_left
    nanRight := fp32MulClass_nan_right
    infZero := fp32MulClass_inf_zero
    zeroInf := fp32MulClass_zero_inf
    infInf := fp32MulClass_inf_inf
    zeroZero := fp32MulClass_zero_zero
    zeroNormal := fp32MulClass_zero_normal
    normalZero := fp32MulClass_normal_zero
    normalNormal := fp32MulClass_normal_normal }

/-- Frames for the epilogue housekeeping instructions. -/
structure FmhaEpilogueFramesSummary where
  aluFrame : ∀ (st st' : TlaState) (a : TlaAlu) (d : Grf), a.dst = .r d →
    tlaAluStateStep? st a = some st' → ∀ r : Nat, r ≠ d.num → st'.regs r = st.regs r
  aluFloatFrame : ∀ (M : Fp32AluModel) (st st' : TlaState) (a : TlaAlu) (d : Grf),
    a.dst = .r d → tlaAluFloatStateStep? M st a = some st' →
      ∀ r : Nat, r ≠ d.num → st'.regs r = st.regs r
  sendState : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl),
    tlaStepFmha? m (fmhaInstrAt 1959) = some (m', ctl) → m'.state = m.state
  label1957 : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl),
    tlaStepFmha? m (fmhaInstrAt 1957) = some (m', ctl) → m' = m
  label1960 : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl),
    tlaStepFmha? m (fmhaInstrAt 1960) = some (m', ctl) → m' = m

theorem fmha_epilogue_frames_summary : FmhaEpilogueFramesSummary :=
  { aluFrame := fun st st' a d hd h r hr => tlaAluStateStep?_frame st st' a d hd h hr
    aluFloatFrame := fun M st st' a d hd h r hr =>
      tlaAluFloatStateStep?_frame M st st' a d hd h hr
    sendState := tlaStepFmha?_send1959
    label1957 := tlaStepFmha?_label1957
    label1960 := tlaStepFmha?_label1960 }

/-- The float-aware epilogue step and its PC bridges. -/
structure FmhaEpilogueStepSummary where
  alu : ∀ (m : TlaFullMachine) (i : TlaInstr) (a : TlaAlu), parseTlaAluPlain i = some a →
    fmhaEpilogueStep m i =
      (tlaAluFloatStateStep? fp32AluModel m.state a).map
        (fun st => ({ m with state := st }, .next))
  store : ∀ (m : TlaFullMachine) (i : TlaInstr) (b : TlaBlock2d),
    parseTlaAluPlain i = none → parseTlaBlock2dPlainStore i = some b →
    fmhaEpilogueStep m i =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti b).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next))
  other : ∀ (m : TlaFullMachine) (i : TlaInstr),
    parseTlaAluPlain i = none → parseTlaBlock2dPlainStore i = none →
    fmhaEpilogueStep m i = tlaStepFmha? m i
  mulPC : ∀ (m : TlaFullMachine) (e : FmhaNormMulEntry), e ∈ fmhaNormMulEntriesAll →
    fmhaEpilogueStep m (fmhaInstrAt e.pc) =
      (tlaAluFloatStateStep? fp32AluModel m.state (fmhaNormMulEntryAlu e)).map
        (fun st => ({ m with state := st }, .next))
  otherPC : ∀ (m : TlaFullMachine) {pc : Nat}, pc ∈ fmhaEpilogueOtherPcs →
    fmhaEpilogueStep m (fmhaInstrAt pc) = tlaStepFmha? m (fmhaInstrAt pc)

theorem fmha_epilogue_step_summary : FmhaEpilogueStepSummary :=
  { alu := fmhaEpilogueStep_alu
    store := fmhaEpilogueStep_store
    other := fmhaEpilogueStep_other
    mulPC := fmhaEpilogueStep_mulPC
    otherPC := fmhaEpilogueStep_otherPC }

/-- The PC-ordered epilogue runner and its store-state law. -/
structure FmhaEpilogueRunSummary where
  storeState : ∀ (m m1 : TlaFullMachine) (i : TlaInstr) (b : TlaBlock2d)
    (w : TlaWindow) (ctl : TlaCtl), parseTlaAluPlain i = none →
    parseTlaBlock2dPlainStore i = some b → b.window? = some w →
    b.isLoadAny = false → fmhaEpilogueStep m i = some (m1, ctl) →
      m1.state = m.state
  mulState : ∀ (m : TlaFullMachine) (e : FmhaNormMulEntry), e ∈ fmhaNormMulEntriesAll →
    ∀ st' : TlaState,
      (fmhaEpilogueStep m (fmhaInstrAt e.pc) =
        some ({ m with state := st' }, .next) ↔
      tlaAluFloatStateStep? fp32AluModel m.state (fmhaNormMulEntryAlu e) = some st')
  append : ∀ (m : TlaFullMachine) (l1 l2 : List Nat),
    runPcs m (l1 ++ l2) = (runPcs m l1).bind (fun m1 => runPcs m1 l2)
  storePcs : ∀ pc ∈ fmhaOStorePcs, ∀ (m m1 : TlaFullMachine) (ctl : TlaCtl),
    fmhaEpilogueStep m (fmhaInstrAt pc) = some (m1, ctl) → m1.state = m.state

theorem fmha_epilogue_run_summary : FmhaEpilogueRunSummary :=
  { storeState := fmhaEpilogueStep_store_state
    mulState := fmhaEpilogueStep_mulState
    append := runPcs_append
    storePcs := by
      intro pc hpc m m1 ctl h
      simp only [fmhaOStorePcs_eq, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_singleton] at hpc
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fmhaEpilogueStep_storeState1787 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1798 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1809 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1821 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1832 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1844 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1855 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1867 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1878 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1890 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1901 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1913 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1924 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1936 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1947 m m1 ctl h
      · exact fmhaEpilogueStep_storeState1956 m m1 ctl h }

/-- The mul-PC program-order run matches the verified model run. -/
structure FmhaEpilogueMulRunSummary where
  mulList : ∀ (m : TlaFullMachine) (es : List FmhaNormMulEntry),
    (∀ e ∈ es, e ∈ fmhaNormMulEntriesAll) →
      runPcs m (es.map (fun e => e.pc)) =
        (runLseOps m.state
          (es.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e)))).map
          (fun st => { m with state := st })
  aluPcs : ∀ (m m' : TlaFullMachine), runPcs m fmhaEpilogueAluPcs = some m' →
    ∃ st', runLseOps m.state fmhaNormMulOps = some st' ∧ m'.state = st'
  values : ∀ (m m' : TlaFullMachine), runPcs m fmhaEpilogueAluPcs = some m' →
    ∀ e ∈ fmhaNormMulEntriesAll, ∀ k < 16,
      m'.state.regs e.dstReg k = fp32Mul (m.state.regs e.src1Reg k) (m.state.regs 4 e.src2Sub)

theorem fmha_epilogue_mul_run_summary : FmhaEpilogueMulRunSummary :=
  { mulList := runPcs_mulList
    aluPcs := runPcs_aluPcs
    values := runPcs_aluPcs_values }

/-- Housekeeping instructions preserve the epilogue data registers. -/
structure FmhaEpilogueSafeSummary where
  dataRegNeFree : ∀ {r g : Nat}, fmhaDataReg r = true → fmhaDataFree g = true → r ≠ g
  safe : ∀ (m m' : TlaFullMachine) (i : TlaInstr) (ctl : TlaCtl),
    fmhaEpilogueStep m i = some (m', ctl) → fmhaOtherSafe i = true →
      ∀ (r : Nat), fmhaDataReg r = true → m'.state.regs r = m.state.regs r
  census : fmhaEpilogueOtherPcs.all (fun pc => fmhaOtherSafe (fmhaInstrAt pc)) = true
  otherPc : ∀ (m m' : TlaFullMachine) {pc : Nat}, pc ∈ fmhaEpilogueOtherPcs →
    ∀ (ctl : TlaCtl), fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
      ∀ (r : Nat), fmhaDataReg r = true → m'.state.regs r = m.state.regs r

theorem fmha_epilogue_safe_summary : FmhaEpilogueSafeSummary :=
  { dataRegNeFree := fmhaDataReg_ne_free
    safe := fmhaEpilogueStep_safe
    census := fmhaEpilogueOther_safe
    otherPc := fun m m' _ hpc ctl h r hr =>
      fmhaEpilogueStep_otherPc_safe m m' hpc ctl h hr }

/-- Housekeeping preserves the protected registers; table-order facts. -/
structure FmhaEpilogueProtectedSummary where
  protectedNeOutside : ∀ {r g : Nat}, fmhaProtected r = true → fmhaOutside g = true → r ≠ g
  safe : ∀ (m m' : TlaFullMachine) (i : TlaInstr) (ctl : TlaCtl),
    fmhaEpilogueStep m i = some (m', ctl) → fmhaOtherSafeProt i = true →
      ∀ (r : Nat), fmhaProtected r = true → m'.state.regs r = m.state.regs r
  census : fmhaEpilogueOtherPcs.all (fun pc => fmhaOtherSafeProt (fmhaInstrAt pc)) = true
  dstNeFour : fmhaNormMulEntriesAll.all (fun e => decide (e.dstReg ≠ 4)) = true
  dstUniqueBool : fmhaNormMulEntriesAll.all (fun e => fmhaNormMulEntriesAll.all (fun x =>
      if x.dstReg = e.dstReg then decide (x = e) else true)) = true
  srcProtected : fmhaNormMulEntriesAll.all (fun e => fmhaProtected e.src1Reg) = true
  dstProtected : fmhaNormMulEntriesAll.all (fun e => fmhaProtected e.dstReg) = true
  earlierDstNeSrc : ∀ {e x : FmhaNormMulEntry}, e ∈ fmhaNormMulEntriesAll →
    x ∈ fmhaNormMulEntriesAll → x.pc < e.pc → x.dstReg ≠ e.src1Reg
  dstUnique : ∀ {e x : FmhaNormMulEntry}, e ∈ fmhaNormMulEntriesAll →
    x ∈ fmhaNormMulEntriesAll → x.dstReg = e.dstReg → x = e

theorem fmha_epilogue_protected_summary : FmhaEpilogueProtectedSummary :=
  { protectedNeOutside := fmhaProtected_ne_outside
    safe := fmhaEpilogueStep_safe_prot
    census := fmhaEpilogueOther_safe_prot
    dstNeFour := fmhaNorm_dst_ne_four
    dstUniqueBool := fmhaNorm_dst_unique_bool
    srcProtected := fmhaNorm_src_protected
    dstProtected := fmhaNorm_dst_protected
    earlierDstNeSrc := fmhaNorm_earlier_dst_ne_src
    dstUnique := fmhaNorm_dst_unique }

/-- Window store bounds at the actual parsed store instructions. -/
structure FmhaEpilogueStoreAsmSummary where
  loadStore : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word) (w : TlaWindow)
    (b : TlaBlock2d) (p : TlaState × TlaMem), b.window? = some w → b.isLoadAny = false →
    TlaBlock2d.loadStoreStep st mem bti b = some p → tlaBlock2dStoreW? st mem bti w b = some p
  first : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runLseOps st firstNormOps = some st1 →
    TlaBlock2d.loadStoreStep st1 mem bti store1787 = some p →
    parseTlaAddr store1787.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 → store1787.exec.elementActive (row * 8 + col) = true →
      f32MulOk (st.regs (74 + row) col) (st.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
        f32SignedValue (st.regs (74 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (st.regs (74 + row) col) (st.regs 4 (0 + row)))

theorem fmha_epilogue_store_asm_summary : FmhaEpilogueStoreAsmSummary :=
  { loadStore := loadStoreStep_store
    first := fun st st1 mem bti p a hrun hstep hp row col hr hc ha hok =>
      firstWindowStoreAsm st st1 mem bti p a hrun hstep hp row col hr hc ha hok }

/-- Per-instruction and list-level window frames for the program-order run. -/
structure FmhaEpilogueWindowRunSummary where
  mul : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl) (pc base : Nat) (a : TlaAlu) (d : Grf),
    parseTlaAluPlain (fmhaInstrAt pc) = some a → a.dst = .r d →
    (d.num < base ∨ base + 7 < d.num) →
    fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
    ∀ (i k : Nat), i < 8 → k < 16 → m'.state.regs (base + i) k = m.state.regs (base + i) k
  store : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl) (pc base : Nat) (b : TlaBlock2d)
    (w : TlaWindow), parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = some b → b.window? = some w →
    b.isLoadAny = false → fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
    ∀ (i k : Nat), i < 8 → k < 16 → m'.state.regs (base + i) k = m.state.regs (base + i) k
  safe : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl) (pc base : Nat),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    fmhaOtherSafeProt (fmhaInstrAt pc) = true →
    (∀ i : Nat, i < 8 → fmhaProtected (base + i) = true) →
    fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
    ∀ (i k : Nat), i < 8 → k < 16 → m'.state.regs (base + i) k = m.state.regs (base + i) k
  frame : ∀ (m m' : TlaFullMachine) (pcs : List Nat) (r : Nat),
    runPcs m pcs = some m' →
    (∀ pc ∈ pcs, ∀ (m1 m1' : TlaFullMachine) (ctl : TlaCtl),
      fmhaEpilogueStep m1 (fmhaInstrAt pc) = some (m1', ctl) →
        m1'.state.regs r = m1.state.regs r) →
    m'.state.regs r = m.state.regs r

theorem fmha_epilogue_window_run_summary : FmhaEpilogueWindowRunSummary :=
  { mul := windowFrame_mul
    store := windowFrame_store
    safe := windowFrame_safe
    frame := runPcs_frame }

/-- The first window store in actual program order. -/
structure FmhaEpilogueOrderStoreSummary where
  run : ∀ (m m1 m' : TlaFullMachine), runPcs m w1Prefix = some m1 →
    runPcs m1 w1Inter = some m' →
    ∀ (i : Nat), i < 8 → ∀ (k : Nat), k < 16 →
      m'.state.regs (218 + i) k = fp32Mul (m.state.regs (74 + i) k) (m.state.regs 4 i)
  store : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr), runPcs m w1Prefix = some m1 →
    runPcs m1 w1Inter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1787 = some p →
    parseTlaAddr store1787.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1787.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (74 + row) col) (m.state.regs 4 row) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (74 + row) col) * f32SignedValue (m.state.regs 4 row)).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (74 + row) col) (m.state.regs 4 row))

theorem fmha_epilogue_order_store_summary : FmhaEpilogueOrderStoreSummary :=
  { run := firstWindowProgramRun
    store := firstWindowProgramStore }

/-- Every remaining window store in its actual program order. -/
structure FmhaEpilogueOrderAllSummary where
  secondRun : ∀ (m m1 m' : TlaFullMachine), runPcs m secondPrefix = some m1 →
    runPcs m1 secondInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (210 + i) k = fp32Mul (m.state.regs (82 + i) k) (m.state.regs 4 (8 + i))
  secondStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m secondPrefix = some m1 → runPcs m1 secondInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1798 = some p →
    parseTlaAddr store1798.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1798.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (82 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row)))
  thirdRun : ∀ (m m1 m' : TlaFullMachine), runPcs m thirdPrefix = some m1 →
    runPcs m1 thirdInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (202 + i) k = fp32Mul (m.state.regs (90 + i) k) (m.state.regs 4 (0 + i))
  thirdStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m thirdPrefix = some m1 → runPcs m1 thirdInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1809 = some p →
    parseTlaAddr store1809.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1809.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (90 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row)))
  fourthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m fourthPrefix = some m1 →
    runPcs m1 fourthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (7 + i) k = fp32Mul (m.state.regs (98 + i) k) (m.state.regs 4 (8 + i))
  fourthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m fourthPrefix = some m1 → runPcs m1 fourthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1821 = some p →
    parseTlaAddr store1821.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1821.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (98 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row)))
  fifthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m fifthPrefix = some m1 →
    runPcs m1 fifthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (15 + i) k = fp32Mul (m.state.regs (106 + i) k) (m.state.regs 4 (0 + i))
  fifthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m fifthPrefix = some m1 → runPcs m1 fifthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1832 = some p →
    parseTlaAddr store1832.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1832.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (106 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row)))
  sixthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m sixthPrefix = some m1 →
    runPcs m1 sixthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (23 + i) k = fp32Mul (m.state.regs (114 + i) k) (m.state.regs 4 (8 + i))
  sixthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m sixthPrefix = some m1 → runPcs m1 sixthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1844 = some p →
    parseTlaAddr store1844.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1844.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (114 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row)))
  seventhRun : ∀ (m m1 m' : TlaFullMachine), runPcs m seventhPrefix = some m1 →
    runPcs m1 seventhInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (31 + i) k = fp32Mul (m.state.regs (122 + i) k) (m.state.regs 4 (0 + i))
  seventhStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m seventhPrefix = some m1 → runPcs m1 seventhInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1855 = some p →
    parseTlaAddr store1855.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1855.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (122 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row)))
  eighthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m eighthPrefix = some m1 →
    runPcs m1 eighthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (39 + i) k = fp32Mul (m.state.regs (130 + i) k) (m.state.regs 4 (8 + i))
  eighthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m eighthPrefix = some m1 → runPcs m1 eighthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1867 = some p →
    parseTlaAddr store1867.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1867.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (130 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row)))
  ninthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m ninthPrefix = some m1 →
    runPcs m1 ninthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (47 + i) k = fp32Mul (m.state.regs (138 + i) k) (m.state.regs 4 (0 + i))
  ninthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m ninthPrefix = some m1 → runPcs m1 ninthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1878 = some p →
    parseTlaAddr store1878.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1878.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (138 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row)))
  tenthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m tenthPrefix = some m1 →
    runPcs m1 tenthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (55 + i) k = fp32Mul (m.state.regs (146 + i) k) (m.state.regs 4 (8 + i))
  tenthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m tenthPrefix = some m1 → runPcs m1 tenthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1890 = some p →
    parseTlaAddr store1890.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1890.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (146 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row)))
  eleventhRun : ∀ (m m1 m' : TlaFullMachine), runPcs m eleventhPrefix = some m1 →
    runPcs m1 eleventhInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (63 + i) k = fp32Mul (m.state.regs (154 + i) k) (m.state.regs 4 (0 + i))
  eleventhStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m eleventhPrefix = some m1 → runPcs m1 eleventhInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1901 = some p →
    parseTlaAddr store1901.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1901.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (154 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row)))
  twelfthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m twelfthPrefix = some m1 →
    runPcs m1 twelfthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (71 + i) k = fp32Mul (m.state.regs (162 + i) k) (m.state.regs 4 (8 + i))
  twelfthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m twelfthPrefix = some m1 → runPcs m1 twelfthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1913 = some p →
    parseTlaAddr store1913.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1913.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (162 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row)))
  thirteenthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m thirteenthPrefix = some m1 →
    runPcs m1 thirteenthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (79 + i) k = fp32Mul (m.state.regs (170 + i) k) (m.state.regs 4 (0 + i))
  thirteenthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m thirteenthPrefix = some m1 → runPcs m1 thirteenthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1924 = some p →
    parseTlaAddr store1924.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1924.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (170 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row)))
  fourteenthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m fourteenthPrefix = some m1 →
    runPcs m1 fourteenthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (87 + i) k = fp32Mul (m.state.regs (178 + i) k) (m.state.regs 4 (8 + i))
  fourteenthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m fourteenthPrefix = some m1 → runPcs m1 fourteenthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1936 = some p →
    parseTlaAddr store1936.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1936.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (178 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row)))
  fifteenthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m fifteenthPrefix = some m1 →
    runPcs m1 fifteenthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (95 + i) k = fp32Mul (m.state.regs (186 + i) k) (m.state.regs 4 (0 + i))
  fifteenthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m fifteenthPrefix = some m1 → runPcs m1 fifteenthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1947 = some p →
    parseTlaAddr store1947.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1947.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (186 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row)))
  sixteenthRun : ∀ (m m1 m' : TlaFullMachine), runPcs m sixteenthPrefix = some m1 →
    runPcs m1 sixteenthInter = some m' → ∀ i < 8, ∀ k < 16,
      m'.state.regs (103 + i) k = fp32Mul (m.state.regs (194 + i) k) (m.state.regs 4 (8 + i))
  sixteenthStore : ∀ (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m sixteenthPrefix = some m1 → runPcs m1 sixteenthInter = some m' →
    TlaBlock2d.loadStoreStep m'.state mem bti store1956 = some p →
    parseTlaAddr store1956.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1956.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (194 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row)))

theorem fmha_epilogue_order_all_summary : FmhaEpilogueOrderAllSummary :=
  { secondRun := secondWindowProgramRun
    secondStore := secondWindowProgramStore
    thirdRun := thirdWindowProgramRun
    thirdStore := thirdWindowProgramStore
    fourthRun := fourthWindowProgramRun
    fourthStore := fourthWindowProgramStore
    fifthRun := fifthWindowProgramRun
    fifthStore := fifthWindowProgramStore
    sixthRun := sixthWindowProgramRun
    sixthStore := sixthWindowProgramStore
    seventhRun := seventhWindowProgramRun
    seventhStore := seventhWindowProgramStore
    eighthRun := eighthWindowProgramRun
    eighthStore := eighthWindowProgramStore
    ninthRun := ninthWindowProgramRun
    ninthStore := ninthWindowProgramStore
    tenthRun := tenthWindowProgramRun
    tenthStore := tenthWindowProgramStore
    eleventhRun := eleventhWindowProgramRun
    eleventhStore := eleventhWindowProgramStore
    twelfthRun := twelfthWindowProgramRun
    twelfthStore := twelfthWindowProgramStore
    thirteenthRun := thirteenthWindowProgramRun
    thirteenthStore := thirteenthWindowProgramStore
    fourteenthRun := fourteenthWindowProgramRun
    fourteenthStore := fourteenthWindowProgramStore
    fifteenthRun := fifteenthWindowProgramRun
    fifteenthStore := fifteenthWindowProgramStore
    sixteenthRun := sixteenthWindowProgramRun
    sixteenthStore := sixteenthWindowProgramStore
    }

/-- Every window store from the full store-erased epilogue prefix. -/
structure FmhaEpilogueFullRangeSummary where
  three : ∀ (m : TlaFullMachine) (a b c : List Nat) (mE : TlaFullMachine),
    runPcs m (a ++ (b ++ c)) = some mE →
    ∃ m1 m2, runPcs m a = some m1 ∧ runPcs m1 b = some m2 ∧ runPcs m2 c = some mE
  pieces : ∀ (m m' : TlaFullMachine) (pieces : List (List Nat)) (r : Nat),
    (∀ piece ∈ pieces, ∀ (m1 m1' : TlaFullMachine), runPcs m1 piece = some m1' →
        m1'.state.regs r = m1.state.regs r) →
    runPcs m pieces.flatten = some m' → m'.state.regs r = m.state.regs r
  second : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m secondFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1798 = some p →
    parseTlaAddr store1798.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1798.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (82 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row)))
  third : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m thirdFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1809 = some p →
    parseTlaAddr store1809.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1809.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (90 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row)))
  fourth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m fourthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1821 = some p →
    parseTlaAddr store1821.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1821.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (98 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row)))
  fifth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m fifthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1832 = some p →
    parseTlaAddr store1832.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1832.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (106 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row)))
  sixth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m sixthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1844 = some p →
    parseTlaAddr store1844.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1844.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (114 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row)))
  seventh : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m seventhFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1855 = some p →
    parseTlaAddr store1855.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1855.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (122 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row)))
  eighth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m eighthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1867 = some p →
    parseTlaAddr store1867.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1867.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (130 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row)))
  ninth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m ninthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1878 = some p →
    parseTlaAddr store1878.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1878.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (138 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row)))
  tenth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m tenthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1890 = some p →
    parseTlaAddr store1890.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1890.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (146 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row)))
  eleventh : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m eleventhFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1901 = some p →
    parseTlaAddr store1901.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1901.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (154 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row)))
  twelfth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m twelfthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1913 = some p →
    parseTlaAddr store1913.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1913.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (162 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row)))
  thirteenth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m thirteenthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1924 = some p →
    parseTlaAddr store1924.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1924.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (170 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row)))
  fourteenth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m fourteenthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1936 = some p →
    parseTlaAddr store1936.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1936.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (178 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row)))
  fifteenth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m fifteenthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1947 = some p →
    parseTlaAddr store1947.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1947.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (186 + row) col) *
          f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row)))
  sixteenth : ∀ (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m sixteenthFullPrefix = some mE →
    TlaBlock2d.loadStoreStep mE.state mem bti store1956 = some p →
    parseTlaAddr store1956.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1956.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (194 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row)))

theorem fmha_epilogue_full_range_summary : FmhaEpilogueFullRangeSummary :=
  { three := runPcs_three
    pieces := runPcs_pieces_frame
    second := secondFullProgramStore,
    third := thirdFullProgramStore,
    fourth := fourthFullProgramStore,
    fifth := fifthFullProgramStore,
    sixth := sixthFullProgramStore,
    seventh := seventhFullProgramStore,
    eighth := eighthFullProgramStore,
    ninth := ninthFullProgramStore,
    tenth := tenthFullProgramStore,
    eleventh := eleventhFullProgramStore,
    twelfth := twelfthFullProgramStore,
    thirteenth := thirteenthFullProgramStore,
    fourteenth := fourteenthFullProgramStore,
    fifteenth := fifteenthFullProgramStore,
    sixteenth := sixteenthFullProgramStore }

/-- The invalid-operation flag of the class multiply. -/
structure Fp32MulClassFlagSummary where
  sound : ∀ (a b : Word), fp32MulClassInvalid a b = true → fp32MulClass a b = fp32QNaN
  nanLeft : ∀ (a b : Word) (s : Bool) (p : Nat),
    decodeF32 a = .nan s p → fp32MulClassInvalid a b = true
  nanRight : ∀ (a b : Word) (s : Bool) (p : Nat),
    decodeF32 b = .nan s p → fp32MulClassInvalid a b = true
  infZero : ∀ (a b : Word) (sa sb : Bool),
    decodeF32 a = .inf sa → decodeF32 b = .zero sb → fp32MulClassInvalid a b = true
  zeroInf : ∀ (a b : Word) (sa sb : Bool),
    decodeF32 a = .zero sa → decodeF32 b = .inf sb → fp32MulClassInvalid a b = true

theorem fp32_mul_class_flag_summary : Fp32MulClassFlagSummary :=
  { sound := fp32MulClassInvalid_sound
    nanLeft := fp32MulClassInvalid_nan_left
    nanRight := fp32MulClassInvalid_nan_right
    infZero := fp32MulClassInvalid_inf_zero
    zeroInf := fp32MulClassInvalid_zero_inf }

/-- Finite-product overflow: exponent above 254 yields the signed infinity. -/
structure Fp32MulOverflowSummary where
  ofMulOk : ∀ (a b : Word), f32MulOk a b → fp32MulFull a b = fp32Mul a b
  overflow : ∀ (a b : Word) (sga sgb : Bool) (ea fa eb fb : Nat),
    decodeF32 a = .normal sga ea fa → decodeF32 b = .normal sgb eb fb →
    fp32MulOverflow a b = true → fp32MulFull a b = fp32Inf (fpMulSign a b)
  overflowClass : ∀ (a b : Word) (sga sgb : Bool) (ea fa eb fb : Nat),
    decodeF32 a = .normal sga ea fa → decodeF32 b = .normal sgb eb fb →
    fp32MulOverflow a b = true → decodeF32 (fp32MulFull a b) = .inf (fpMulSign a b)
  notNormal : ∀ (a b : Word),
    ¬ ((∃ s e f, decodeF32 a = .normal s e f) ∧ (∃ s e f, decodeF32 b = .normal s e f)) →
    fp32MulFull a b = fp32MulClass a b

theorem fp32_mul_overflow_summary : Fp32MulOverflowSummary :=
  { ofMulOk := fp32MulFull_of_mulOk
    overflow := fp32MulFull_overflow
    overflowClass := decodeF32_fp32MulFull_overflow
    notNormal := fp32MulFull_not_normal_eq }

/-- State effects of the epilogue instruction classes. -/
structure FmhaEpilogueStateOnlySummary where
  alu : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat) (a : TlaAlu),
    parseTlaAluPlain (fmhaInstrAt pc) = some a →
    fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
    ∃ st, tlaAluFloatStateStep? fp32AluModel m.state a = some st ∧
      m'.state = st ∧ ctl = .next
  aluInt : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat) (a : TlaAlu),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .alu a →
    fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
    ∃ st, tlaAluStateStep? m.state a = some st ∧ m'.state = st ∧ ctl = .next
  mov : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat) (mv : TlaMov),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .mov mv →
    fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
    m'.state = { m.state with regs := tlaMovStep m.state.regs mv } ∧ ctl = .next
  send : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat) (s : TlaSend),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .send s →
    fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
    m'.state = m.state ∧ ctl = .next
  label : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .label →
    fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
    m'.state = m.state ∧ ctl = .next
  sync : ∀ (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .sync →
    fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl) →
    m'.state = m.state ∧ ctl = .next

theorem fmha_epilogue_state_only_summary : FmhaEpilogueStateOnlySummary :=
  { alu := fmhaStep_alu_state
    aluInt := fmhaStep_aluInt_state
    mov := fmhaStep_mov_state
    send := fmhaStep_send_state
    label := fmhaStep_label_state
    sync := fmhaStep_sync_state }

/-- State congruence for state-only steps and PC lists. -/
structure FmhaEpilogueStateCongrSummary where
  step : ∀ (m1 m2 : TlaFullMachine) (pc : Nat), m1.state = m2.state →
    fmhaStepStateOnly pc = true →
    ∀ (m1' : TlaFullMachine) (c1 : TlaCtl),
      fmhaEpilogueStep m1 (fmhaInstrAt pc) = some (m1', c1) →
      ∃ m2' c2, fmhaEpilogueStep m2 (fmhaInstrAt pc) = some (m2', c2) ∧
        m2'.state = m1'.state
  run : ∀ (m1 m2 : TlaFullMachine) (pcs : List Nat), m1.state = m2.state →
    pcs.all fmhaStepStateOnly = true →
    ∀ (m1' : TlaFullMachine), runPcs m1 pcs = some m1' →
      ∃ m2', runPcs m2 pcs = some m2' ∧ m2'.state = m1'.state

theorem fmha_epilogue_state_congr_summary : FmhaEpilogueStateCongrSummary :=
  { step := fmhaEpilogueStep_state_only_succ
    run := runPcs_state_only_congr }

/-- Store erasure: dropping the store PCs preserves the final state. -/
structure FmhaEpilogueEraseSummary where
  filterAll : ∀ {l : List Nat} {f g : Nat → Bool}, l.all f = true →
    (l.filter g).all f = true
  erase : ∀ (l : List Nat) (m : TlaFullMachine), l.all fmhaStepStateOnly = true →
    ∀ (m' : TlaFullMachine), runPcs m l = some m' →
      ∃ m'', runPcs m (l.filter (fun pc => !fmhaIsStorePc pc)) = some m'' ∧
        m''.state = m'.state

theorem fmha_epilogue_erase_summary : FmhaEpilogueEraseSummary :=
  { filterAll := filter_all_of_all
    erase := runPcs_filter_store_state }

/-- Piece-level state-only censuses. -/
structure FmhaEpiloguePiecesSummary where
  flatten : ∀ (pieces : List (List Nat)) (f : Nat → Bool),
    pieces.flatten.all f = pieces.all (fun p => p.all f)
  firstPrefix : w1Prefix.all fmhaStepStateOnly = true
  secondPrefix : secondPrefix.all fmhaStepStateOnly = true
  sixteenthPrefix : sixteenthPrefix.all fmhaStepStateOnly = true
  store1787 : fmhaIsStorePc 1787 = true
  store1956 : fmhaIsStorePc 1956 = true

theorem fmha_epilogue_pieces_summary : FmhaEpiloguePiecesSummary :=
  { flatten := flatten_all
    firstPrefix := w1Prefix_stateOnly
    secondPrefix := secondPrefix_stateOnly
    sixteenthPrefix := sixteenthPrefix_stateOnly
    store1787 := store1787_isStore
    store1956 := store1956_isStore }

/-- Insertion and filter machinery for the true prefix. -/
structure FmhaEpilogueInsertSummary where
  filterInsert : ∀ (pc pos : Nat) (l : List Nat), fmhaIsStorePc pc = true →
    (insertAt pc pos l).filter (fun q => !fmhaIsStorePc q) =
      l.filter (fun q => !fmhaIsStorePc q)
  allInsert : ∀ (pc pos : Nat) (l : List Nat) (f : Nat → Bool), f pc = true →
    (insertAt pc pos l).all f = l.all f
  flattenFilter : ∀ (pieces : List (List Nat)) (f : Nat → Bool),
    pieces.flatten.filter f = (pieces.map (fun p => p.filter f)).flatten
  filterSelf : ∀ (l : List Nat) (f : Nat → Bool), l.all f = true → l.filter f = l
  firstNotStore : w1Prefix.all (fun pc => !fmhaIsStorePc pc) = true
  secondNotStore : secondPrefix.all (fun pc => !fmhaIsStorePc pc) = true

theorem fmha_epilogue_insert_summary : FmhaEpilogueInsertSummary :=
  { filterInsert := filter_insertAt
    allInsert := all_insertAt
    flattenFilter := filter_flatten
    filterSelf := filter_eq_self_of_all
    firstNotStore := w1Prefix_notStore
    secondNotStore := secondPrefix_notStore }

/-- The true-prefix window stores: literal PC range, earlier stores included. -/
structure FmhaEpilogueTruePrefixSummary where
  mapFilter : ∀ (ps : List (List Nat)) (f : Nat → Bool),
    (∀ p ∈ ps, p.filter f = p) → ps.map (fun p => p.filter f) = ps
  second : ∀ (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m secondTruePrefix = some mT →
    TlaBlock2d.loadStoreStep mT.state mem bti store1798 = some p →
    parseTlaAddr store1798.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1798.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (82 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row)))
  sixteenth : ∀ (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    runPcs m sixteenthTruePrefix = some mT →
    TlaBlock2d.loadStoreStep mT.state mem bti store1956 = some p →
    parseTlaAddr store1956.addr = some a →
    ∀ (row col : Nat), row < 8 → col < 8 →
      store1956.exec.elementActive (row * 8 + col) = true →
      f32MulOk (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row)) →
      (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
        f32SignedValue (m.state.regs (194 + row) col) *
          f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
        f32HalfUlp (fp32Mul (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row)))

theorem fmha_epilogue_true_prefix_summary : FmhaEpilogueTruePrefixSummary :=
  { mapFilter := map_filter_self
    second := secondTrueProgramStore
    sixteenth := sixteenthTrueProgramStore }

/-- Totality of the ALU opcode tables. -/
structure TlaAluTotalSummary where
  aluFun : ∀ (op : TlaAluOp) (f g h : Nat → Word), ∃ r, tlaAluFun op f g h = some r
  aluFloatFun : ∀ (M : Fp32AluModel) (op : TlaAluOp) (f g h : Nat → Word),
    ∃ r, tlaAluFloatFun M op f g h = some r

theorem tla_alu_total_summary : TlaAluTotalSummary :=
  { aluFun := tlaAluFun_some
    aluFloatFun := tlaAluFloatFun_some }

/-- Totality of the state-threaded ALU steps. -/
structure TlaAluStepTotalSummary where
  intStep : ∀ (m : TlaFullMachine) (a : TlaAlu), ∃ st, tlaAluStateStep? m.state a = some st
  floatStep : ∀ (m : TlaFullMachine) (a : TlaAlu),
    ∃ st, tlaAluFloatStateStep? fp32AluModel m.state a = some st

theorem tla_alu_step_total_summary : TlaAluStepTotalSummary :=
  { intStep := tlaAluStateStep?_total
    floatStep := tlaAluFloatStateStep?_total }

/-- Per-class totality of the epilogue step. -/
structure FmhaEpilogueStepTotalSummary where
  alu : ∀ (m : TlaFullMachine) (pc : Nat) (a : TlaAlu),
    parseTlaAluPlain (fmhaInstrAt pc) = some a →
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c)
  store : ∀ (m : TlaFullMachine) (pc : Nat) (b : TlaBlock2d),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = some b →
    (parseTlaAddr b.addr).isSome = true →
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c)
  mov : ∀ (m : TlaFullMachine) (pc : Nat) (mv : TlaMov),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .mov mv →
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c)
  aluInt : ∀ (m : TlaFullMachine) (pc : Nat) (a : TlaAlu),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .alu a →
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c)
  send : ∀ (m : TlaFullMachine) (pc : Nat) (s : TlaSend),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .send s →
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c)
  label : ∀ (m : TlaFullMachine) (pc : Nat),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .label →
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c)
  sync : ∀ (m : TlaFullMachine) (pc : Nat),
    parseTlaAluPlain (fmhaInstrAt pc) = none →
    parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none →
    classifyFmha (fmhaInstrAt pc) = .sync →
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c)

theorem fmha_epilogue_step_total_summary : FmhaEpilogueStepTotalSummary :=
  { alu := fmhaEpilogueStep_total_alu
    store := fmhaEpilogueStep_total_store
    mov := fmhaEpilogueStep_total_mov
    aluInt := fmhaEpilogueStep_total_aluInt
    send := fmhaEpilogueStep_total_send
    label := fmhaEpilogueStep_total_label
    sync := fmhaEpilogueStep_total_sync }

/-- Range-level totality of the epilogue step. -/
structure FmhaEpilogueRangeTotalSummary where
  step : ∀ (m : TlaFullMachine) (pc : Nat), FmhaStepTotal pc →
    ∃ m' c, fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', c)
  run : ∀ (m : TlaFullMachine) (pcs : List Nat),
    (∀ pc ∈ pcs, FmhaStepTotal pc) → ∃ m', runPcs m pcs = some m'

theorem fmha_epilogue_range_total_summary : FmhaEpilogueRangeTotalSummary :=
  { step := fmhaEpilogueStep_total_of
    run := runPcs_total }

/-- Run existence for the true-prefix window stores. -/
structure FmhaEpilogueRunExistsSummary where
  runTotalB : ∀ (m : TlaFullMachine) (pcs : List Nat),
    pcs.all fmhaStepTotalB = true → ∃ m', runPcs m pcs = some m'
  first : ∀ (m : TlaFullMachine), ∃ m', runPcs m firstTruePrefix = some m'
  second : ∀ (m : TlaFullMachine), ∃ m', runPcs m secondTruePrefix = some m'
  sixteenth : ∀ (m : TlaFullMachine), ∃ m', runPcs m sixteenthTruePrefix = some m'

theorem fmha_epilogue_run_exists_summary : FmhaEpilogueRunExistsSummary :=
  { runTotalB := runPcs_totalB
    first := firstTrueRunExists
    second := secondTrueRunExists
    sixteenth := sixteenthTrueRunExists }

/-- Subnormal-value arithmetic and the exact subnormal product. -/
structure Fp32SubnormalSummary where
  subValue : ∀ (sign : Bool) (f : Nat), f < 2 ^ 23 →
    f32SubValue (encodeF32Normal sign 0 f) = (f : Rat) / (2 : Rat) ^ 149
  twoPow : ∀ (k : Nat), k ≤ 127 →
    f32Value (encodeF32Normal false k 0) = (2 : Rat) ^ ((k : Int) - 127)
  subnormal : f32SubValue (encodeF32Normal false 0 (2 ^ 21)) = (2 : Rat) ^ (-128)
  product : f32Value (encodeF32Normal false 63 0) *
      f32Value (encodeF32Normal false 63 0) =
      f32SubValue (encodeF32Normal false 0 (2 ^ 21))
  operandClass : decodeF32 (encodeF32Normal false 63 0) = .normal false 63 0

theorem fp32_subnormal_summary : Fp32SubnormalSummary :=
  { subValue := f32SubValue_encode
    twoPow := f32Value_two_pow
    subnormal := subnormalValue_two_pow_neg_128
    product := subnormalProductExample
    operandClass := decodeF32_operand_two_pow_neg_64 }

/-- Variable-shift round-to-nearest-even. -/
structure Fp32SubnormalRoundSummary where
  zero : ∀ (s : Nat), roundShiftEven 0 s = 0
  zeroShift : ∀ (p : Nat), roundShiftEven p 0 = p
  shift : ∀ (q s : Nat), 0 < s → roundShiftEven (q * 2 ^ s) s = q
  tieEven : ∀ (q s : Nat), 0 < s → q % 2 = 0 →
    roundShiftEven (q * 2 ^ s + 2 ^ (s - 1)) s = q
  tieOdd : ∀ (q s : Nat), 0 < s → q % 2 = 1 →
    roundShiftEven (q * 2 ^ s + 2 ^ (s - 1)) s = q + 1

theorem fp32_subnormal_round_summary : Fp32SubnormalRoundSummary :=
  { zero := roundShiftEven_zero
    zeroShift := roundShiftEven_zero_shift
    shift := roundShiftEven_shift
    tieEven := roundShiftEven_tie_even
    tieOdd := roundShiftEven_tie_odd }

/-- Exactness and bracketing for the subnormal rounding. -/
structure Fp32SubnormalBoundsSummary where
  exact : ∀ (p s : Nat), 0 < s → p % 2 ^ s = 0 → roundShiftEven p s = p / 2 ^ s
  ge : ∀ (p s : Nat), p / 2 ^ s ≤ roundShiftEven p s
  le : ∀ (p s : Nat), roundShiftEven p s ≤ p / 2 ^ s + 1
  bounds : ∀ (p s : Nat),
    p / 2 ^ s ≤ roundShiftEven p s ∧ roundShiftEven p s ≤ p / 2 ^ s + 1

theorem fp32_subnormal_bounds_summary : Fp32SubnormalBoundsSummary :=
  { exact := roundShiftEven_exact
    ge := roundShiftEven_ge
    le := roundShiftEven_le
    bounds := roundShiftEven_bounds }

/-- Half-quantum error of the subnormal rounding. -/
structure Fp32SubnormalHalfSummary where
  half : ∀ (p s : Nat), 0 < s →
    roundShiftEven p s * 2 ^ s ≤ p + 2 ^ (s - 1) ∧
      p ≤ roundShiftEven p s * 2 ^ s + 2 ^ (s - 1)

theorem fp32_subnormal_half_summary : Fp32SubnormalHalfSummary :=
  { half := roundShiftEven_half }

/-- The subnormal multiply result on the `2^-149` grid. -/
structure Fp32SubnormalMulSummary where
  shiftPos : ∀ (a b : Word), f32Exp a + f32Exp b ≤ 150 →
    0 < f32SubMulShift a b
  shiftAdd : ∀ (a b : Word), f32Exp a + f32Exp b ≤ 150 →
    f32SubMulShift a b + (f32Exp a + f32Exp b) = 151
  scaledMul : ∀ (a b : Word),
    f32Scaled a * f32Scaled b = fpMulSig a b * 2 ^ (f32Exp a + f32Exp b)
  scaledHalf : ∀ (a b : Word), f32Exp a + f32Exp b ≤ 150 →
    f32SubMulFrac a b * 2 ^ 151 ≤
        fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) + 2 ^ 150 ∧
      fpMulSig a b * 2 ^ (f32Exp a + f32Exp b) ≤
        f32SubMulFrac a b * 2 ^ 151 + 2 ^ 150
  wordValue : ∀ (a b : Word) (s : Bool), f32SubMulFrac a b < 2 ^ 23 →
    f32SubValue (f32SubMulWord s a b) =
      (f32SubMulFrac a b : Rat) / (2 : Rat) ^ 149

theorem fp32_subnormal_mul_summary : Fp32SubnormalMulSummary :=
  { shiftPos := f32SubMulShift_pos
    shiftAdd := f32SubMulShift_add
    scaledMul := f32Scaled_mul
    scaledHalf := f32SubMulFrac_scaled_half
    wordValue := f32SubValue_f32SubMulWord }

/-- The subnormal multiply value bound and its exact `2^-128` check. -/
structure Fp32SubnormalValueSummary where
  exactCase : f32SubMulFrac (encodeF32Normal false 63 0)
    (encodeF32Normal false 63 0) = 2 ^ 21
  exampleWord : f32SubMulWord false (encodeF32Normal false 63 0)
      (encodeF32Normal false 63 0) = encodeF32Normal false 0 (2 ^ 21)
  exampleValue : f32SubValue (f32SubMulWord false (encodeF32Normal false 63 0)
      (encodeF32Normal false 63 0)) = (2 : Rat) ^ (-128)
  halfUlp : ∀ (a b : Word) (s : Bool), f32Exp a + f32Exp b ≤ 150 →
    f32SubMulFrac a b < 2 ^ 23 →
    f32SubValue (f32SubMulWord s a b) - f32Value a * f32Value b ≤
        (2 : Rat) ^ (-150 : Int) ∧
      f32Value a * f32Value b - f32SubValue (f32SubMulWord s a b) ≤
        (2 : Rat) ^ (-150 : Int)

theorem fp32_subnormal_value_summary : Fp32SubnormalValueSummary :=
  { exactCase := f32SubMulFrac_two_pow_neg_64
    exampleWord := f32SubMulWord_two_pow_neg_64
    exampleValue := f32SubValue_f32SubMulWord_two_pow_neg_64
    halfUlp := f32SubValue_f32SubMulWord_halfUlp }

/-- The FTZ flush layer. -/
structure Fp32FlushSummary where
  normal : ∀ (x : Word), 1 ≤ f32Exp x → f32FlushSub x = x
  subnormal : ∀ (x : Word), f32Exp x = 0 → f32Frac x ≠ 0 →
    f32FlushSub x = encodeF32Normal (f32Sign x) 0 0
  idem : ∀ (x : Word), f32FlushSub (f32FlushSub x) = f32FlushSub x
  valueZero : ∀ (x : Word), f32Exp x = 0 → f32Frac x ≠ 0 →
    f32SubValue (f32FlushSub x) = 0
  mulWord : ∀ (a b : Word) (s : Bool), f32SubMulFrac a b < 2 ^ 23 →
    f32SubMulFrac a b ≠ 0 →
    f32FlushSub (f32SubMulWord s a b) = encodeF32Normal s 0 0
  mulWordZero : ∀ (a b : Word) (s : Bool), f32SubMulFrac a b = 0 →
    f32FlushSub (f32SubMulWord s a b) = f32SubMulWord s a b

theorem fp32_flush_summary : Fp32FlushSummary :=
  { normal := f32FlushSub_normal
    subnormal := f32FlushSub_subnormal
    idem := f32FlushSub_idem
    valueZero := f32SubValue_f32FlushSub_subnormal
    mulWord := f32FlushSub_f32SubMulWord
    mulWordZero := f32FlushSub_f32SubMulWord_zero }

/-- Flags of the subnormal multiply. -/
structure Fp32SubnormalFlagSummary where
  exactIff : ∀ (p s : Nat), 0 < s →
    (roundShiftEven p s * 2 ^ s = p ↔ p % 2 ^ s = 0)
  inexactIff : ∀ (a b : Word), f32Exp a + f32Exp b ≤ 150 →
    (f32SubMulInexact a b = true ↔
      f32SubMulFrac a b * 2 ^ f32SubMulShift a b ≠ fpMulSig a b)
  exactValue : ∀ (a b : Word) (s : Bool), f32Exp a + f32Exp b ≤ 150 →
    f32SubMulFrac a b < 2 ^ 23 →
    f32SubMulFrac a b * 2 ^ f32SubMulShift a b = fpMulSig a b →
    f32SubValue (f32SubMulWord s a b) = f32Value a * f32Value b
  underflowIff : ∀ (a b : Word),
    f32SubMulUnderflow a b = true ↔ f32SubMulFrac a b < 2 ^ 23

theorem fp32_subnormal_flag_summary : Fp32SubnormalFlagSummary :=
  { exactIff := roundShiftEven_mul_eq_iff
    inexactIff := f32SubMulInexact_iff
    exactValue := f32SubValue_f32SubMulWord_exact
    underflowIff := f32SubMulUnderflow_iff }

/-- DAZ operand composition of the class multiply. -/
structure Fp32DAZSummary where
  normal : ∀ (a b : Word), 1 ≤ f32Exp a → 1 ≤ f32Exp b →
    fp32MulFull (f32FlushSub a) (f32FlushSub b) = fp32MulFull a b
  decodeSub : ∀ (a : Word), f32Exp a = 0 → f32Frac a ≠ 0 →
    decodeF32 (f32FlushSub a) = .zero (f32Sign a)
  leftSub : ∀ (a b : Word), f32Exp a = 0 → f32Frac a ≠ 0 →
    1 ≤ f32Exp b → f32Exp b ≤ 254 →
    fp32MulFull (f32FlushSub a) b = fp32Zero (f32Sign a != f32Sign b)
  rightSub : ∀ (a b : Word), 1 ≤ f32Exp a → f32Exp a ≤ 254 →
    f32Exp b = 0 → f32Frac b ≠ 0 →
    fp32MulFull a (f32FlushSub b) = fp32Zero (f32Sign a != f32Sign b)
  bothSub : ∀ (a b : Word), f32Exp a = 0 → f32Frac a ≠ 0 →
    f32Exp b = 0 → f32Frac b ≠ 0 →
    fp32MulFull (f32FlushSub a) (f32FlushSub b) =
      fp32Zero (f32Sign a != f32Sign b)

theorem fp32_daz_summary : Fp32DAZSummary :=
  { normal := fp32MulFull_flush_normal
    decodeSub := decodeF32_flushSub_subnormal
    leftSub := fp32MulFull_flush_left_subnormal
    rightSub := fp32MulFull_flush_right_subnormal
    bothSub := fp32MulFull_flush_both_subnormal }

/-- The FTZ-flushed subnormal multiply result. -/
structure Fp32SubnormalFTZSummary where
  eqZero : ∀ (a b : Word) (s : Bool), f32SubMulFrac a b < 2 ^ 23 →
    f32SubMulWordFTZ s a b = fp32Zero s
  decode : ∀ (a b : Word) (s : Bool), f32SubMulFrac a b < 2 ^ 23 →
    decodeF32 (f32SubMulWordFTZ s a b) = .zero s
  value : ∀ (a b : Word) (s : Bool), f32SubMulFrac a b < 2 ^ 23 →
    f32SubValue (f32SubMulWordFTZ s a b) = 0

theorem fp32_subnormal_ftz_summary : Fp32SubnormalFTZSummary :=
  { eqZero := f32SubMulWordFTZ_eq
    decode := decodeF32_f32SubMulWordFTZ
    value := f32SubValue_f32SubMulWordFTZ }

/-- Rational sum error accumulation. -/
structure Fp32SumErrorSummary where
  addSubAdd : ∀ (x y a b : Rat), x + a - (y + b) = (x - y) + (a - b)
  addLeAdd : ∀ {a b c d : Rat}, a ≤ b → c ≤ d → a + c ≤ b + d
  sumError : ∀ (xs ys ds : List Rat), RatTermwise xs ys ds →
    ratSum xs - ratSum ys ≤ ratSum ds ∧ ratSum ys - ratSum xs ≤ ratSum ds

theorem fp32_sum_error_summary : Fp32SumErrorSummary :=
  { addSubAdd := rat_add_sub_add
    addLeAdd := rat_add_le_add
    sumError := ratSum_error }

/-- Dot-product half-ulp bound. -/
structure Fp32DotSummary where
  termwise : ∀ (pairs : List (Word × Word)), (∀ p ∈ pairs, WordPairOk p) →
    RatTermwise (fp32DotSignal pairs) (fp32DotExact pairs) (fp32DotBudget pairs)
  sumHalfUlp : ∀ (pairs : List (Word × Word)), (∀ p ∈ pairs, WordPairOk p) →
    ratSum (fp32DotSignal pairs) - ratSum (fp32DotExact pairs) ≤
        ratSum (fp32DotBudget pairs) ∧
      ratSum (fp32DotExact pairs) - ratSum (fp32DotSignal pairs) ≤
        ratSum (fp32DotBudget pairs)

theorem fp32_dot_summary : Fp32DotSummary :=
  { termwise := fp32Dot_termwise
    sumHalfUlp := fp32Dot_sum_halfUlp }

/-- The class-aware FP32 value. -/
structure Fp32ClassValueSummary where
  normal : ∀ (x : Word), 1 ≤ f32Exp x → f32Exp x ≤ 254 →
    f32ClassValue x = f32SignedValue x
  subnormal : ∀ (x : Word), f32Exp x = 0 → f32Frac x ≠ 0 →
    f32ClassValue x = (if f32Sign x then -f32SubValue x else f32SubValue x)
  zero : ∀ (x : Word), f32Exp x = 0 → f32Frac x = 0 → f32ClassValue x = 0
  inf : ∀ (x : Word), f32Exp x = 255 → f32Frac x = 0 → f32ClassValue x = 0
  nan : ∀ (x : Word), f32Exp x = 255 → f32Frac x ≠ 0 → f32ClassValue x = 0
  flush : ∀ (a : Word), f32Exp a = 0 → f32Frac a ≠ 0 →
    f32ClassValue (f32FlushSub a) = 0
  flushLeft : ∀ (a b : Word), f32Exp a = 0 → f32Frac a ≠ 0 →
    1 ≤ f32Exp b → f32Exp b ≤ 254 →
    f32ClassValue (fp32MulFull (f32FlushSub a) b) = 0
  flushRight : ∀ (a b : Word), 1 ≤ f32Exp a → f32Exp a ≤ 254 →
    f32Exp b = 0 → f32Frac b ≠ 0 →
    f32ClassValue (fp32MulFull a (f32FlushSub b)) = 0
  flushBoth : ∀ (a b : Word), f32Exp a = 0 → f32Frac a ≠ 0 →
    f32Exp b = 0 → f32Frac b ≠ 0 →
    f32ClassValue (fp32MulFull (f32FlushSub a) (f32FlushSub b)) = 0

theorem fp32_class_value_summary : Fp32ClassValueSummary :=
  { normal := f32ClassValue_normal
    subnormal := f32ClassValue_subnormal
    zero := f32ClassValue_zero
    inf := f32ClassValue_inf
    nan := f32ClassValue_nan
    flush := f32ClassValue_flushSub_subnormal
    flushLeft := f32ClassValue_fp32MulFull_flush_left_subnormal
    flushRight := f32ClassValue_fp32MulFull_flush_right_subnormal
    flushBoth := f32ClassValue_fp32MulFull_flush_both_subnormal }

/-- PV dot-product bound with FTZ weights. -/
structure Fp32PVSummary where
  absTwoSided : ∀ {a B : Rat}, a.abs ≤ B → a ≤ B ∧ -a ≤ B
  term : ∀ (p : Word × Word), PVTermOk p →
    f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2) -
        f32ClassValue (f32FlushSub p.1) * f32ClassValue p.2 ≤
      (if f32IsSubnormal p.1 then 0 else f32HalfUlp (fp32Mul p.1 p.2)) ∧
    f32ClassValue (f32FlushSub p.1) * f32ClassValue p.2 -
        f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2) ≤
      (if f32IsSubnormal p.1 then 0 else f32HalfUlp (fp32Mul p.1 p.2))
  termwise : ∀ (pairs : List (Word × Word)), (∀ p ∈ pairs, PVTermOk p) →
    RatTermwise (fp32PVSignal pairs) (fp32PVExact pairs) (fp32PVBudget pairs)
  sumBudget : ∀ (pairs : List (Word × Word)), (∀ p ∈ pairs, PVTermOk p) →
    ratSum (fp32PVSignal pairs) - ratSum (fp32PVExact pairs) ≤
        ratSum (fp32PVBudget pairs) ∧
      ratSum (fp32PVExact pairs) - ratSum (fp32PVSignal pairs) ≤
        ratSum (fp32PVBudget pairs)

theorem fp32_pv_summary : Fp32PVSummary :=
  { absTwoSided := rat_abs_le_two_sided
    term := fp32PV_term
    termwise := fp32PV_termwise
    sumBudget := fp32PV_sum_budget }

/-- Rational absolute-value bounds. -/
structure RatAbsSummary where
  nonneg : ∀ (x : Rat), 0 ≤ x.abs
  addLe : ∀ (x y : Rat), (x + y).abs ≤ x.abs + y.abs
  mul : ∀ (x y : Rat), (x * y).abs = x.abs * y.abs
  mulLeMul : ∀ {a b c d : Rat}, a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b →
    a * c ≤ b * d
  mulSubMul : ∀ (a a0 b b0 : Rat),
    a * b - a0 * b0 = (a - a0) * b0 + a * (b - b0)
  absMulSub : ∀ (a a0 b b0 : Rat), (a * b - a0 * b0).abs ≤
    (a - a0).abs * b0.abs + a.abs * (b - b0).abs
  mulError : ∀ {a a0 b b0 A B da db : Rat}, (a - a0).abs ≤ da →
    (b - b0).abs ≤ db → a.abs ≤ A → b0.abs ≤ B → 0 ≤ da → 0 ≤ A →
    (a * b - a0 * b0).abs ≤ da * B + A * db

theorem rat_abs_summary : RatAbsSummary :=
  { nonneg := rat_abs_nonneg
    addLe := rat_abs_add_le
    mul := rat_abs_mul
    mulLeMul := rat_mul_le_mul
    mulSubMul := rat_mul_sub_mul
    absMulSub := rat_abs_mul_sub
    mulError := rat_abs_mul_error }

/-- Softmax normalization bound under the MUFU contract. -/
structure Fp32SoftmaxSummary where
  weightError : ∀ (m : MufuModel), m.Spec → ∀ (x s : Word),
    m.toRat s ≠ 0 → ∀ (A B : Rat),
    (m.toRat (m.expFun x)).abs ≤ A →
    (m.invRef (m.toRat s)).abs ≤ B → 0 ≤ m.expErr → 0 ≤ A →
    (m.toRat (m.expFun x) * m.toRat (m.invFun s) -
        m.expRef (m.toRat x) * m.invRef (m.toRat s)).abs ≤
      m.expErr * B + A * m.invErr
  sumReplicate : ∀ (n : Nat) (c : Rat),
    ratSum (List.replicate n c) = (n : Rat) * c
  termwise : ∀ (m : MufuModel), m.Spec → ∀ (s : Word), m.toRat s ≠ 0 →
    ∀ (A B : Rat), 0 ≤ m.expErr → 0 ≤ A →
    (m.invRef (m.toRat s)).abs ≤ B → ∀ (xs : List Word),
    (∀ x ∈ xs, (m.toRat (m.expFun x)).abs ≤ A) →
    RatTermwise
      (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s))
      (xs.map fun x => m.expRef (m.toRat x) * m.invRef (m.toRat s))
      (List.replicate xs.length (m.expErr * B + A * m.invErr))
  rowError : ∀ (m : MufuModel), m.Spec → ∀ (s : Word), m.toRat s ≠ 0 →
    ∀ (A B : Rat), 0 ≤ m.expErr → 0 ≤ A →
    (m.invRef (m.toRat s)).abs ≤ B → ∀ (xs : List Word),
    (∀ x ∈ xs, (m.toRat (m.expFun x)).abs ≤ A) →
    ratSum (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s)) -
        ratSum (xs.map fun x => m.expRef (m.toRat x) * m.invRef (m.toRat s)) ≤
      (xs.length : Rat) * (m.expErr * B + A * m.invErr) ∧
      ratSum (xs.map fun x => m.expRef (m.toRat x) * m.invRef (m.toRat s)) -
        ratSum (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s)) ≤
      (xs.length : Rat) * (m.expErr * B + A * m.invErr)

theorem fp32_softmax_summary : Fp32SoftmaxSummary :=
  { weightError := mufu_weight_error
    sumReplicate := ratSum_replicate
    termwise := mufu_softmax_termwise
    rowError := mufu_softmax_row_error }

/-- Weighted-sum error composition. -/
structure Fp32WeightedSumSummary where
  subMul : ∀ (a b c : Rat), (a - b) * c = a * c - b * c
  weightedError : ∀ (ws ws0 ds vs : List Rat), RatWeightedTermwise ws ws0 ds vs →
    ratMulSum ws vs - ratMulSum ws0 vs ≤ ratMulSum ds vs ∧
      ratMulSum ws0 vs - ratMulSum ws vs ≤ ratMulSum ds vs

theorem fp32_weighted_sum_summary : Fp32WeightedSumSummary :=
  { subMul := rat_sub_mul
    weightedError := ratMulSum_error }

/-- Score-to-exp error propagation. -/
structure Fp32ScoreExpSummary where
  subAddSub : ∀ (a b c : Rat), (a - b) + (b - c) = a - c
  absSubLeAdd : ∀ (a b c : Rat), (a - c).abs ≤ (a - b).abs + (b - c).abs
  expError : ∀ (m : MufuModel), m.Spec → ∀ (L : Rat), ExpLip m L →
    ∀ (x : Word) (sigma dsig : Rat), (m.toRat x - sigma).abs ≤ dsig →
    (m.toRat (m.expFun x) - m.expRef sigma).abs ≤ m.expErr + L * dsig
  expTermwise : ∀ (m : MufuModel), m.Spec → ∀ (L : Rat), ExpLip m L →
    ∀ (xs : List Word) (sigmas dsigs : List Rat),
    RatTermwise (xs.map m.toRat) sigmas dsigs →
    RatTermwise (xs.map fun x => m.toRat (m.expFun x)) (sigmas.map m.expRef)
      (dsigs.map fun d => m.expErr + L * d)

theorem fp32_score_exp_summary : Fp32ScoreExpSummary :=
  { subAddSub := rat_sub_add_sub
    absSubLeAdd := rat_abs_sub_le_add
    expError := mufu_exp_error
    expTermwise := mufu_exp_termwise }

/-- End-to-end attention row output bound. -/
structure Fp32RowOutputSummary where
  bridge : ∀ (ws ws0 ds vs : List Rat), RatTermwise ws ws0 ds →
    (∀ v ∈ vs, 0 ≤ v) → vs.length = ws.length →
    RatWeightedTermwise ws ws0 ds vs
  weightTermwise : ∀ (m : MufuModel), m.Spec → ∀ (L : Rat), ExpLip m L →
    ∀ (s : Word), m.toRat s ≠ 0 → ∀ (A B : Rat), 0 ≤ A →
    (m.invRef (m.toRat s)).abs ≤ B →
    ∀ (xs : List Word) (sigmas dsigs : List Rat),
    RatTermwise (xs.map m.toRat) sigmas dsigs → (∀ d ∈ dsigs, 0 ≤ d) →
    (∀ x ∈ xs, (m.toRat (m.expFun x)).abs ≤ A) →
    RatTermwise (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s))
      (sigmas.map fun sg => m.expRef sg * m.invRef (m.toRat s))
      (dsigs.map fun d => (m.expErr + L * d) * B + A * m.invErr)
  outputError : ∀ (m : MufuModel), m.Spec → ∀ (L : Rat), ExpLip m L →
    ∀ (s : Word), m.toRat s ≠ 0 → ∀ (A B : Rat), 0 ≤ A →
    (m.invRef (m.toRat s)).abs ≤ B →
    ∀ (xs : List Word) (sigmas dsigs vs : List Rat),
    RatTermwise (xs.map m.toRat) sigmas dsigs → (∀ d ∈ dsigs, 0 ≤ d) →
    (∀ x ∈ xs, (m.toRat (m.expFun x)).abs ≤ A) → (∀ v ∈ vs, 0 ≤ v) →
    vs.length = xs.length →
    ratMulSum (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s)) vs -
        ratMulSum (sigmas.map fun sg => m.expRef sg * m.invRef (m.toRat s)) vs ≤
      ratMulSum (dsigs.map fun d => (m.expErr + L * d) * B + A * m.invErr) vs ∧
      ratMulSum (sigmas.map fun sg => m.expRef sg * m.invRef (m.toRat s)) vs -
        ratMulSum (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s)) vs ≤
      ratMulSum (dsigs.map fun d => (m.expErr + L * d) * B + A * m.invErr) vs

theorem fp32_row_output_summary : Fp32RowOutputSummary :=
  { bridge := ratWeightedTermwise_of_termwise
    weightTermwise := mufu_row_weight_termwise
    outputError := mufu_row_output_error }

/-- QK-fed attention row bound. -/
structure Fp32QKRowSummary where
  nonneg : ∀ (l : List Rat), (∀ x ∈ l, 0 ≤ x) → 0 ≤ ratSum l
  halfUlpNonneg : ∀ (x : Word), 0 ≤ f32HalfUlp x
  budgetNonneg : ∀ (pairs : List (Word × Word)),
    ∀ d ∈ fp32DotBudget pairs, 0 ≤ d
  scoreTermwise : ∀ (m : MufuModel),
    ∀ (rows : List (Word × List (Word × Word))),
    (∀ r ∈ rows, ∀ p ∈ r.2, WordPairOk p) →
    (∀ r ∈ rows, m.toRat r.1 = ratSum (fp32DotSignal r.2)) →
    RatTermwise (qkScoreWords rows |>.map m.toRat) (qkSigmas rows)
      (qkBudgets rows)
  rowOutput : ∀ (m : MufuModel), m.Spec → ∀ (L : Rat), ExpLip m L →
    ∀ (s : Word), m.toRat s ≠ 0 → ∀ (A B : Rat), 0 ≤ A →
    (m.invRef (m.toRat s)).abs ≤ B →
    ∀ (rows : List (Word × List (Word × Word))),
    (∀ r ∈ rows, ∀ p ∈ r.2, WordPairOk p) →
    (∀ r ∈ rows, m.toRat r.1 = ratSum (fp32DotSignal r.2)) →
    (∀ x ∈ qkScoreWords rows, (m.toRat (m.expFun x)).abs ≤ A) →
    ∀ (vs : List Rat), (∀ v ∈ vs, 0 ≤ v) → vs.length = rows.length →
    ratMulSum (qkScoreWords rows |>.map fun x =>
        m.toRat (m.expFun x) * m.toRat (m.invFun s)) vs -
        ratMulSum (qkSigmas rows |>.map fun sg =>
          m.expRef sg * m.invRef (m.toRat s)) vs ≤
      ratMulSum (qkBudgets rows |>.map fun d =>
        (m.expErr + L * d) * B + A * m.invErr) vs ∧
      ratMulSum (qkSigmas rows |>.map fun sg =>
          m.expRef sg * m.invRef (m.toRat s)) vs -
        ratMulSum (qkScoreWords rows |>.map fun x =>
          m.toRat (m.expFun x) * m.toRat (m.invFun s)) vs ≤
      ratMulSum (qkBudgets rows |>.map fun d =>
        (m.expErr + L * d) * B + A * m.invErr) vs

theorem fp32_qk_row_summary : Fp32QKRowSummary :=
  { nonneg := ratSum_nonneg
    halfUlpNonneg := f32HalfUlp_nonneg
    budgetNonneg := fp32DotBudget_nonneg
    scoreTermwise := qk_score_termwise
    rowOutput := mufu_row_output_of_qk }

/-- Signed weighted-sum error. -/
structure Fp32SignedSumSummary where
  mulLeAbs : ∀ (x y : Rat), x * y ≤ x.abs * y.abs
  signedError : ∀ (l : List (Rat × Rat × Rat × Rat)), RatQuadTermwise l →
    ratQuadModel l - ratQuadExact l ≤ ratQuadBudget l ∧
      ratQuadExact l - ratQuadModel l ≤ ratQuadBudget l

theorem fp32_signed_sum_summary : Fp32SignedSumSummary :=
  { mulLeAbs := rat_mul_le_abs_mul_abs
    signedError := ratQuad_error }

/-- End-to-end PV term bound. -/
structure Fp32PVTotalSummary where
  pvTermTotal : ∀ (m : MufuModel), m.Spec → ∀ (L : Rat), ExpLip m L →
    ∀ (x : Word) (sigma dsig : Rat), 0 ≤ dsig →
    (m.toRat x - sigma).abs ≤ dsig → ∀ (s : Word), m.toRat s ≠ 0 →
    ∀ (A B : Rat), 0 ≤ A → (m.toRat (m.expFun x)).abs ≤ A →
    (m.invRef (m.toRat s)).abs ≤ B → ∀ (p : Word × Word), PVTermOk p →
    f32ClassValue (f32FlushSub p.1) =
      m.toRat (m.expFun x) * m.toRat (m.invFun s) →
    (f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2) -
        m.expRef sigma * m.invRef (m.toRat s) * f32ClassValue p.2).abs ≤
      (if f32IsSubnormal p.1 then 0 else f32HalfUlp (fp32Mul p.1 p.2)) +
        ((m.expErr + L * dsig) * B + A * m.invErr) * (f32ClassValue p.2).abs

theorem fp32_pv_total_summary : Fp32PVTotalSummary :=
  { pvTermTotal := pv_term_total }

/-- End-to-end PV row bound. -/
structure Fp32PVRowSummary where
  rowBound : ∀ (m : MufuModel), m.Spec → ∀ (L : Rat), ExpLip m L →
    ∀ (s : Word), m.toRat s ≠ 0 → ∀ (A B : Rat), 0 ≤ A →
    (m.invRef (m.toRat s)).abs ≤ B →
    ∀ (l : List (Word × Rat × Rat × (Word × Word))),
    PvRowTermwise m s L A B l →
    pvRowSig l - pvRowEx m s l ≤ pvRowBud m L A B l ∧
      pvRowEx m s l - pvRowSig l ≤ pvRowBud m L A B l

theorem fp32_pv_row_summary : Fp32PVRowSummary :=
  { rowBound := pvRow_bound }

/-- The mixed subnormal-times-normal product. -/
structure Fp32SubnormalMixedSummary where
  shiftPos : ∀ (a b : Word), f32Exp b ≤ 149 → 0 < f32SubMulMixedShift a b
  shiftAdd : ∀ (a b : Word), f32Exp b ≤ 149 →
    f32SubMulMixedShift a b + f32Exp b = 150
  wordValue : ∀ (a b : Word) (s : Bool), f32SubMulMixedFrac a b < 2 ^ 23 →
    f32SubValue (f32SubMulMixedWord s a b) =
      (f32SubMulMixedFrac a b : Rat) / (2 : Rat) ^ 149
  fracMulScaled : ∀ (a b : Word),
    f32Frac a * f32Scaled b = f32Frac a * f32Sig b * 2 ^ f32Exp b
  scaledHalf : ∀ (a b : Word), f32Exp b ≤ 149 →
    f32SubMulMixedFrac a b * 2 ^ 150 ≤
        f32Frac a * f32Sig b * 2 ^ f32Exp b + 2 ^ 149 ∧
      f32Frac a * f32Sig b * 2 ^ f32Exp b ≤
        f32SubMulMixedFrac a b * 2 ^ 150 + 2 ^ 149

theorem fp32_subnormal_mixed_summary : Fp32SubnormalMixedSummary :=
  { shiftPos := f32SubMulMixedShift_pos
    shiftAdd := f32SubMulMixedShift_add
    wordValue := f32SubValue_f32SubMulMixedWord
    fracMulScaled := f32Frac_mul_scaled
    scaledHalf := f32SubMulMixedFrac_scaled_half }

/-- The mixed product value scaling identities. -/
structure Fp32SubnormalMixedValueSummary where
  subValueScaled : ∀ (x : Word), f32SubValue x * (2 : Rat) ^ 149 = (f32Frac x : Rat)
  div149Mul150 : ∀ (fa : Nat),
    (fa : Rat) / (2 : Rat) ^ 149 * (2 : Rat) ^ 150 = (fa : Rat) * 2
  mulMulSwap : ∀ (a b c d : Rat), (a * b) * (c * d) = (a * c) * (b * d)
  mixedScaled : ∀ (fa S : Nat),
    (fa : Rat) / (2 : Rat) ^ 149 * ((S : Rat) / (2 : Rat) ^ 150) *
        (2 : Rat) ^ 300 = ((fa * S * 2 : Nat) : Rat)
  mixedValueScaled : ∀ (a b : Word),
    (f32SubValue a * f32Value b) * (2 : Rat) ^ 300 =
      ((f32Frac a * f32Scaled b * 2 : Nat) : Rat)

theorem fp32_subnormal_mixed_value_summary : Fp32SubnormalMixedValueSummary :=
  { subValueScaled := f32SubValue_mul_two_pow_149
    div149Mul150 := rat_div_149_mul_150
    mulMulSwap := rat_mul_mul_swap
    mixedScaled := rat_mixed_scaled_mul
    mixedValueScaled := f32SubValue_mul_f32Value_mul_two_pow_300 }

/-- The mixed product half-ulp value bound. -/
structure Fp32SubnormalMixedHalfSummary where
  powRatio : ((2 ^ 150 : Nat) : Rat) / (2 : Rat) ^ 300 =
    (2 : Rat) ^ (-150 : Int)
  scaledDouble : ∀ (a b : Word), f32Exp b ≤ 149 →
    f32SubMulMixedFrac a b * 2 ^ 151 ≤
        f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 + 2 ^ 150 ∧
      f32Frac a * f32Sig b * 2 ^ f32Exp b * 2 ≤
        f32SubMulMixedFrac a b * 2 ^ 151 + 2 ^ 150
  halfUlp : ∀ (a b : Word) (s : Bool), f32Exp b ≤ 149 →
    f32SubMulMixedFrac a b < 2 ^ 23 →
    f32SubValue (f32SubMulMixedWord s a b) - f32SubValue a * f32Value b ≤
        (2 : Rat) ^ (-150 : Int) ∧
      f32SubValue a * f32Value b - f32SubValue (f32SubMulMixedWord s a b) ≤
        (2 : Rat) ^ (-150 : Int)

theorem fp32_subnormal_mixed_half_summary : Fp32SubnormalMixedHalfSummary :=
  { powRatio := rat_two_pow_150_div_300
    scaledDouble := mixed_scaled_double
    halfUlp := f32SubValue_f32SubMulMixedWord_halfUlp }

/-- Normal multiply flags. -/
structure Fp32MulFlagSummary where
  exactIff : ∀ (p : Nat), fpMulRoundNat p = p ↔ 2 ^ fpMulShift p ∣ p
  inexactIff : ∀ (a b : Word), fp32MulInexact a b = true ↔
    ¬ 2 ^ fpMulShift (fpMulSig a b) ∣ fpMulSig a b
  overflowValue : ∀ (a b : Word) (sga sgb : Bool) (ea fa eb fb : Nat),
    decodeF32 a = .normal sga ea fa → decodeF32 b = .normal sgb eb fb →
    fp32MulOverflow a b = true → f32ClassValue (fp32MulFull a b) = 0

theorem fp32_mul_flag_summary : Fp32MulFlagSummary :=
  { exactIff := fpMulRoundNat_eq_iff
    inexactIff := fp32MulInexact_iff
    overflowValue := f32ClassValue_fp32MulFull_overflow }

/-- The subnormal-times-subnormal product. -/
structure Fp32SubnormalSubSummary where
  wordValue : ∀ (a b : Word) (s : Bool), f32SubMulSubFrac a b < 2 ^ 23 →
    f32SubValue (f32SubMulSubWord s a b) =
      (f32SubMulSubFrac a b : Rat) / (2 : Rat) ^ 149
  scaledHalf : ∀ (a b : Word),
    f32SubMulSubFrac a b * 2 ^ 150 ≤ 2 * f32Frac a * f32Frac b + 2 ^ 149 ∧
      2 * f32Frac a * f32Frac b ≤ f32SubMulSubFrac a b * 2 ^ 150 + 2 ^ 149
  subValueScaled : ∀ (x : Word),
    f32SubValue x * (2 : Rat) ^ 299 = ((f32Frac x * 2 ^ 150 : Nat) : Rat)

theorem fp32_subnormal_sub_summary : Fp32SubnormalSubSummary :=
  { wordValue := f32SubValue_f32SubMulSubWord
    scaledHalf := f32SubMulSubFrac_scaled_half
    subValueScaled := f32SubValue_mul_two_pow_299 }

/-- The sub-subnormal product value scaling identities. -/
structure Fp32SubnormalSubValueSummary where
  split : (2 : Rat) ^ 299 = (2 : Rat) ^ 149 * (2 : Rat) ^ 150
  invSplit : ((2 : Rat) ^ 149)⁻¹ * ((2 : Rat) ^ 149)⁻¹ *
    ((2 : Rat) ^ 149 * (2 : Rat) ^ 150) = 2
  exactScaled : ∀ (a b : Word), (f32SubValue a * f32SubValue b) *
    (2 : Rat) ^ 299 = ((2 * f32Frac a * f32Frac b : Nat) : Rat)
  slackRate : ((2 ^ 149 : Nat) : Rat) / (2 : Rat) ^ 299 =
    (2 : Rat) ^ (-150 : Int)

theorem fp32_subnormal_sub_value_summary : Fp32SubnormalSubValueSummary :=
  { split := rat_two_pow_299_split
    invSplit := rat_inv149_sq_split
    exactScaled := f32SubValue_mul_f32SubValue_mul_two_pow_299
    slackRate := rat_two_pow_149_div_299 }

/-- The sub-subnormal product half-ulp value bound. -/
structure Fp32SubnormalSubHalfSummary where
  fracScaled : ∀ (f : Nat),
    (f : Rat) / (2 : Rat) ^ 149 * (2 : Rat) ^ 299 = ((f * 2 ^ 150 : Nat) : Rat)
  wordScaled : ∀ (a b : Word) (s : Bool), f32SubMulSubFrac a b < 2 ^ 23 →
    f32SubValue (f32SubMulSubWord s a b) * (2 : Rat) ^ 299 =
      ((f32SubMulSubFrac a b * 2 ^ 150 : Nat) : Rat)
  wordInv : ∀ (a b : Word) (s : Bool), f32SubMulSubFrac a b < 2 ^ 23 →
    ((f32SubMulSubFrac a b * 2 ^ 150 : Nat) : Rat) * ((2 : Rat) ^ 299)⁻¹ =
      f32SubValue (f32SubMulSubWord s a b)
  exactInv : ∀ (a b : Word),
    ((2 * f32Frac a * f32Frac b : Nat) : Rat) * ((2 : Rat) ^ 299)⁻¹ =
      f32SubValue a * f32SubValue b
  halfUlp : ∀ (a b : Word) (s : Bool), f32SubMulSubFrac a b < 2 ^ 23 →
    f32SubValue (f32SubMulSubWord s a b) - f32SubValue a * f32SubValue b ≤
        (2 : Rat) ^ (-150 : Int) ∧
      f32SubValue a * f32SubValue b - f32SubValue (f32SubMulSubWord s a b) ≤
        (2 : Rat) ^ (-150 : Int)

theorem fp32_subnormal_sub_half_summary : Fp32SubnormalSubHalfSummary :=
  { fracScaled := rat_frac_div149_mul_299
    wordScaled := f32SubMulSubWord_scaled
    wordInv := f32SubMulSubWord_inv
    exactInv := f32SubValue_mul_f32SubValue_inv
    halfUlp := f32SubValue_f32SubMulSubWord_halfUlp }

/-- Epilogue reciprocal gluing to the PV row bound. -/
structure Fp32EpilogueGlueSummary where
  epilogueError : ∀ (m : MufuModel), m.Spec → ∀ (L : Rat), ExpLip m L →
    ∀ (s : Word), m.toRat s ≠ 0 → ∀ (A B : Rat), 0 ≤ A →
    (m.invRef (m.toRat s)).abs ≤ B →
    ∀ (l : List (Word × Rat × Rat × (Word × Word))),
    PvRowTermwise m s L A B l →
    (m.toRat (m.invFun s) * pvRowSig l -
        m.invRef (m.toRat s) * pvRowEx m s l).abs ≤
      m.invErr * (pvRowEx m s l).abs +
        (m.toRat (m.invFun s)).abs * pvRowBud m L A B l

theorem fp32_epilogue_glue_summary : Fp32EpilogueGlueSummary :=
  { epilogueError := pvRow_epilogue_error }

/-- The FMHA DPAS phase chain. -/
structure Fp32DpasPhaseSummary where
  frame : ∀ (rf : RegFile) (ds : List FmhaDpas) (r e : Nat),
    (∀ d ∈ ds, ¬ inTileC d.acc0 r e) → runFmhaDpas rf ds r e = rf r e
  prefillFrame : ∀ (rf : RegFile) (r e : Nat),
    (∀ d ∈ fmhaDpas, ¬ inTileC d.acc0 r e) →
      runFmhaDpas rf fmhaDpas r e = rf r e
  acc0Count : (fmhaDpas.map (fun d => d.acc0)).eraseDups.length = 20
  qkAcc0Count : (qkDpas.map (fun d => d.acc0)).eraseDups.length = 4
  pvAcc0Count : (pvDpas.map (fun d => d.acc0)).eraseDups.length = 16

theorem fp32_dpas_phase_summary : Fp32DpasPhaseSummary :=
  { frame := runFmhaDpas_frame
    prefillFrame := runFmhaPrefillDpas_frame
    acc0Count := fmhaDpas_acc0_count
    qkAcc0Count := qkDpas_acc0_count
    pvAcc0Count := pvDpas_acc0_count }

/-- The FMHA DPAS slab-value chain. -/
structure Fp32DpasSumSummary where
  slabStep : ∀ (rf : RegFile) (d e : FmhaDpas), d.acc0 = e.acc0 →
    e.acc0 + 8 ≤ e.srcA → e.acc0 + 8 ≤ e.srcB → ∀ m n,
    fmhaBf16Slab (fmhaAtomStep rf d) e m n = fmhaBf16Slab rf e m n
  acc0Sum : ∀ (rf : RegFile) (ds : List FmhaDpas) (a : Nat),
    (∀ d ∈ ds, d.acc0 = a) → (∀ d ∈ ds, a + 8 ≤ d.srcA) →
    (∀ d ∈ ds, a + 8 ≤ d.srcB) → ∀ m n, m < 8 → n < 8 →
    readTileC (runFmhaDpas rf ds) a m n =
      readTileC rf a m n + (ds.map fun d => fmhaBf16Slab rf d m n).sum
  runEqFold : ∀ (rf : RegFile) (ds : List FmhaDpas),
    runFmhaDpas rf ds = fmhaAtomRun ds rf
  acc0SumGeneral : ∀ (rf : RegFile) (ds : List FmhaDpas) (a : Nat),
    (∀ d ∈ ds, d.acc0 = a) →
    (∀ d ∈ ds, a + 8 ≤ d.srcA ∨ d.srcA + 8 ≤ a) →
    (∀ d ∈ ds, a + 8 ≤ d.srcB ∨ d.srcB + 8 ≤ a) →
    ∀ m n, m < 8 → n < 8 →
    readTileC (runFmhaDpas rf ds) a m n =
      readTileC rf a m n + (ds.map fun d => fmhaBf16Slab rf d m n).sum

theorem fp32_dpas_sum_summary : Fp32DpasSumSummary :=
  { slabStep := fmhaBf16Slab_step
    acc0Sum := runFmhaDpas_acc0_sum
    runEqFold := runFmhaDpas_eq_fmhaAtomRun
    acc0SumGeneral := runFmhaDpas_acc0_sum_general }

/-- Phase-interleaved DPAS sums. -/
structure Fp32DpasPhaseSumSummary where
  slabStepGen : ∀ (rf : RegFile) (d e : FmhaDpas),
    (d.acc0 + 8 ≤ e.srcA ∨ e.srcA + 15 < d.acc0) →
    (d.acc0 + 8 ≤ e.srcB ∨ e.srcB + 7 < d.acc0) →
    ∀ m n, m < 8 → n < 8 →
    fmhaBf16Slab (fmhaAtomStep rf d) e m n = fmhaBf16Slab rf e m n
  multiBlock : ∀ (rf : RegFile) (ds : List FmhaDpas) (a : Nat),
    (∀ d ∈ ds, d.acc0 ≠ a → a + 8 ≤ d.acc0 ∨ d.acc0 + 8 ≤ a) →
    (∀ e ∈ ds, ∀ w, w ∈ a :: ds.map (fun d => d.acc0) →
      (w + 8 ≤ e.srcA ∨ e.srcA + 15 < w) ∧
        (w + 8 ≤ e.srcB ∨ e.srcB + 7 < w)) →
    ∀ m n, m < 8 → n < 8 →
    readTileC (runFmhaDpas rf ds) a m n =
      readTileC rf a m n +
        ((ds.filter (fun d => d.acc0 = a)).map
          fun d => fmhaBf16Slab rf d m n).sum
  qkPhaseSums : ∀ (rf : RegFile) (a : Nat),
    a ∈ ([42, 50, 58, 66] : List Nat) → ∀ (m n : Nat), m < 8 → n < 8 →
    readTileC (runFmhaDpas rf qkDpas) a m n =
      readTileC rf a m n +
        ((qkDpas.filter (fun d => decide (d.acc0 = a))).map
          fun d => fmhaBf16Slab rf d m n).sum
  pvPhaseSums : ∀ (rf : RegFile) (a : Nat), a ∈ pvBlocks →
    ∀ (m n : Nat), m < 8 → n < 8 →
    readTileC (runFmhaDpas rf pvDpas) a m n =
      readTileC rf a m n +
        ((pvDpas.filter (fun d => decide (d.acc0 = a))).map
          fun d => fmhaBf16Slab rf d m n).sum
  qkVsPvSep : (pvBlocks.all (fun w => qkDpas.all (fun e =>
      (w + 8 ≤ e.srcA ∨ e.srcA + 15 < w) ∧
        (w + 8 ≤ e.srcB ∨ e.srcB + 7 < w)))) = true
  pvVsQk66 : (pvDpas.all (fun e =>
      (66 + 8 ≤ e.srcA ∨ e.srcA + 15 < 66) ∧
        (66 + 8 ≤ e.srcB ∨ e.srcB + 7 < 66))) = true
  pvOverlapQk42 :
    (pvDpas.filter (fun e =>
      !((42 + 8 ≤ e.srcA ∨ e.srcA + 15 < 42) ∧
        (42 + 8 ≤ e.srcB ∨ e.srcB + 7 < 42)))).length = 16
  pvOverlapQk58 :
    (pvDpas.filter (fun e =>
      !((58 + 8 ≤ e.srcA ∨ e.srcA + 15 < 58) ∧
        (58 + 8 ≤ e.srcB ∨ e.srcB + 7 < 58)))).length = 8
  pvOverlapQk66 :
    (pvDpas.filter (fun e =>
      !((66 + 8 ≤ e.srcA ∨ e.srcA + 15 < 66) ∧
        (66 + 8 ≤ e.srcB ∨ e.srcB + 7 < 66)))).length = 0

theorem fp32_dpas_phase_sum_summary : Fp32DpasPhaseSumSummary :=
  { slabStepGen := fmhaBf16Slab_step_gen
    multiBlock := runFmhaDpas_multiBlock
    qkPhaseSums := qkPhase_sums
    pvPhaseSums := pvPhase_sums
    qkVsPvSep := qkDpas_vs_pvBlocks_sep
    pvVsQk66 := pvDpas_vs_qk66_sep
    pvOverlapQk42 := pvDpas_overlap_qk42_count
    pvOverlapQk58 := pvDpas_overlap_qk58_count
    pvOverlapQk66 := pvDpas_overlap_qk66_count }

/-- The exp block's register footprint. -/
structure Fp32ExpFootprintSummary where
  expsLength : fmhaExps.length = 33
  dstsLength : expDsts.length = 33
  coverQk42 : ([42, 43, 44, 45, 46, 47, 48, 49].all (fun r =>
    expDsts.any (fun d => decide (d ≤ r) && decide (r ≤ d + 1)))) = true
  noQk58 : ([58, 59, 60, 61, 62, 63, 64, 65].all (fun r =>
    !(expDsts.any (fun d => decide (d ≤ r) && decide (r ≤ d + 1))))) = true
  srcA14Count : (pvDpas.filter (fun d => decide (d.srcA = 14))).length = 8
  srcA14Accs : (pvDpas.filter (fun d => decide (d.srcA = 14))).map
      (fun d => d.acc0) = [98, 82, 114, 130, 146, 162, 178, 194]
  movesChains : ([⟨17, 7⟩, ⟨14, 30⟩, ⟨21, 14⟩, ⟨25, 18⟩] : List PWordMove).all
    (fun m => prefillPWordMoveList.contains m) = true

theorem fp32_exp_footprint_summary : Fp32ExpFootprintSummary :=
  { expsLength := fmhaExps_length
    dstsLength := expDsts_length
    coverQk42 := expDsts_cover_qk42
    noQk58 := expDsts_no_qk58
    srcA14Count := pvDpas_srcA14_count
    srcA14Accs := pvDpas_srcA14_accs
    movesChains := prefillMoves_chains }

/-- The first epilogue window's value error. -/
structure FmhaEpilogueFirstWindowErrorSummary where
  laneError : ∀ (st st' : TlaState) (r d j k : Nat), k < 16 →
    st'.regs d k = fp32Mul (st.regs r k) (st.regs 4 j) →
    f32MulOk (st.regs r k) (st.regs 4 j) →
    (f32SignedValue (st'.regs d k) -
        f32SignedValue (st.regs r k) * f32SignedValue (st.regs 4 j)).abs ≤
      f32HalfUlp (fp32Mul (st.regs r k) (st.regs 4 j))
  windowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(74, 0), (75, 1), (76, 2), (77, 3), (78, 4), (79, 5),
        (80, 6), (81, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st firstNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 218 k) -
          f32SignedValue (st.regs 74 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 74 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 219 k) -
          f32SignedValue (st.regs 75 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 75 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 220 k) -
          f32SignedValue (st.regs 76 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 76 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 221 k) -
          f32SignedValue (st.regs 77 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 77 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 222 k) -
          f32SignedValue (st.regs 78 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 78 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 223 k) -
          f32SignedValue (st.regs 79 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 79 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 224 k) -
          f32SignedValue (st.regs 80 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 80 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 225 k) -
          f32SignedValue (st.regs 81 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 81 k) (st.regs 4 7)))

theorem fmha_epilogue_first_window_error_summary :
    FmhaEpilogueFirstWindowErrorSummary :=
  { laneError := firstNormLane_error
    windowError := firstNormRun_error }

/-- The second epilogue window's value error. -/
structure FmhaEpilogueSecondWindowErrorSummary where
  secondWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(82, 8), (83, 9), (84, 10), (85, 11), (86, 12), (87, 13),
        (88, 14), (89, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st secondNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 210 k) -
          f32SignedValue (st.regs 82 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 82 k) (st.regs 4 8)))

theorem fmha_epilogue_second_window_error_summary :
    FmhaEpilogueSecondWindowErrorSummary :=
  { secondWindowError := by
      intro st hok
      obtain ⟨st', hrun, h210, _⟩ := secondNormRun_error st hok
      exact ⟨st', hrun, h210⟩ }

/-- The remaining epilogue windows' value errors, windows 3-16. -/
structure FmhaEpilogueRemainingWindowErrorSummary where
  thirdWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(90, 0), (91, 1), (92, 2), (93, 3), (94, 4), (95, 5),
        (96, 6), (97, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st thirdNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 202 k) -
          f32SignedValue (st.regs 90 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 90 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 203 k) -
          f32SignedValue (st.regs 91 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 91 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 204 k) -
          f32SignedValue (st.regs 92 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 92 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 205 k) -
          f32SignedValue (st.regs 93 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 93 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 206 k) -
          f32SignedValue (st.regs 94 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 94 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 207 k) -
          f32SignedValue (st.regs 95 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 95 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 208 k) -
          f32SignedValue (st.regs 96 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 96 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 209 k) -
          f32SignedValue (st.regs 97 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 97 k) (st.regs 4 7)))
  fourthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(98, 8), (99, 9), (100, 10), (101, 11), (102, 12), (103, 13),
        (104, 14), (105, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st fourthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 7 k) -
          f32SignedValue (st.regs 98 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 98 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 8 k) -
          f32SignedValue (st.regs 99 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 99 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 9 k) -
          f32SignedValue (st.regs 100 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 100 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 10 k) -
          f32SignedValue (st.regs 101 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 101 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 11 k) -
          f32SignedValue (st.regs 102 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 102 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 12 k) -
          f32SignedValue (st.regs 103 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 103 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 13 k) -
          f32SignedValue (st.regs 104 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 104 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 14 k) -
          f32SignedValue (st.regs 105 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 105 k) (st.regs 4 15)))
  fifthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(106, 0), (107, 1), (108, 2), (109, 3), (110, 4), (111, 5),
        (112, 6), (113, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st fifthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 15 k) -
          f32SignedValue (st.regs 106 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 106 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 16 k) -
          f32SignedValue (st.regs 107 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 107 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 17 k) -
          f32SignedValue (st.regs 108 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 108 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 18 k) -
          f32SignedValue (st.regs 109 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 109 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 19 k) -
          f32SignedValue (st.regs 110 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 110 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 20 k) -
          f32SignedValue (st.regs 111 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 111 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 21 k) -
          f32SignedValue (st.regs 112 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 112 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 22 k) -
          f32SignedValue (st.regs 113 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 113 k) (st.regs 4 7)))
  sixthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(114, 8), (115, 9), (116, 10), (117, 11), (118, 12), (119, 13),
        (120, 14), (121, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st sixthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 23 k) -
          f32SignedValue (st.regs 114 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 114 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 24 k) -
          f32SignedValue (st.regs 115 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 115 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 25 k) -
          f32SignedValue (st.regs 116 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 116 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 26 k) -
          f32SignedValue (st.regs 117 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 117 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 27 k) -
          f32SignedValue (st.regs 118 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 118 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 28 k) -
          f32SignedValue (st.regs 119 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 119 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 29 k) -
          f32SignedValue (st.regs 120 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 120 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 30 k) -
          f32SignedValue (st.regs 121 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 121 k) (st.regs 4 15)))
  seventhWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(122, 0), (123, 1), (124, 2), (125, 3), (126, 4), (127, 5),
        (128, 6), (129, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st seventhNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 31 k) -
          f32SignedValue (st.regs 122 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 122 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 32 k) -
          f32SignedValue (st.regs 123 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 123 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 33 k) -
          f32SignedValue (st.regs 124 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 124 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 34 k) -
          f32SignedValue (st.regs 125 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 125 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 35 k) -
          f32SignedValue (st.regs 126 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 126 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 36 k) -
          f32SignedValue (st.regs 127 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 127 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 37 k) -
          f32SignedValue (st.regs 128 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 128 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 38 k) -
          f32SignedValue (st.regs 129 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 129 k) (st.regs 4 7)))
  eighthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(130, 8), (131, 9), (132, 10), (133, 11), (134, 12), (135, 13),
        (136, 14), (137, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st eighthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 39 k) -
          f32SignedValue (st.regs 130 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 130 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 40 k) -
          f32SignedValue (st.regs 131 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 131 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 41 k) -
          f32SignedValue (st.regs 132 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 132 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 42 k) -
          f32SignedValue (st.regs 133 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 133 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 43 k) -
          f32SignedValue (st.regs 134 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 134 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 44 k) -
          f32SignedValue (st.regs 135 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 135 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 45 k) -
          f32SignedValue (st.regs 136 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 136 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 46 k) -
          f32SignedValue (st.regs 137 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 137 k) (st.regs 4 15)))
  ninthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(138, 0), (139, 1), (140, 2), (141, 3), (142, 4), (143, 5),
        (144, 6), (145, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st ninthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 47 k) -
          f32SignedValue (st.regs 138 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 138 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 48 k) -
          f32SignedValue (st.regs 139 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 139 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 49 k) -
          f32SignedValue (st.regs 140 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 140 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 50 k) -
          f32SignedValue (st.regs 141 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 141 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 51 k) -
          f32SignedValue (st.regs 142 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 142 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 52 k) -
          f32SignedValue (st.regs 143 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 143 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 53 k) -
          f32SignedValue (st.regs 144 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 144 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 54 k) -
          f32SignedValue (st.regs 145 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 145 k) (st.regs 4 7)))
  tenthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(146, 8), (147, 9), (148, 10), (149, 11), (150, 12), (151, 13),
        (152, 14), (153, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st tenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 55 k) -
          f32SignedValue (st.regs 146 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 146 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 56 k) -
          f32SignedValue (st.regs 147 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 147 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 57 k) -
          f32SignedValue (st.regs 148 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 148 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 58 k) -
          f32SignedValue (st.regs 149 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 149 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 59 k) -
          f32SignedValue (st.regs 150 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 150 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 60 k) -
          f32SignedValue (st.regs 151 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 151 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 61 k) -
          f32SignedValue (st.regs 152 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 152 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 62 k) -
          f32SignedValue (st.regs 153 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 153 k) (st.regs 4 15)))
  eleventhWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(154, 0), (155, 1), (156, 2), (157, 3), (158, 4), (159, 5),
        (160, 6), (161, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st eleventhNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 63 k) -
          f32SignedValue (st.regs 154 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 154 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 64 k) -
          f32SignedValue (st.regs 155 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 155 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 65 k) -
          f32SignedValue (st.regs 156 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 156 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 66 k) -
          f32SignedValue (st.regs 157 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 157 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 67 k) -
          f32SignedValue (st.regs 158 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 158 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 68 k) -
          f32SignedValue (st.regs 159 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 159 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 69 k) -
          f32SignedValue (st.regs 160 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 160 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 70 k) -
          f32SignedValue (st.regs 161 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 161 k) (st.regs 4 7)))
  twelfthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(162, 8), (163, 9), (164, 10), (165, 11), (166, 12), (167, 13),
        (168, 14), (169, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st twelfthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 71 k) -
          f32SignedValue (st.regs 162 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 162 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 72 k) -
          f32SignedValue (st.regs 163 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 163 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 73 k) -
          f32SignedValue (st.regs 164 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 164 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 74 k) -
          f32SignedValue (st.regs 165 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 165 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 75 k) -
          f32SignedValue (st.regs 166 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 166 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 76 k) -
          f32SignedValue (st.regs 167 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 167 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 77 k) -
          f32SignedValue (st.regs 168 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 168 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 78 k) -
          f32SignedValue (st.regs 169 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 169 k) (st.regs 4 15)))
  thirteenthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(170, 0), (171, 1), (172, 2), (173, 3), (174, 4), (175, 5),
        (176, 6), (177, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st thirteenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 79 k) -
          f32SignedValue (st.regs 170 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 170 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 80 k) -
          f32SignedValue (st.regs 171 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 171 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 81 k) -
          f32SignedValue (st.regs 172 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 172 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 82 k) -
          f32SignedValue (st.regs 173 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 173 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 83 k) -
          f32SignedValue (st.regs 174 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 174 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 84 k) -
          f32SignedValue (st.regs 175 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 175 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 85 k) -
          f32SignedValue (st.regs 176 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 176 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 86 k) -
          f32SignedValue (st.regs 177 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 177 k) (st.regs 4 7)))
  fourteenthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(178, 8), (179, 9), (180, 10), (181, 11), (182, 12), (183, 13),
        (184, 14), (185, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st fourteenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 87 k) -
          f32SignedValue (st.regs 178 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 178 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 88 k) -
          f32SignedValue (st.regs 179 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 179 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 89 k) -
          f32SignedValue (st.regs 180 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 180 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 90 k) -
          f32SignedValue (st.regs 181 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 181 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 91 k) -
          f32SignedValue (st.regs 182 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 182 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 92 k) -
          f32SignedValue (st.regs 183 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 183 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 93 k) -
          f32SignedValue (st.regs 184 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 184 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 94 k) -
          f32SignedValue (st.regs 185 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 185 k) (st.regs 4 15)))
  fifteenthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(186, 0), (187, 1), (188, 2), (189, 3), (190, 4), (191, 5),
        (192, 6), (193, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st fifteenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 95 k) -
          f32SignedValue (st.regs 186 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 186 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 96 k) -
          f32SignedValue (st.regs 187 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 187 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 97 k) -
          f32SignedValue (st.regs 188 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 188 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 98 k) -
          f32SignedValue (st.regs 189 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 189 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 99 k) -
          f32SignedValue (st.regs 190 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 190 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 100 k) -
          f32SignedValue (st.regs 191 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 191 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 101 k) -
          f32SignedValue (st.regs 192 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 192 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 102 k) -
          f32SignedValue (st.regs 193 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 193 k) (st.regs 4 7)))
  sixteenthWindowError : ∀ (st : TlaState),
    (∀ (r j : Nat),
      (r, j) ∈ ([(194, 8), (195, 9), (196, 10), (197, 11), (198, 12), (199, 13),
        (200, 14), (201, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) →
    ∃ st', runLseOps st sixteenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 103 k) -
          f32SignedValue (st.regs 194 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 194 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 104 k) -
          f32SignedValue (st.regs 195 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 195 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 105 k) -
          f32SignedValue (st.regs 196 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 196 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 106 k) -
          f32SignedValue (st.regs 197 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 197 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 107 k) -
          f32SignedValue (st.regs 198 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 198 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 108 k) -
          f32SignedValue (st.regs 199 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 199 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 109 k) -
          f32SignedValue (st.regs 200 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 200 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 110 k) -
          f32SignedValue (st.regs 201 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 201 k) (st.regs 4 15)))

theorem fmha_epilogue_remaining_window_error_summary :
    FmhaEpilogueRemainingWindowErrorSummary :=
  { thirdWindowError := thirdNormRun_error
    fourthWindowError := fourthNormRun_error
    fifthWindowError := fifthNormRun_error
    sixthWindowError := sixthNormRun_error
    seventhWindowError := seventhNormRun_error
    eighthWindowError := eighthNormRun_error
    ninthWindowError := ninthNormRun_error
    tenthWindowError := tenthNormRun_error
    eleventhWindowError := eleventhNormRun_error
    twelfthWindowError := twelfthNormRun_error
    thirteenthWindowError := thirteenthNormRun_error
    fourteenthWindowError := fourteenthNormRun_error
    fifteenthWindowError := fifteenthNormRun_error
    sixteenthWindowError := sixteenthNormRun_error }

/-- The full 128-mul normalization run's lane error. -/
structure FmhaNormAllRunErrorSummary where
  runError : ∀ (st : TlaState),
    (∀ e ∈ fmhaNormMulEntriesAll, ∀ k < 16,
      f32MulOk (st.regs e.src1Reg k) (st.regs 4 e.src2Sub)) →
    ∃ st', runLseOps st fmhaNormMulOps = some st' ∧
      ∀ e ∈ fmhaNormMulEntriesAll, ∀ k < 16,
        (f32SignedValue (st'.regs e.dstReg k) -
          f32SignedValue (st.regs e.src1Reg k) *
            f32SignedValue (st.regs 4 e.src2Sub)).abs ≤
        f32HalfUlp (fp32Mul (st.regs e.src1Reg k) (st.regs 4 e.src2Sub))

theorem fmha_norm_all_run_error_summary : FmhaNormAllRunErrorSummary :=
  { runError := fmhaNormAllRun_error }

/-- The PV interleaved schedule's operand-write census. -/
structure FmhaPvInterleaveSummary where
  atomCount : pvInterleavePcs.length = 32
  writes : pvInterleaveWrites =
    [(1543, 46, 16), (1545, 30, 16), (1606, 30, 16), (1609, 46, 16),
     (1624, 46, 16), (1636, 30, 16)]
  pWindowStable :
    (pvInterleaveGap.all (fun q => !q.2.hitsWindow 14 30)) = true
  vWindowWrites :
    (pvInterleaveGap.filter (fun q => q.2.hitsWindow 30 62)).map
        (fun q => q.1) = [1543, 1545, 1606, 1609, 1624, 1636]

theorem fmha_pv_interleave_summary : FmhaPvInterleaveSummary :=
  { atomCount := pvInterleavePcs_length
    writes := pvInterleaveWrites_eq
    pWindowStable := pvInterleave_pWindow_stable
    vWindowWrites := pvInterleave_vWindow_writes }

/-- The QK interleaved schedule's operand-write census. -/
structure FmhaQkInterleaveSummary where
  atomCount : qkInterleavePcs.length = 32
  writes : qkInterleaveWrites =
    [(1010, 22, 4), (1012, 14, 4), (1018, 14, 4), (1023, 18, 4),
     (1024, 10, 8), (1026, 30, 8), (1027, 22, 8), (1029, 18, 1),
     (1034, 10, 8), (1036, 18, 4), (1042, 14, 4), (1060, 14, 4),
     (1065, 30, 8), (1070, 10, 8), (1072, 18, 1), (1078, 22, 8),
     (1082, 10, 8), (1084, 18, 4), (1090, 14, 4), (1108, 14, 4),
     (1113, 30, 8), (1118, 10, 8), (1120, 18, 1), (1126, 22, 8),
     (1130, 10, 8), (1136, 14, 4), (1152, 14, 4)]
  noAccWrites :
    (qkInterleaveGap.all (fun q => !q.2.hitsWindow 38 74)) = true
  hiStable :
    (qkInterleaveGap.all (fun q => !q.2.hitsWindow 200 250)) = true

theorem fmha_qk_interleave_summary : FmhaQkInterleaveSummary :=
  { atomCount := qkInterleavePcs_length
    writes := qkInterleaveWrites_eq
    noAccWrites := qkInterleave_noAccWrites
    hiStable := qkInterleave_hiStable }

/-- The QK-to-PV transition's P-window census. -/
structure FmhaTransitionSummary where
  startPc : transitionStart = 1162
  endPc : transitionEnd = 1456
  gapLength : transitionGap.length = 293
  lastWrites :
    (List.range 16).all (fun i =>
      match lastWriteOf (14 + i) with
      | some pc => prefillPWordMovePcs.contains pc
      | none => false) = true
  pvStable :
    (fmhaPrefillPc.filter (fun q => transitionEnd ≤ q.1 && q.1 ≤ pvLastPc)).all
        (fun q => !q.2.hitsWindow 14 30) = true

set_option maxRecDepth 1000000 in
theorem fmha_transition_summary : FmhaTransitionSummary :=
  { startPc := transitionStart_eq
    endPc := transitionEnd_eq
    gapLength := transitionGap_length
    lastWrites := pWindow_lastWrites_moves
    pvStable := pvPhase_pWindow_stable }

/-- The P window's source provenance. -/
structure FmhaPvProvenanceSummary where
  sourceCount : pvSourceRegs.length = 26
  covered : pvSourceRegs.all transitionCovers = true
  lastWriters :
    pvSourceRegs.map lastTransitionWriteOf =
      [some 1412, some 1422, some 1422, some 1426, some 1427, some 1427,
       some 1417, some 1394, some 1399, some 1396, some 1396, some 1389,
       some 1398, some 1402, some 1402, some 1402, some 1402, some 1402,
       some 1402, some 1402, some 1402, some 1402, some 1402, some 1402,
       some 1402, some 1402]
  highTile :
    (pvSourceRegs.filter (fun r => 30 ≤ r)).all
        (fun r => lastTransitionWriteOf r = some 1402) = true

set_option maxRecDepth 1000000 in
theorem fmha_pv_provenance_summary : FmhaPvProvenanceSummary :=
  { sourceCount := pvSourceRegs_length
    covered := pvSource_covered
    lastWriters := pvSource_lastWriters
    highTile := pvSource_highTile }

/-- The PV rescale table. -/
structure FmhaPvRescaleSummary where
  count : pvRescaleMuls.length = 96
  range : (pvRescaleMuls.all fun t => 106 ≤ t.2.1 && t.2.1 ≤ 201) = true
  nodup : (pvRescaleMuls.map fun t => t.2.1).Nodup = true
  elem : (pvRescaleMuls.all fun t => t.2.2 = (t.2.1 + 6) % 16) = true
  total : pvMulForms.length = pvRescaleMuls.length

set_option maxRecDepth 1000000 in
theorem fmha_pv_rescale_summary : FmhaPvRescaleSummary :=
  { count := pvRescaleMuls_length
    range := pvRescaleMuls_range
    nodup := pvRescaleMuls_nodup
    elem := pvRescaleMuls_elem
    total := pvRescale_all }

/-- The PV rescale run. -/
structure FmhaPvRescaleRunSummary where
  runValue : ∀ (st : TlaState),
    ∃ st', runLseOps st pvRescaleOps = some st' ∧
      (∀ t ∈ pvRescaleMuls, ∀ k < 16,
        st'.regs t.2.1 k = fp32Mul (st.regs t.2.1 k) (st.regs 7 t.2.2)) ∧
      (∀ r, r < 106 ∨ 201 < r → ∀ k, st'.regs r k = st.regs r k)

theorem fmha_pv_rescale_run_summary : FmhaPvRescaleRunSummary :=
  { runValue := pvRescaleRun }

/-- Per-register coverage of the PV rescales. -/
structure FmhaPvRescaleCoverSummary where
  cover :
    (List.range 96).all (fun i =>
      (pvRescaleMuls.map (fun t => t.2.1)).contains (106 + i)) = true
  reg : ∀ (st : TlaState) (r : Nat), 106 ≤ r → r ≤ 201 → ∀ k < 16,
    ∃ st', runLseOps st pvRescaleOps = some st' ∧
      st'.regs r k = fp32Mul (st.regs r k) (st.regs 7 ((r + 6) % 16))
  low : ∀ (st : TlaState) (r : Nat), r < 106 → ∀ k,
    ∃ st', runLseOps st pvRescaleOps = some st' ∧ st'.regs r k = st.regs r k

set_option maxRecDepth 1000000 in
theorem fmha_pv_rescale_cover_summary : FmhaPvRescaleCoverSummary :=
  { cover := pvRescaleMuls_cover
    reg := pvRescale_reg
    low := pvRescale_reg_low }

/-- The block-106 PV schedule instance. -/
structure FmhaPvBlock106Summary where
  recorded :
    (1502, 106, 0) ∈ pvRescaleMuls ∧
      ⟨106, some 106, 46, 26⟩ ∈ pvDpas ∧
        ⟨106, some 106, 30, 18⟩ ∈ pvDpas
  spec : ∀ (st : TlaState) (m n : Nat) (sr d1 d2 um0 ua0 um1 ua1 : Rat),
    specSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1) =
      [(sr, d1), (1, d2)]
  budget : ∀ (st : TlaState) (m n : Nat)
    (sr d1 d2 um0 ua0 um1 ua1 : Rat),
    errSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1) =
      [(sr.abs, um0 + ua0), (1, um1 + ua1)]
  bound : ∀ (val : Word → Rat) (st : TlaState) (m n : Nat) (x0 : Word)
    (init e0 : Rat) (sr d1 d2 um0 ua0 um1 ua1 : Rat),
    (val x0 - init).abs ≤ e0 → 0 ≤ e0 →
    (∀ w ∈ pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1,
      ∀ x : Word,
        (val (scMul x w.s) - val x * w.st.sr).abs ≤ w.st.um ∧
        (val (scAdd (scMul x w.s) w.d) -
          (val (scMul x w.s) + w.st.dr)).abs ≤ w.st.ua) →
    (val (runSteps x0 (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1)) -
        scaledAcc init
          (specSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1))).abs ≤
      e0 * (sr.abs * 1) + ((um0 + ua0) * 1 + (um1 + ua1))

set_option maxRecDepth 1000000 in
theorem fmha_pv_block106_summary : FmhaPvBlock106Summary :=
  { recorded := pvBlock106_recorded
    spec := pvBlock106_spec
    budget := pvBlock106_err
    bound := pvBlock106_bound }

/-- The exp block's operand index. -/
structure FmhaExpBlockSummary where
  count : expForms.length = 33
  pWindowCount : expPWindow.length = 11
  value : ∀ (model : MufuModel) (rf : RegFile) (e : Nat × Nat × Nat),
    e ∈ expForms → ∀ l < 16,
      pExpStep model rf e.2.1 e.2.2 (e.2.1 + l / 8) (l % 8) =
        model.expFun (rf (e.2.2 + l / 8) (l % 8))

theorem fmha_exp_block_summary : FmhaExpBlockSummary :=
  { count := expForms_length
    pWindowCount := expPWindow_length
    value := expForms_value }

/-- The half-up add block's table and laws. -/
structure FmhaHalfUpBlockSummary where
  count : halfUpForms.length = 32
  nodup : (halfUpForms.map (fun t => t.2.1)).Nodup = true
  edges :
    halfUpEdges =
      [(1336, 1341), (1339, 1344), (1341, 1345), (1344, 1349),
       (1345, 1350), (1348, 1352), (1349, 1353), (1350, 1379),
       (1352, 1358), (1353, 1359), (1355, 1360), (1356, 1356),
       (1359, 1376), (1360, 1363), (1362, 1370), (1373, 1382),
       (1374, 1374), (1378, 1378), (1380, 1387), (1382, 1388),
       (1383, 1383), (1384, 1384), (1386, 1386)]
  value : ∀ (st : TlaState) (e : Nat × Nat × Nat),
    e ∈ halfUpForms → ∀ lane < 16,
      (tlaAluStateStep? st (add8000Instr e.2.1 e.2.2)).map
          (fun s' => s'.regs e.2.1 lane) =
        some (st.regs e.2.2 lane + 0x8000)
  high : ∀ (st : TlaState) (e : Nat × Nat × Nat),
    e ∈ halfUpForms → ∀ lane < 16,
      (tlaAluStateStep? st (add8000Instr e.2.1 e.2.2)).map
          (fun s' => (((s'.regs e.2.1 lane : Word) >>> 16)).truncate 16) =
        some (bf16RoundHalfUp (st.regs e.2.2 lane))

set_option maxRecDepth 1000000 in
theorem fmha_half_up_block_summary : FmhaHalfUpBlockSummary :=
  { count := halfUpForms_length
    nodup := halfUpForms_nodup
    edges := halfUpEdges_eq
    value := halfUpForms_value
    high := halfUpForms_high }

/-- The masked-score select block. -/
structure FmhaSelBlockSummary where
  count : selForms.length = 63
  pWindowCount : selPWindow.length = 15
  exec : (selInstrs.all fun p => p.2.exec = ⟨16, 0, true⟩) = true
  value : ∀ (st : TlaState) (e : Nat × TlaSel), e ∈ selInstrs →
    ∀ (d : Nat), e.2.dst = .r ⟨d, 0, 0, 1, 1, 1⟩ → ∀ k < 16,
      (TlaSel.step st e.2).regs d k = e.2.value st k

theorem fmha_sel_block_summary : FmhaSelBlockSummary :=
  { count := selForms_length
    pWindowCount := selPWindow_length
    exec := selInstrs_exec
    value := selForms_value }

/-- The P value chain. -/
structure FmhaPChainSummary where
  chain : ∀ (model : MufuModel) (rf : RegFile) (ed es ad md : Nat),
    ∀ l < 16,
      gWordAt (pMoveReg (pAddStep (pExpStep model rf ed es) ad ed) ⟨md, ad⟩)
          (md * 16 + l) =
        (bf16RoundHalfUp (model.expFun (rf (es + l / 8) (l % 8)))).zeroExtend 32
  p14 : ∀ (model : MufuModel) (rf : RegFile), ∀ l < 16,
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 29 41) 30 29) ⟨14, 30⟩)
        (14 * 16 + l) =
      (bf16RoundHalfUp (model.expFun (rf (41 + l / 8) (l % 8)))).zeroExtend 32
  recorded :
    (1318, 29, 41) ∈ expForms ∧ (1388, 30, 29) ∈ halfUpForms ∧
      (prefillPWordMoveList.map (fun m => (m.dst, m.src))).contains (14, 30) = true ∧
        prefillPWordMovePcs.contains 1394 = true

set_option maxRecDepth 1000000 in
theorem fmha_p_chain_summary : FmhaPChainSummary :=
  { chain := pMove_add_exp_bf16
    p14 := p14_value
    recorded := p14_recorded }

/-- The sixteen recorded P chains. -/
structure FmhaPChainsSummary where
  count : pChains.length = 16
  moveCount : moveForms.length = 16
  chains :
    pChains =
      [(1278, 1374, 1391, 29), (1280, 1383, 1392, 26), (1292, 1349, 1395, 18),
       (1296, 1346, 1364, 24), (1302, 1338, 1361, 28), (1305, 1384, 1396, 19),
       (1307, 1387, 1393, 27), (1308, 1379, 1390, 25), (1312, 1356, 1365, 20),
       (1314, 1341, 1397, 22), (1318, 1388, 1394, 14), (1323, 1376, 1389, 21),
       (1327, 1386, 1398, 23), (1329, 1358, 1399, 15), (1332, 1363, 1366, 16),
       (1375, 1378, 1381, 17)]
  ordered : (pChains.all fun c => c.1 < c.2.1 && c.2.1 < c.2.2.1) = true
  cover :
    (List.range 16).all (fun i =>
      (pChains.map (fun c => c.2.2.2)).contains (14 + i)) = true

theorem fmha_p_chains_summary : FmhaPChainsSummary :=
  { count := pChains_length
    moveCount := moveForms_length
    chains := pChains_eq
    ordered := pChains_ordered
    cover := pChains_cover }

/-- The P chains with their registers. -/
structure FmhaPChainsFullSummary where
  count : pChainsFull.length = 16
  ordered : (pChainsFull.all fun c => c.expPc < c.addPc && c.addPc < c.movePc) = true
  cover :
    (List.range 16).all (fun i =>
      (pChainsFull.map (fun c => c.moveDst)).contains (14 + i)) = true
  value : ∀ (model : MufuModel) (rf : RegFile) (c : PFullChain),
    c ∈ pChainsFull → ∀ l < 16,
      flatView (pAddStep (pExpStep model rf c.expDst c.expSrc) c.addDst c.expDst)
          c.addDst l >>> 16 =
        (bf16RoundHalfUp (model.expFun (rf (c.expSrc + l / 8) (l % 8)))).zeroExtend 32

set_option maxRecDepth 1000000 in
theorem fmha_p_chains_full_summary : FmhaPChainsFullSummary :=
  { count := pChainsFull_length
    ordered := pChainsFull_ordered
    cover := pChainsFull_cover
    value := pChainsFull_value }

/-- The window views of the 16-lane encodings. -/
structure FmhaLayoutSummary where
  expLane : ∀ (model : MufuModel) (rf : RegFile) (d s k : Nat), k < 16 →
    flatLane (pExpStep model rf d s) d k = model.expFun (flatLane rf s k)
  addLane : ∀ (rf : RegFile) (d s k : Nat), k < 16 →
    flatLane (pAddStep rf d s) d k = flatLane rf s k + 0x8000
  expFrame : ∀ (model : MufuModel) (rf : RegFile) (d s r e : Nat),
    r < d ∨ d + 2 ≤ r → pExpStep model rf d s r e = rf r e
  addFrame : ∀ (rf : RegFile) (d s r e : Nat),
    r < d ∨ d + 2 ≤ r → pAddStep rf d s r e = rf r e

theorem fmha_layout_summary : FmhaLayoutSummary :=
  { expLane := pExpStep_flatLane
    addLane := pAddStep_flatLane
    expFrame := pExpStep_frame
    addFrame := pAddStep_frame }

/-- The split convention on the first epilogue window. -/
structure FmhaLayoutWindowSummary where
  low : ∀ (rf : RegFile) (d s j e : Nat), e < 8 →
    splitMul rf d s j d e = fp32Mul (rf s e) (rf 4 j)
  high : ∀ (rf : RegFile) (d s j e : Nat), e < 8 →
    splitMul rf d s j (d + 1) e = fp32Mul (rf (s + 1) e) (rf 4 j)
  frame : ∀ (rf : RegFile) (d s j r e : Nat),
    r < d ∨ d + 2 ≤ r → splitMul rf d s j r e = rf r e
  runFrame : ∀ (rf : RegFile) (ops : List (Nat × Nat × Nat)) (r e : Nat),
    (∀ t ∈ ops, r < t.1 ∨ t.1 + 2 ≤ r) → runSplitMuls rf ops r e = rf r e
  stored : ∀ (rf : RegFile) (e : Nat), e < 8 →
    runSplitMuls rf windowMulOps 218 e = fp32Mul (rf 74 e) (rf 4 0) ∧
      runSplitMuls rf windowMulOps 219 e = fp32Mul (rf 75 e) (rf 4 1) ∧
      runSplitMuls rf windowMulOps 220 e = fp32Mul (rf 76 e) (rf 4 2) ∧
      runSplitMuls rf windowMulOps 221 e = fp32Mul (rf 77 e) (rf 4 3) ∧
      runSplitMuls rf windowMulOps 222 e = fp32Mul (rf 78 e) (rf 4 4) ∧
      runSplitMuls rf windowMulOps 223 e = fp32Mul (rf 79 e) (rf 4 5) ∧
      runSplitMuls rf windowMulOps 224 e = fp32Mul (rf 80 e) (rf 4 6) ∧
      runSplitMuls rf windowMulOps 225 e = fp32Mul (rf 81 e) (rf 4 7)

theorem fmha_layout_window_summary : FmhaLayoutWindowSummary :=
  { low := splitMul_low
    high := splitMul_high
    frame := splitMul_frame
    runFrame := runSplitMuls_frame
    stored := firstWindow_split }

/-- The split convention on every epilogue window. -/
structure FmhaLayoutWindowsSummary where
  run : ∀ (rf : RegFile) (d s : Nat), s + 8 ≤ d → 4 < d →
    ∀ (k e : Nat), k < 8 → e < 8 →
      runSplitMuls rf (windowOps d s) (d + k) e = fp32Mul (rf (s + k) e) (rf 4 k)
  first : ∀ (rf : RegFile) (e : Nat), e < 8 → ∀ (j : Nat), j < 8 →
    runSplitMuls rf windowMulOps (218 + j) e = fp32Mul (rf (74 + j) e) (rf 4 j)

theorem fmha_layout_windows_summary : FmhaLayoutWindowsSummary :=
  { run := window_run
    first := firstWindow_split_via_general }

/-- The flat end of the layout bridge. -/
structure FmhaLayoutFlatSummary where
  low : ∀ (rf : RegFile) (d s j k : Nat), k < 8 →
    writeTlaMasked rf ⟨d, 0, 0, 1, 1, 1⟩ ⟨16, 0, true⟩
        (fun i => fp32Mul (rf s i) (rf 4 j)) d k =
      splitMul rf d s j d k

theorem fmha_layout_flat_summary : FmhaLayoutFlatSummary :=
  { low := flat_split_low }

/-- The PV slabs survive the interleaved rescales. -/
structure FmhaScaledPvSummary where
  slabFrame : ∀ (st st' : TlaState),
    (∀ r, r < 106 → ∀ k, st'.regs r k = st.regs r k) →
    ∀ (d : FmhaDpas), d ∈ pvDpas → ∀ m n, m < 8 → n < 8 →
      fmhaBf16Slab st'.regs d m n = fmhaBf16Slab st.regs d m n
  slabSum : ∀ (st : TlaState) (a : Nat) (m n : Nat), m < 8 → n < 8 →
    ∃ st', runLseOps st pvRescaleOps = some st' ∧
      ((pvDpas.filter (fun d => decide (d.acc0 = a))).map
          (fun d => fmhaBf16Slab st'.regs d m n)).sum =
        ((pvDpas.filter (fun d => decide (d.acc0 = a))).map
          (fun d => fmhaBf16Slab st.regs d m n)).sum

set_option maxRecDepth 1000000 in
theorem fmha_scaled_pv_summary : FmhaScaledPvSummary :=
  { slabFrame := fun st st' hframe => pvSlab_of_frame hframe
    slabSum := pvRescaleSlabSum }

/-- The per-block slab structure. -/
structure FmhaBlockSumsSummary where
  pvTwo : ∀ (a : Nat), a ∈ pvBlocks →
    (pvDpas.filter (fun d => decide (d.acc0 = a))).length = 2
  qkEight : ∀ (a : Nat), a ∈ qkBlocks →
    (qkDpas.filter (fun d => decide (d.acc0 = a))).length = 8
  pvSlabs : ∀ (rf : RegFile) (a : Nat), a ∈ pvBlocks → ∀ m n, m < 8 → n < 8 →
    ∃ s1 s2 : Word,
      readTileC (runFmhaDpas rf pvDpas) a m n =
        readTileC rf a m n + (s1 + s2)

set_option maxRecDepth 1000000 in
theorem fmha_block_sums_summary : FmhaBlockSumsSummary :=
  { pvTwo := pvBlocks_two
    qkEight := qkBlocks_eight
    pvSlabs := pvPhase_two_slabs }

/-- The per-block atom program counters. -/
structure FmhaBlockPcsSummary where
  pvPcs : pvDpasPcs = pvInterleavePcs
  pvAtoms :
    pvBlockAtomPcs =
      [[1459, 1470], [1460, 1471], [1457, 1469], [1456, 1468],
       [1579, 1585], [1580, 1586], [1582, 1588], [1581, 1587],
       [1619, 1629], [1620, 1630], [1622, 1632], [1621, 1631],
       [1646, 1651], [1647, 1652], [1649, 1654], [1648, 1653]]
  pvTwo : (pvBlockAtomPcs.all fun l => l.length == 2) = true
  qkAtoms :
    qkBlockAtomPcs =
      [[1008, 1021, 1068, 1076, 1116, 1124, 1159, 1162],
       [1007, 1020, 1067, 1075, 1115, 1123, 1158, 1161],
       [995, 1015, 1057, 1063, 1105, 1111, 1149, 1157],
       [1006, 1014, 1056, 1062, 1104, 1110, 1148, 1156]]
  qkEight : (qkBlockAtomPcs.all fun l => l.length == 8) = true
  qkSlabs : ∀ (rf : RegFile) (a : Nat), a ∈ qkBlocks → ∀ m n, m < 8 → n < 8 →
    ∃ l : List Word, l.length = 8 ∧
      readTileC (runFmhaDpas rf qkDpas) a m n = readTileC rf a m n + l.sum

set_option maxRecDepth 1000000 in
theorem fmha_block_pcs_summary : FmhaBlockPcsSummary :=
  { pvPcs := pvDpasPcs_eq_interleave
    pvAtoms := pvBlockAtomPcs_eq
    pvTwo := pvBlockAtomPcs_two
    qkAtoms := qkBlockAtomPcs_eq
    qkEight := qkBlockAtomPcs_eight
    qkSlabs := qkPhase_eight_slabs }

/-- The flat view of the split encoding. -/
structure FmhaLayoutViewSummary where
  lane : ∀ (rf : RegFile) (d k : Nat), k < 16 →
    flatView rf d k = rf (d + k / 8) (k % 8)
  expStep : ∀ (model : MufuModel) (rf : RegFile) (d s k : Nat), k < 16 →
    flatView (pExpStep model rf d s) d k = model.expFun (flatView rf s k)
  addStep : ∀ (rf : RegFile) (d s k : Nat), k < 16 →
    flatView (pAddStep rf d s) d k = flatView rf s k + 0x8000
  mulStep : ∀ (rf : RegFile) (d s j k : Nat), k < 16 →
    flatView (splitMul rf d s j) d k = fp32Mul (flatView rf s k) (rf 4 j)
  agree : ∀ (rf : RegFile) (d s j k : Nat), k < 16 →
    flatView (splitMul rf d s j) d k =
      writeTlaMasked (flatView rf) ⟨d, 0, 0, 1, 1, 1⟩ ⟨16, 0, true⟩
        (fun i => fp32Mul (flatView rf s i) (rf 4 j)) d k

set_option maxRecDepth 1000000 in
theorem fmha_layout_view_summary : FmhaLayoutViewSummary :=
  { lane := flatView_lane
    expStep := pExpStep_flatView
    addStep := pAddStep_flatView
    mulStep := splitMul_flatView
    agree := split_flat_agree }

/-- The P chain in the flat view. -/
structure FmhaPChainViewSummary where
  moveWord : ∀ (X : RegFile) (m : PWordMove) (l : Nat), l < 16 →
    gWordAt (pMoveReg X m) (m.dst * 16 + l) = flatView X m.src l >>> 16
  chain : ∀ (model : MufuModel) (rf : RegFile) (ed es ad md : Nat), ∀ l < 16,
    flatView (pAddStep (pExpStep model rf ed es) ad ed) ad l >>> 16 =
      (bf16RoundHalfUp (model.expFun (rf (es + l / 8) (l % 8)))).zeroExtend 32

set_option maxRecDepth 1000000 in
theorem fmha_p_chain_view_summary : FmhaPChainViewSummary :=
  { moveWord := gWordAt_pMoveReg_flatView
    chain := pChain_flatView }

/-- The V-tile reload bridges. -/
structure FmhaVReloadSummary where
  load1545 : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨30, 16⟩ load1545 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1545.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1545.exec.elementActive (bLane n k) = true),
    bf16ReadB (flat p.1.regs) 30 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k)))
  load1606 : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨30, 16⟩ load1606 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1606.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1606.exec.elementActive (bLane n k) = true),
    bf16ReadB (flat p.1.regs) 30 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k)))
  load1609 : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨46, 16⟩ load1609 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1609.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1609.exec.elementActive (bLane n k) = true),
    bf16ReadB (flat p.1.regs) 46 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k)))
  load1624 : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨46, 16⟩ load1624 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1624.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1624.exec.elementActive (bLane n k) = true),
    bf16ReadB (flat p.1.regs) 46 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k)))
  load1636 : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨30, 16⟩ load1636 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1636.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1636.exec.elementActive (bLane n k) = true),
    bf16ReadB (flat p.1.regs) 30 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k)))

set_option maxRecDepth 1000000 in
theorem fmha_v_reload_summary : FmhaVReloadSummary :=
  { load1545 := load1545_feeds_bf16B,
    load1606 := load1606_feeds_bf16B,
    load1609 := load1609_feeds_bf16B,
    load1624 := load1624_feeds_bf16B,
    load1636 := load1636_feeds_bf16B }

/-- Count-generic load windows and the QK reload instances. -/
structure FmhaLoadWindowGenSummary where
  aWindow : ∀ (rf : RegFile) (e : Exec) (f : Nat → Word) (base c m k : Nat),
    m < 8 → k < c → e.elementActive (aLane m k) = true →
      readTileA (writeWindow rf ⟨base, c⟩ e f) base m k = f (aLane m k)
  bWindow : ∀ (rf : RegFile) (e : Exec) (f : Nat → Word) (base c k n : Nat),
    n < 8 → k < 16 → n + k / 8 < c → e.elementActive (bLane n k) = true →
      readTileB (flat (writeWindow rf ⟨base, c⟩ e f)) base 0 k n = f (bLane n k)
  qk1024 : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem), tlaBlock2dLoadW? st mem bti ⟨10, 8⟩ qkLoad1024 = some p →
    ∀ (a : TlaAddr), parseTlaAddr qkLoad1024.addr = some a →
    ∀ (k n : Nat), k < 16 → n < 8 → n + k / 8 < 8 →
      qkLoad1024.exec.elementActive (bLane n k) = true →
      bf16ReadB (flat p.1.regs) 10 k n =
        bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k)))
  qk1010 : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem), tlaBlock2dLoadW? st mem bti ⟨22, 4⟩ qkLoad1010 = some p →
    ∀ (a : TlaAddr), parseTlaAddr qkLoad1010.addr = some a →
    ∀ (m k : Nat), m < 8 → k < 4 →
      qkLoad1010.exec.elementActive (aLane m k) = true →
      readTileA p.1.regs 22 m k = mem.loadTile (a.effAddr st bti) (aLane m k)

set_option maxRecDepth 1000000 in
theorem fmha_load_window_gen_summary : FmhaLoadWindowGenSummary :=
  { aWindow := readTileA_window_c
    bWindow := readTileB_window_c
    qk1024 := qkLoad1024_feeds_bf16B
    qk1010 := qkLoad1010_feeds_readTileA }

/-- The QK^T A-window tiling. -/
structure FmhaQkTileSummary where
  frame : ∀ (rf : RegFile) (base c : Nat) (e : Exec) (f : Nat → Word)
    (r j : Nat), r < base ∨ base + c ≤ r →
      writeWindow rf ⟨base, c⟩ e f r j = rf r j
  step : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (w : TlaWindow) (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr),
    tlaBlock2dLoadW? st mem bti w b = some p → parseTlaAddr b.addr = some a →
      p.1.regs = writeWindow st.regs w b.exec
        (fun l => mem.loadTile (a.effAddr st bti) l)
  tiled1 : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 p3 p4 : TlaState × TlaMem) (a1 a2 a3 a4 : TlaAddr),
    tlaBlock2dLoadW? st mem bti ⟨10, 4⟩ load1011 = some p1 →
    parseTlaAddr load1011.addr = some a1 →
    tlaBlock2dLoadW? p1.1 mem bti ⟨14, 4⟩ load1012 = some p2 →
    parseTlaAddr load1012.addr = some a2 →
    tlaBlock2dLoadW? p2.1 mem bti ⟨18, 4⟩ load1023 = some p3 →
    parseTlaAddr load1023.addr = some a3 →
    tlaBlock2dLoadW? p3.1 mem bti ⟨22, 4⟩ load1010 = some p4 →
    parseTlaAddr load1010.addr = some a4 →
    ∀ (m k : Nat), m < 8 → 4 ≤ k → k < 8 →
      readTileA p4.1.regs 10 m k = mem.loadTile (a2.effAddr p1.1 bti) (aLane m (k - 4))

set_option maxRecDepth 1000000 in
theorem fmha_qk_tile_summary : FmhaQkTileSummary :=
  { frame := writeWindow_out_n
    step := loadStep_regs
    tiled1 := qkA10_tiled_1 }

/-- The QK^T B-window tiling. -/
structure FmhaQkB10TileSummary where
  low : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 : TlaState × TlaMem) (a1 a2 : TlaAddr),
    tlaBlock2dLoadW? st mem bti ⟨18, 4⟩ load1023 = some p1 →
    parseTlaAddr load1023.addr = some a1 →
    tlaBlock2dLoadW? p1.1 mem bti ⟨10, 8⟩ qkLoad1024 = some p2 →
    parseTlaAddr qkLoad1024.addr = some a2 →
    ∀ (k n : Nat), k < 16 → n < 8 → n + k / 8 < 8 →
      readTileB (flat p2.1.regs) 10 0 k n =
        mem.loadTile (a2.effAddr p1.1 bti) (bLane n k)
  high : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 : TlaState × TlaMem) (a1 a2 : TlaAddr),
    tlaBlock2dLoadW? st mem bti ⟨18, 4⟩ load1023 = some p1 →
    parseTlaAddr load1023.addr = some a1 →
    tlaBlock2dLoadW? p1.1 mem bti ⟨10, 8⟩ qkLoad1024 = some p2 →
    parseTlaAddr qkLoad1024.addr = some a2 →
    ∀ (k n : Nat), k < 16 → n < 8 → n + k / 8 = 8 →
      readTileB (flat p2.1.regs) 10 0 k n =
        mem.loadTile (a1.effAddr st bti) (k % 8)

set_option maxRecDepth 1000000 in
theorem fmha_qk_b10_tile_summary : FmhaQkB10TileSummary :=
  { low := qkB10_tiled_low
    high := qkB10_tiled_high }

/-- The base-22 B tile and the base-30 coverage gap. -/
structure FmhaQkB22TileSummary where
  low : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 : TlaState × TlaMem) (a1 a2 : TlaAddr),
    tlaBlock2dLoadW? st mem bti ⟨30, 8⟩ load1026 = some p1 →
    parseTlaAddr load1026.addr = some a1 →
    tlaBlock2dLoadW? p1.1 mem bti ⟨22, 8⟩ load1027 = some p2 →
    parseTlaAddr load1027.addr = some a2 →
    ∀ (k n : Nat), k < 16 → n < 8 → n + k / 8 < 8 →
      readTileB (flat p2.1.regs) 22 0 k n =
        mem.loadTile (a2.effAddr p1.1 bti) (bLane n k)
  high : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 : TlaState × TlaMem) (a1 a2 : TlaAddr),
    tlaBlock2dLoadW? st mem bti ⟨30, 8⟩ load1026 = some p1 →
    parseTlaAddr load1026.addr = some a1 →
    tlaBlock2dLoadW? p1.1 mem bti ⟨22, 8⟩ load1027 = some p2 →
    parseTlaAddr load1027.addr = some a2 →
    ∀ (k n : Nat), k < 16 → n < 8 → n + k / 8 = 8 →
      readTileB (flat p2.1.regs) 22 0 k n =
        mem.loadTile (a1.effAddr st bti) (k % 8)
  gap : (qkLoadWindows.all fun w => !(w.1 ≤ 38 ∧ 38 < w.1 + w.2)) = true

set_option maxRecDepth 1000000 in
theorem fmha_qk_b22_tile_summary : FmhaQkB22TileSummary :=
  { low := qkB22_tiled_low
    high := qkB22_tiled_high
    gap := qkNoCover38 }

/-- The base-30 B tile for the eight-deep read. -/
structure FmhaQkB30TileSummary where
  lowLane : ∀ (k n : Nat), k < 8 → n < 8 → n + k / 8 < 8
  tiled : ∀ (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr),
    tlaBlock2dLoadW? st mem bti ⟨30, 8⟩ load1026 = some p →
    parseTlaAddr load1026.addr = some a →
    ∀ (k n : Nat), k < 8 → n < 8 →
      readTileB (flat p.1.regs) 30 0 k n =
        mem.loadTile (a.effAddr st bti) (bLane n k)

set_option maxRecDepth 1000000 in
theorem fmha_qk_b30_tile_summary : FmhaQkB30TileSummary :=
  { lowLane := qkB30_low_lane
    tiled := qkB30_tiled_8 }

/-- The scaled-accumulation closed form. -/
structure ScAccSummary where
  closed : ∀ (init : Rat) (steps : List (Rat × Rat)),
    scaledAcc init steps = init * prodScales steps + scaledTerms steps
  append : ∀ (init : Rat) (a b : List (Rat × Rat)),
    scaledAcc init (a ++ b) = scaledAcc (scaledAcc init a) b
  prodAppend : ∀ (a b : List (Rat × Rat)),
    prodScales (a ++ b) = prodScales a * prodScales b
  termsAppend : ∀ (a b : List (Rat × Rat)),
    scaledTerms (a ++ b) = scaledTerms a * prodScales b + scaledTerms b

theorem sc_acc_summary : ScAccSummary :=
  { closed := scaledAcc_closed
    append := scaledAcc_append
    prodAppend := prodScales_append
    termsAppend := scaledTerms_append }

/-- The error-bounded rolling accumulator. -/
structure ScAccErrorSummary where
  bridgeMul : ∀ (x s : Word), scMul x s = fp32Mul x s
  bridgeAdd : ∀ (x d : Word), scAdd x d = f32AddNormal x d
  step : ∀ (val : Word → Rat) (x s d : Word) (st : ScStep) (a e : Rat),
    (val x - a).abs ≤ e →
    (val (scMul x s) - val x * st.sr).abs ≤ st.um →
    (val (scAdd (scMul x s) d) -
      (val (scMul x s) + st.dr)).abs ≤ st.ua →
    (val (scAdd (scMul x s) d) - (a * st.sr + st.dr)).abs ≤
      e * st.sr.abs + stepBudget st
  closed : ∀ (val : Word → Rat) (x0 : Word) (init e0 : Rat),
    (val x0 - init).abs ≤ e0 → 0 ≤ e0 →
    ∀ (steps : List WStep),
      (∀ w ∈ steps, ∀ x : Word,
        (val (scMul x w.s) - val x * w.st.sr).abs ≤ w.st.um ∧
        (val (scAdd (scMul x w.s) w.d) -
          (val (scMul x w.s) + w.st.dr)).abs ≤ w.st.ua) →
      (val (runSteps x0 steps) - scaledAcc init (specSteps steps)).abs ≤
        e0 * prodScales (errSteps steps) + scaledTerms (errSteps steps)

set_option maxRecDepth 1000000 in
theorem sc_acc_error_summary : ScAccErrorSummary :=
  { bridgeMul := scMul_eq
    bridgeAdd := scAdd_eq
    step := step_error
    closed := runSteps_error_closed }

/-- The completed FP32 multiply phase. -/
structure Fp32ModelSummary where
  decode : Fp32DecodeSummary
  mulBase : Fp32MulBaseSummary
  mulRound : Fp32MulRoundSummary
  encode : Fp32EncodeSummary
  mulResult : Fp32MulResultSummary
  mul : Fp32MulSummary
  value : Fp32ValueSummary
  valueAlg : Fp32ValueAlgSummary
  valueError : Fp32ValueErrorSummary
  signedValue : Fp32SignedValueSummary
  aluModel : Fp32AluModelSummary
  add : Fp32AddSummary
  fma : Fp32FmaSummary
  aluConcrete : Fp32AluConcreteSummary
  sumFloat : FmhaSumFloatSummary
  normAllFloat : FmhaNormAllFloatSummary
  lseLog : Fp32LseLogSummary
  lseStore : Fp32LseStoreSummary
  lseHorner : Fp32LseHornerSummary
  lseHornerErr : Fp32LseHornerErrSummary
  lseLogPath : Fp32LseLogPathSummary
  lseControl : Fp32LseControlSummary
  lseSelect : Fp32LseSelectChainSummary
  lseChain : Fp32LseChainSummary
  lseOutput : Fp32LseOutputSummary
  lseFullChain : Fp32LseFullChainSummary
  lseInvBranch : Fp32LseInvBranchSummary
  lseRunCompose : Fp32LseRunComposeSummary
  lseFullRun : Fp32LseFullRunSummary
  lseFullRunChain : Fp32LseFullRunChainSummary
  oStoreWindow : Fp32OStoreWindowSummary
  oStoreCoverage : Fp32OStoreCoverageSummary
  oStoreCoverageAll : Fp32OStoreCoverageAllSummary
  oStoreNormAllValue : Fp32OStoreNormAllValueSummary
  oStoreNormOrder : Fp32OStoreNormOrderSummary
  oStoreNormOps : Fp32OStoreNormOpsSummary
  oStoreFirstWindow : Fp32OStoreFirstWindowSummary
  oStoreSecondWindow : Fp32OStoreSecondWindowSummary
  remainingWindows : FmhaRemainingWindowsSummary
  normAllRun : FmhaNormAllRunSummary
  epilogueStore : FmhaEpilogueStoreSummary
  oStorePcs : FmhaOStorePcsSummary
  epilogueCensus : FmhaEpilogueCensusSummary
  mulClass : Fp32MulClassSummary
  epilogueFrames : FmhaEpilogueFramesSummary
  epilogueStep : FmhaEpilogueStepSummary
  epilogueRun : FmhaEpilogueRunSummary
  epilogueMulRun : FmhaEpilogueMulRunSummary
  epilogueSafe : FmhaEpilogueSafeSummary
  epilogueProtected : FmhaEpilogueProtectedSummary
  epilogueStoreAsm : FmhaEpilogueStoreAsmSummary
  epilogueWindowRun : FmhaEpilogueWindowRunSummary
  epilogueOrderStore : FmhaEpilogueOrderStoreSummary
  epilogueOrderAll : FmhaEpilogueOrderAllSummary
  epilogueFullRange : FmhaEpilogueFullRangeSummary
  mulClassFlag : Fp32MulClassFlagSummary
  mulOverflow : Fp32MulOverflowSummary
  epilogueStateOnly : FmhaEpilogueStateOnlySummary
  epilogueStateCongr : FmhaEpilogueStateCongrSummary
  epilogueErase : FmhaEpilogueEraseSummary
  epiloguePieces : FmhaEpiloguePiecesSummary
  epilogueInsert : FmhaEpilogueInsertSummary
  epilogueTruePrefix : FmhaEpilogueTruePrefixSummary
  aluTotal : TlaAluTotalSummary
  aluStepTotal : TlaAluStepTotalSummary
  epilogueStepTotal : FmhaEpilogueStepTotalSummary
  epilogueRangeTotal : FmhaEpilogueRangeTotalSummary
  epilogueRunExists : FmhaEpilogueRunExistsSummary
  subnormal : Fp32SubnormalSummary
  subnormalRound : Fp32SubnormalRoundSummary
  subnormalBounds : Fp32SubnormalBoundsSummary
  subnormalHalf : Fp32SubnormalHalfSummary
  subnormalMul : Fp32SubnormalMulSummary
  subnormalValue : Fp32SubnormalValueSummary
  flush : Fp32FlushSummary
  subnormalFlag : Fp32SubnormalFlagSummary
  daz : Fp32DAZSummary
  subnormalFTZ : Fp32SubnormalFTZSummary
  sumError : Fp32SumErrorSummary
  dot : Fp32DotSummary
  classValue : Fp32ClassValueSummary
  pv : Fp32PVSummary
  ratAbs : RatAbsSummary
  softmax : Fp32SoftmaxSummary
  weightedSum : Fp32WeightedSumSummary
  scoreExp : Fp32ScoreExpSummary
  rowOutput : Fp32RowOutputSummary
  qkRow : Fp32QKRowSummary
  signedSum : Fp32SignedSumSummary
  pvTotal : Fp32PVTotalSummary
  pvRow : Fp32PVRowSummary
  subnormalMixed : Fp32SubnormalMixedSummary
  subnormalMixedValue : Fp32SubnormalMixedValueSummary
  subnormalMixedHalf : Fp32SubnormalMixedHalfSummary
  mulFlag : Fp32MulFlagSummary
  subnormalSub : Fp32SubnormalSubSummary
  subnormalSubValue : Fp32SubnormalSubValueSummary
  subnormalSubHalf : Fp32SubnormalSubHalfSummary
  epilogueGlue : Fp32EpilogueGlueSummary
  dpasPhase : Fp32DpasPhaseSummary
  dpasSum : Fp32DpasSumSummary
  dpasPhaseSum : Fp32DpasPhaseSumSummary
  expFootprint : Fp32ExpFootprintSummary
  epilogueFirstWindow : FmhaEpilogueFirstWindowErrorSummary
  epilogueSecondWindow : FmhaEpilogueSecondWindowErrorSummary
  epilogueRemainingWindows : FmhaEpilogueRemainingWindowErrorSummary
  normAllRunError : FmhaNormAllRunErrorSummary
  pvInterleave : FmhaPvInterleaveSummary
  qkInterleave : FmhaQkInterleaveSummary
  transition : FmhaTransitionSummary
  pvProvenance : FmhaPvProvenanceSummary
  pvRescale : FmhaPvRescaleSummary
  pvRescaleCover : FmhaPvRescaleCoverSummary
  pvBlock106 : FmhaPvBlock106Summary
  blockSums : FmhaBlockSumsSummary
  blockPcs : FmhaBlockPcsSummary
  pvRescaleRun : FmhaPvRescaleRunSummary
  expBlock : FmhaExpBlockSummary
  halfUpBlock : FmhaHalfUpBlockSummary
  selBlock : FmhaSelBlockSummary
  pChain : FmhaPChainSummary
  pChainView : FmhaPChainViewSummary
  pChains : FmhaPChainsSummary
  pChainsFull : FmhaPChainsFullSummary
  layout : FmhaLayoutSummary
  layoutWindow : FmhaLayoutWindowSummary
  layoutWindows : FmhaLayoutWindowsSummary
  layoutFlat : FmhaLayoutFlatSummary
  scaledPv : FmhaScaledPvSummary
  vReload : FmhaVReloadSummary
  loadWindowGen : FmhaLoadWindowGenSummary
  qkTile : FmhaQkTileSummary
  qkB10Tile : FmhaQkB10TileSummary
  qkB22Tile : FmhaQkB22TileSummary
  qkB30Tile : FmhaQkB30TileSummary
  layoutView : FmhaLayoutViewSummary
  scAcc : ScAccSummary
  scAccError : ScAccErrorSummary

theorem fp32_model_summary : Fp32ModelSummary :=
  { decode := fp32_decode_summary
    mulBase := fp32_mul_base_summary
    mulRound := fp32_mul_round_summary
    encode := fp32_encode_summary
    mulResult := fp32_mul_result_summary
    mul := fp32_mul_summary
    value := fp32_value_summary
    valueAlg := fp32_value_alg_summary
    valueError := fp32_value_error_summary
    signedValue := fp32_signed_value_summary
    aluModel := fp32_alu_model_summary
    add := fp32_add_summary
    fma := fp32_fma_summary
    aluConcrete := fp32_alu_concrete_summary
    sumFloat := fmha_sum_float_summary
    normAllFloat := fmha_norm_all_float_summary
    lseLog := fp32_lse_log_summary
    lseStore := fp32_lse_store_summary
    lseHorner := fp32_lse_horner_summary
    lseHornerErr := fp32_lse_horner_err_summary
    lseLogPath := fp32_lse_log_path_summary
    lseControl := fp32_lse_control_summary
    lseSelect := fp32_lse_select_chain_summary
    lseChain := fp32_lse_chain_summary
    lseOutput := fp32_lse_output_summary
    lseFullChain := fp32_lse_full_chain_summary
    lseInvBranch := fp32_lse_inv_branch_summary
    lseRunCompose := fp32_lse_run_compose_summary
    lseFullRun := fp32_lse_full_run_summary
    lseFullRunChain := fp32_lse_full_run_chain_summary
    oStoreWindow := fp32_o_store_window_summary
    oStoreCoverage := fp32_o_store_coverage_summary
    oStoreCoverageAll := fp32_o_store_coverage_all_summary
    oStoreNormAllValue := fp32_o_store_norm_all_value_summary
    oStoreNormOrder := fp32_o_store_norm_order_summary
    oStoreNormOps := fp32_o_store_norm_ops_summary
    oStoreFirstWindow := fp32_o_store_first_window_summary
    oStoreSecondWindow := fp32_o_store_second_window_summary
    remainingWindows := fmha_remaining_windows_summary
    normAllRun := fmha_norm_all_run_summary
    epilogueStore := fmha_epilogue_store_summary
    oStorePcs := fmha_o_store_pcs_summary
    epilogueCensus := fmha_epilogue_census_summary
    mulClass := fp32_mul_class_summary
    epilogueFrames := fmha_epilogue_frames_summary
    epilogueStep := fmha_epilogue_step_summary
    epilogueRun := fmha_epilogue_run_summary
    epilogueMulRun := fmha_epilogue_mul_run_summary
    epilogueSafe := fmha_epilogue_safe_summary
    epilogueProtected := fmha_epilogue_protected_summary
    epilogueStoreAsm := fmha_epilogue_store_asm_summary
    epilogueWindowRun := fmha_epilogue_window_run_summary
    epilogueOrderStore := fmha_epilogue_order_store_summary
    epilogueOrderAll := fmha_epilogue_order_all_summary
    epilogueFullRange := fmha_epilogue_full_range_summary
    mulClassFlag := fp32_mul_class_flag_summary
    mulOverflow := fp32_mul_overflow_summary
    epilogueStateOnly := fmha_epilogue_state_only_summary
    epilogueStateCongr := fmha_epilogue_state_congr_summary
    epilogueErase := fmha_epilogue_erase_summary
    epiloguePieces := fmha_epilogue_pieces_summary
    epilogueInsert := fmha_epilogue_insert_summary
    epilogueTruePrefix := fmha_epilogue_true_prefix_summary
    aluTotal := tla_alu_total_summary
    aluStepTotal := tla_alu_step_total_summary
    epilogueStepTotal := fmha_epilogue_step_total_summary
    epilogueRangeTotal := fmha_epilogue_range_total_summary
    epilogueRunExists := fmha_epilogue_run_exists_summary
    subnormal := fp32_subnormal_summary
    subnormalRound := fp32_subnormal_round_summary
    subnormalBounds := fp32_subnormal_bounds_summary
    subnormalHalf := fp32_subnormal_half_summary
    subnormalMul := fp32_subnormal_mul_summary
    subnormalValue := fp32_subnormal_value_summary
    flush := fp32_flush_summary
    subnormalFlag := fp32_subnormal_flag_summary
    daz := fp32_daz_summary
    subnormalFTZ := fp32_subnormal_ftz_summary
    sumError := fp32_sum_error_summary
    dot := fp32_dot_summary
    classValue := fp32_class_value_summary
    pv := fp32_pv_summary
    ratAbs := rat_abs_summary
    softmax := fp32_softmax_summary
    weightedSum := fp32_weighted_sum_summary
    scoreExp := fp32_score_exp_summary
    rowOutput := fp32_row_output_summary
    qkRow := fp32_qk_row_summary
    signedSum := fp32_signed_sum_summary
    pvTotal := fp32_pv_total_summary
    pvRow := fp32_pv_row_summary
    subnormalMixed := fp32_subnormal_mixed_summary
    subnormalMixedValue := fp32_subnormal_mixed_value_summary
    subnormalMixedHalf := fp32_subnormal_mixed_half_summary
    mulFlag := fp32_mul_flag_summary
    subnormalSub := fp32_subnormal_sub_summary
    subnormalSubValue := fp32_subnormal_sub_value_summary
    subnormalSubHalf := fp32_subnormal_sub_half_summary
    epilogueGlue := fp32_epilogue_glue_summary
    dpasPhase := fp32_dpas_phase_summary
    dpasSum := fp32_dpas_sum_summary
    dpasPhaseSum := fp32_dpas_phase_sum_summary
    expFootprint := fp32_exp_footprint_summary
    epilogueFirstWindow := fmha_epilogue_first_window_error_summary
    epilogueSecondWindow := fmha_epilogue_second_window_error_summary
    epilogueRemainingWindows := fmha_epilogue_remaining_window_error_summary
    normAllRunError := fmha_norm_all_run_error_summary
    pvInterleave := fmha_pv_interleave_summary
    qkInterleave := fmha_qk_interleave_summary
    transition := fmha_transition_summary
    pvProvenance := fmha_pv_provenance_summary
    pvRescale := fmha_pv_rescale_summary
    pvRescaleCover := fmha_pv_rescale_cover_summary
    pvBlock106 := fmha_pv_block106_summary
    blockSums := fmha_block_sums_summary
    blockPcs := fmha_block_pcs_summary
    pvRescaleRun := fmha_pv_rescale_run_summary
    expBlock := fmha_exp_block_summary
    halfUpBlock := fmha_half_up_block_summary
    selBlock := fmha_sel_block_summary
    pChain := fmha_p_chain_summary
    pChainView := fmha_p_chain_view_summary
    pChains := fmha_p_chains_summary
    pChainsFull := fmha_p_chains_full_summary
    layout := fmha_layout_summary
    layoutWindow := fmha_layout_window_summary
    layoutWindows := fmha_layout_windows_summary
    layoutFlat := fmha_layout_flat_summary
    scaledPv := fmha_scaled_pv_summary
    vReload := fmha_v_reload_summary
    loadWindowGen := fmha_load_window_gen_summary
    qkTile := fmha_qk_tile_summary
    qkB10Tile := fmha_qk_b10_tile_summary
    qkB22Tile := fmha_qk_b22_tile_summary
    qkB30Tile := fmha_qk_b30_tile_summary
    layoutView := fmha_layout_view_summary
    scAcc := sc_acc_summary
    scAccError := sc_acc_error_summary }

/-- The headline checklist. -/
theorem fmha_prefill_summary :
    FmhaDecodeSummary ∧ FmhaScalarSummary ∧ FmhaPhaseSummary ∧ FmhaQkSummary ∧
    FmhaConvertSummary ∧ FmhaExecSummary ∧ FmhaPvCensusSummary ∧
    FmhaScheduleSummary ∧ FmhaLseSummary ∧ FmhaBf16Summary ∧
    FmhaLseDumpSummary ∧ FmhaMufuSummary ∧ FmhaPhysSummary ∧ FmhaVLoadSummary ∧
    FmhaWindowSummary ∧ FmhaVDataflowSummary ∧ FmhaALoadSummary ∧
    FmhaQkBSummary ∧ FmhaQkAHighSummary ∧ FmhaPConvertSummary ∧
    FmhaPMovSummary ∧ FmhaWordViewSummary ∧ FmhaWordPackSummary ∧
    FmhaSchedulerSummary ∧ FmhaKvLoopSummary ∧ FmhaAWindowClosedSummary ∧
    FmhaScheduler256Summary ∧ FmhaPersistentSchedulerSummary ∧
    FmhaLaunchBridgeSummary ∧ FmhaIndividualLaunchBridgeSummary ∧
    FmhaLaunchFirstWritesSummary ∧ FmhaLaunchEntrySummary ∧ FmhaStartBranchSummary ∧ FmhaQGuardSummary ∧ FmhaQBlockSummary ∧ FmhaPreLoopSummary ∧ FmhaZeroFillSummary ∧ FmhaZeroFillRunSummary ∧ FmhaMaskSummary ∧ FmhaMaskApplySummary ∧ FmhaRowMaxSummary ∧ FmhaSumInvSummary ∧ FmhaEpilogueNormSummary ∧ FmhaOStoreSummary ∧ FmhaOStoreValueSummary ∧ FmhaOStoreAllSummary ∧ FmhaLseLogSummary ∧ FmhaLseStoreSummary ∧ FmhaLseInvSummary ∧ FmhaLseMadSummary ∧ FmhaLseLogPolySummary ∧ FmhaLseHornerSummary ∧ FmhaLseLog2ModelSummary ∧ Fp32DecodeSummary ∧ Fp32MulBaseSummary ∧ Fp32MulRoundSummary ∧ Fp32EncodeSummary ∧ Fp32MulResultSummary ∧ Fp32MulSummary ∧ Fp32ValueSummary ∧ Fp32ValueAlgSummary ∧ Fp32ValueErrorSummary ∧ Fp32SignedValueSummary ∧ Fp32AluModelSummary ∧ Fp32AddSummary ∧ Fp32FmaSummary ∧ Fp32AluConcreteSummary ∧ FmhaSumFloatSummary ∧ FmhaNormAllFloatSummary ∧ Fp32LseLogSummary ∧ Fp32LseStoreSummary ∧ Fp32LseHornerSummary ∧ Fp32LseHornerErrSummary ∧ Fp32LseLogPathSummary ∧ Fp32LseControlSummary ∧ Fp32LseSelectChainSummary ∧ Fp32LseChainSummary ∧ Fp32LseOutputSummary ∧ Fp32LseFullChainSummary ∧ Fp32LseInvBranchSummary ∧ Fp32LseRunComposeSummary ∧ Fp32LseFullRunSummary ∧ Fp32LseFullRunChainSummary ∧ Fp32OStoreWindowSummary ∧ Fp32OStoreCoverageSummary ∧ Fp32OStoreCoverageAllSummary ∧ Fp32OStoreNormAllValueSummary ∧ Fp32OStoreNormOrderSummary ∧ Fp32OStoreNormOpsSummary ∧ Fp32OStoreFirstWindowSummary ∧ Fp32OStoreSecondWindowSummary ∧ FmhaRemainingWindowsSummary ∧ FmhaNormAllRunSummary ∧ FmhaEpilogueStoreSummary ∧ FmhaOStorePcsSummary ∧ FmhaEpilogueCensusSummary ∧ Fp32MulClassSummary ∧ FmhaEpilogueFramesSummary ∧ FmhaEpilogueStepSummary ∧ FmhaEpilogueRunSummary ∧ FmhaEpilogueMulRunSummary ∧ FmhaEpilogueSafeSummary ∧ FmhaEpilogueProtectedSummary ∧ FmhaEpilogueStoreAsmSummary ∧ FmhaEpilogueWindowRunSummary ∧ FmhaEpilogueOrderStoreSummary ∧ FmhaEpilogueOrderAllSummary ∧ FmhaEpilogueFullRangeSummary ∧ Fp32MulClassFlagSummary ∧ Fp32MulOverflowSummary ∧ FmhaEpilogueStateOnlySummary ∧ FmhaEpilogueStateCongrSummary ∧ FmhaEpilogueEraseSummary ∧ FmhaEpiloguePiecesSummary ∧ FmhaEpilogueInsertSummary ∧ FmhaEpilogueTruePrefixSummary ∧ TlaAluTotalSummary ∧ TlaAluStepTotalSummary ∧ FmhaEpilogueStepTotalSummary ∧ FmhaEpilogueRangeTotalSummary ∧ FmhaEpilogueRunExistsSummary ∧ Fp32SubnormalSummary ∧ Fp32SubnormalRoundSummary ∧ Fp32SubnormalBoundsSummary ∧ Fp32SubnormalHalfSummary ∧ Fp32SubnormalMulSummary ∧ Fp32SubnormalValueSummary ∧ Fp32FlushSummary ∧ Fp32SubnormalFlagSummary ∧ Fp32DAZSummary ∧ Fp32SubnormalFTZSummary ∧ Fp32SumErrorSummary ∧ Fp32DotSummary ∧ Fp32ClassValueSummary ∧ Fp32PVSummary ∧ RatAbsSummary ∧ Fp32SoftmaxSummary ∧ Fp32WeightedSumSummary ∧ Fp32ScoreExpSummary ∧ Fp32RowOutputSummary ∧ Fp32QKRowSummary ∧ Fp32SignedSumSummary ∧ Fp32PVTotalSummary ∧ Fp32PVRowSummary ∧ Fp32SubnormalMixedSummary ∧ Fp32SubnormalMixedValueSummary ∧ Fp32SubnormalMixedHalfSummary ∧ Fp32MulFlagSummary ∧ Fp32SubnormalSubSummary ∧ Fp32SubnormalSubValueSummary ∧ Fp32SubnormalSubHalfSummary ∧ Fp32EpilogueGlueSummary ∧ Fp32DpasPhaseSummary ∧ Fp32DpasSumSummary ∧ Fp32DpasPhaseSumSummary ∧ Fp32ExpFootprintSummary ∧ FmhaEpilogueFirstWindowErrorSummary ∧ FmhaEpilogueSecondWindowErrorSummary ∧ FmhaEpilogueRemainingWindowErrorSummary ∧ FmhaNormAllRunErrorSummary ∧ FmhaPvInterleaveSummary ∧ FmhaQkInterleaveSummary ∧ FmhaTransitionSummary ∧ FmhaPvProvenanceSummary ∧ FmhaPvRescaleSummary ∧ FmhaPvRescaleRunSummary ∧ FmhaExpBlockSummary ∧ FmhaHalfUpBlockSummary ∧ FmhaSelBlockSummary ∧ FmhaPChainSummary ∧ FmhaPChainsSummary ∧ FmhaLayoutSummary ∧ FmhaLayoutWindowSummary ∧ FmhaLayoutWindowsSummary ∧ FmhaLayoutFlatSummary ∧ FmhaScaledPvSummary ∧ ScAccSummary ∧ ScAccErrorSummary ∧ FmhaLayoutViewSummary ∧ FmhaVReloadSummary ∧ FmhaBlockSumsSummary ∧ FmhaBlockPcsSummary ∧ FmhaPChainViewSummary ∧ FmhaPChainsFullSummary ∧ FmhaLoadWindowGenSummary ∧ FmhaQkTileSummary ∧ FmhaQkB10TileSummary ∧ FmhaQkB22TileSummary ∧ FmhaQkB30TileSummary ∧ FmhaPvRescaleCoverSummary ∧ FmhaPvBlock106Summary ∧ FmhaCfgSummary ∧
    FmhaLoopSummary ∧ FmhaLoopTailSummary ∧ FmhaLoopCounterSummary ∧
    FmhaLoopInitSummary ∧ FmhaHalfUlpSummary ∧ FmhaJoinSummary ∧
    FmhaWordRepackSummary ∧ FmhaWordExecSummary ∧ FmhaWordAReadSummary ∧
    FmhaWordPvSummary ∧ FmhaWordPvAllSummary ∧ FmhaWordHalfUpSummary ∧
    FmhaWordPv30Summary ∧ FmhaHalfUlpBinadeSummary ∧ FmhaHalfUlpBitsSummary ∧
    FmhaHalfUpAddSummary ∧ FmhaHalfUlpSubSummary ∧ FmhaHalfUpSpecialSummary ∧
    FmhaPRepackProvSummary ∧ FmhaPRepackProvASummary ∧
    FmhaPRepackProvSrcSummary ∧ FmhaPRepackProvFullSummary ∧
    FmhaPRepackProvChainSummary ∧ FmhaPRepackProvSpecSummary ∧
    FmhaPExpChainSummary ∧ FmhaPExpChainAllSummary ∧ FmhaPExpChainCensusSummary ∧
    FmhaPExpChainMadSummary ∧ FmhaPRepackDepthSummary ∧ FmhaPExpChain2Summary ∧
    FmhaPRepackSpillSummary ∧ FmhaGlobalViewSummary ∧ FmhaGlobalViewFlatSummary ∧
    FmhaGlobalViewDivergeSummary ∧ FmhaLoopCountSummary ∧ FmhaPv98Summary ∧
    FmhaPvGroupSummary ∧ FmhaPvGroupsSummary ∧ FmhaPvB30Summary ∧
    FmhaPvMixedSummary ∧ FmhaPvPhaseSummary ∧ FmhaPvVStateSummary ∧
    FmhaPvWordSummary ∧ FmhaPRows2328Summary ∧ FmhaPRow16Summary ∧
    FmhaPRow29Summary ∧ FmhaPDeep3Summary ∧ FmhaPMoveAddSummary ∧
    FmhaPRows1824Summary :=
  ⟨fmha_decode_summary, fmha_scalar_summary, fmha_phase_summary, fmha_qk_summary,
   fmha_convert_summary, fmha_exec_summary, fmha_pv_census_summary,
   fmha_schedule_summary, fmha_lse_summary, fmha_bf16_summary,
   fmha_lse_dump_summary, fmha_mufu_summary, fmha_phys_summary,
   fmha_vload_summary, fmha_window_summary, fmha_vdataflow_summary,
   fmha_aload_summary, fmha_qkb_summary, fmha_qkah_summary,
   fmha_pconvert_summary, fmha_pmov_summary, fmha_wordview_summary,
   fmha_wordpack_summary, fmha_scheduler_summary, fmha_kvloop_summary,
   fmha_awindowclosed_summary, fmha_scheduler256_summary,
   fmha_persistent_scheduler_summary, fmha_launchbridge_summary,
   fmha_individual_launchbridge_summary, fmha_launchfirstwrites_summary,
   fmha_launch_entry_summary, fmha_start_branch_summary, fmha_q_guard_summary, fmha_q_block_summary, fmha_pre_loop_summary, fmha_zero_fill_summary, fmha_zero_fill_run_summary, fmha_mask_summary, fmha_mask_apply_summary, fmha_row_max_summary, fmha_sum_inv_summary, fmha_epilogue_norm_summary, fmha_o_store_summary, fmha_o_store_value_summary, fmha_o_store_all_summary, fmha_lse_log_summary, fmha_lse_store_summary, fmha_lse_inv_summary, fmha_lse_mad_summary, fmha_lse_log_poly_summary, fmha_lse_horner_summary, fmha_lse_log2_model_summary, fp32_decode_summary, fp32_mul_base_summary, fp32_mul_round_summary, fp32_encode_summary, fp32_mul_result_summary, fp32_mul_summary, fp32_value_summary, fp32_value_alg_summary, fp32_value_error_summary, fp32_signed_value_summary, fp32_alu_model_summary, fp32_add_summary, fp32_fma_summary, fp32_alu_concrete_summary, fmha_sum_float_summary, fmha_norm_all_float_summary, fp32_lse_log_summary, fp32_lse_store_summary, fp32_lse_horner_summary, fp32_lse_horner_err_summary, fp32_lse_log_path_summary, fp32_lse_control_summary, fp32_lse_select_chain_summary, fp32_lse_chain_summary, fp32_lse_output_summary, fp32_lse_full_chain_summary, fp32_lse_inv_branch_summary, fp32_lse_run_compose_summary, fp32_lse_full_run_summary, fp32_lse_full_run_chain_summary, fp32_o_store_window_summary, fp32_o_store_coverage_summary, fp32_o_store_coverage_all_summary, fp32_o_store_norm_all_value_summary, fp32_o_store_norm_order_summary, fp32_o_store_norm_ops_summary, fp32_o_store_first_window_summary, fp32_o_store_second_window_summary, fmha_remaining_windows_summary, fmha_norm_all_run_summary, fmha_epilogue_store_summary, fmha_o_store_pcs_summary, fmha_epilogue_census_summary, fp32_mul_class_summary, fmha_epilogue_frames_summary, fmha_epilogue_step_summary, fmha_epilogue_run_summary, fmha_epilogue_mul_run_summary, fmha_epilogue_safe_summary, fmha_epilogue_protected_summary, fmha_epilogue_store_asm_summary, fmha_epilogue_window_run_summary, fmha_epilogue_order_store_summary, fmha_epilogue_order_all_summary, fmha_epilogue_full_range_summary, fp32_mul_class_flag_summary, fp32_mul_overflow_summary, fmha_epilogue_state_only_summary, fmha_epilogue_state_congr_summary, fmha_epilogue_erase_summary, fmha_epilogue_pieces_summary, fmha_epilogue_insert_summary, fmha_epilogue_true_prefix_summary, tla_alu_total_summary, tla_alu_step_total_summary, fmha_epilogue_step_total_summary, fmha_epilogue_range_total_summary, fmha_epilogue_run_exists_summary, fp32_subnormal_summary, fp32_subnormal_round_summary, fp32_subnormal_bounds_summary, fp32_subnormal_half_summary, fp32_subnormal_mul_summary, fp32_subnormal_value_summary, fp32_flush_summary, fp32_subnormal_flag_summary, fp32_daz_summary, fp32_subnormal_ftz_summary, fp32_sum_error_summary, fp32_dot_summary, fp32_class_value_summary, fp32_pv_summary, rat_abs_summary, fp32_softmax_summary, fp32_weighted_sum_summary, fp32_score_exp_summary, fp32_row_output_summary, fp32_qk_row_summary, fp32_signed_sum_summary, fp32_pv_total_summary, fp32_pv_row_summary, fp32_subnormal_mixed_summary, fp32_subnormal_mixed_value_summary, fp32_subnormal_mixed_half_summary, fp32_mul_flag_summary, fp32_subnormal_sub_summary, fp32_subnormal_sub_value_summary, fp32_subnormal_sub_half_summary, fp32_epilogue_glue_summary, fp32_dpas_phase_summary, fp32_dpas_sum_summary, fp32_dpas_phase_sum_summary, fp32_exp_footprint_summary, fmha_epilogue_first_window_error_summary, fmha_epilogue_second_window_error_summary, fmha_epilogue_remaining_window_error_summary, fmha_norm_all_run_error_summary, fmha_pv_interleave_summary, fmha_qk_interleave_summary, fmha_transition_summary, fmha_pv_provenance_summary, fmha_pv_rescale_summary, fmha_pv_rescale_run_summary, fmha_exp_block_summary, fmha_half_up_block_summary, fmha_sel_block_summary, fmha_p_chain_summary, fmha_p_chains_summary, fmha_layout_summary, fmha_layout_window_summary, fmha_layout_windows_summary, fmha_layout_flat_summary, fmha_scaled_pv_summary, sc_acc_summary, sc_acc_error_summary, fmha_layout_view_summary, fmha_v_reload_summary, fmha_block_sums_summary, fmha_block_pcs_summary, fmha_p_chain_view_summary, fmha_p_chains_full_summary, fmha_load_window_gen_summary, fmha_qk_tile_summary, fmha_qk_b10_tile_summary, fmha_qk_b22_tile_summary, fmha_qk_b30_tile_summary, fmha_pv_rescale_cover_summary, fmha_pv_block106_summary, fmha_cfg_summary, fmha_loop_summary,
   fmha_looptail_summary,
   fmha_loopcounter_summary, fmha_loopinit_summary, fmha_halfulp_summary,
   fmha_join_summary, fmha_wordrepack_summary, fmha_wordexec_summary,
   fmha_wordaread_summary, fmha_wordpv_summary, fmha_wordpvall_summary,
   fmha_wordhalfup_summary, fmha_wordpv30_summary, fmha_halfulpbinade_summary,
   fmha_halfulpbits_summary, fmha_halfupadd_summary, fmha_halfulpsub_summary,
   fmha_halfupspecial_summary, fmha_prepackprov_summary, fmha_prepackprova_summary,
   fmha_prepackprovsrc_summary, fmha_prepackprovfull_summary,
   fmha_prepackprovchain_summary, fmha_prepackprovspec_summary, fmha_pexpchain_summary,
   fmha_pexpchainall_summary, fmha_pexpchaincensus_summary, fmha_pexpchainmad_summary,
   fmha_prepackdepth_summary, fmha_pexpchain2_summary, fmha_prepackspill_summary,
   fmha_globalview_summary, fmha_globalviewflat_summary, fmha_globalviewdiverge_summary,
   fmha_loopcount_summary, fmha_pv98_summary, fmha_pvgroup_summary,
   fmha_pvgroups_summary, fmha_pvb30_summary, fmha_pvmixed_summary,
   fmha_pvphase_summary, fmha_pvvstate_summary, fmha_pvword_summary,
   fmha_prows2328_summary, fmha_prow16_summary, fmha_prow29_summary,
   fmha_pdeep3_summary, fmha_pmoveadd_summary, fmha_prows1824_summary⟩


end IntelGpu
