-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLaunchBridge

@[expose] public section

/-!
# The Individual-path launch inputs and the cache-tile entry

The B70 dump binds the two loop-entry source registers to the SYCL-TLA
problem shape:

* `V0046` (`r2.6`) is `const_reg_dword4`, the `FMHAProblemShape::seq_len_kv`
  field at byval offset 16 (`inline+0x18`);
* `V0047` (`r2.7`) is `const_reg_dword5`, the `seq_len_kv_cache` field at
  byval offset 20 (`inline+0x1C`).

PC 156 adds them into the KV-loop bound register `r1.14`. The loop counter
`r1.10` is not the PC-100 block-descriptor width (`head_size_qk << 1`); it is
written at PC 487 by the fused `sel (ge)f0.0` that clamps the cache-tile count
`(seq_len_kv_cache + 31) >> 5` at zero. PC 492 then records the
cache-relative start `r2.2 = r1.10 - r1.12`, which is zero.

The VISA IR records the same computation: `%qot = ashr(cache + 31, 5)`,
`%96 = smax(%qot, 0)` and `%97 = %96 - %qot`.
-/

namespace IntelGpu

/-- The number of 32-element KV tiles occupied by the cached prefix. -/
def fmhaCacheTileCount (seqKvCache : Nat) : Nat :=
  (seqKvCache + 31) >>> 5

theorem fmhaCacheTileCount_eq_div (seqKvCache : Nat) :
    fmhaCacheTileCount seqKvCache = (seqKvCache + 31) / 32 := by
  unfold fmhaCacheTileCount
  rw [Nat.shiftRight_eq_div_pow]

theorem fmhaCacheTileCount_zero : fmhaCacheTileCount 0 = 0 := by
  decide

theorem fmhaCacheTileCount_samples :
    fmhaCacheTileCount 0 = 0 ∧ fmhaCacheTileCount 32 = 1 ∧
      fmhaCacheTileCount 33 = 2 ∧ fmhaCacheTileCount 256 = 8 := by
  decide

/-- The problem-shape inputs read by the Individual KV-loop entry. -/
structure FmhaIndividualInputs (st : TlaState) (seqKv seqKvCache : Nat) : Prop where
  seqKvWord : st.regs 2 6 = BitVec.ofNat 32 seqKv
  seqKvCacheWord : st.regs 2 7 = BitVec.ofNat 32 seqKvCache
  cacheBound : seqKvCache + 31 < 2 ^ 31
  totalBound : seqKv + seqKvCache < 2 ^ 32

/-- PC 477: `r1.0 = r2.7 + 31`. -/
def fmhaCacheRound : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨1, 0, 0, 1, 1, 1⟩,
    .reg ⟨2, 0, 7, 0, 1, 0⟩, .imm 31 .w16, none⟩

/-- PC 482: `r1.12 = r1.0 >> 5` (arithmetic shift). -/
def fmhaCacheShift : TlaAlu :=
  ⟨.asr, ⟨1, 0, true⟩, .r ⟨1, 0, 12, 1, 1, 1⟩,
    .reg ⟨1, 0, 0, 0, 1, 0⟩, .imm 5 .w16, none⟩

/-- PC 487: the fused `sel (ge)f0.0` that clamps the cache-tile count. -/
def fmhaEntrySel : TlaSel :=
  ⟨"(W)", ⟨1, 0, true⟩, "(ge)f0.0", .r ⟨1, 0, 10, 1, 1, 1⟩,
    .src (.reg ⟨1, 0, 12, 0, 1, 0⟩), .src (.imm 0 .w16)⟩

/-- PC 492: `r2.2 = r1.10 - r1.12`, the cache-relative start. -/
def fmhaEntryDelta : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨2, 0, 2, 1, 1, 1⟩,
    .reg ⟨1, 0, 10, 0, 1, 0⟩, .negReg ⟨1, 0, 12, 0, 1, 0⟩, none⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaCacheRound :
    (fmhaParsedAt 477).bind parseTlaAluInstr = some fmhaCacheRound := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaCacheShift :
    (fmhaParsedAt 482).bind parseTlaAluInstr = some fmhaCacheShift := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaEntrySel :
    (fmhaParsedAt 487).bind parseTlaSelInstr = some fmhaEntrySel := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaEntryDelta :
    (fmhaParsedAt 492).bind parseTlaAluInstr = some fmhaEntryDelta := by
  decide

theorem fmhaEntrySel_fusedCmp : fmhaEntrySel.fusedCmp? = some "ge" := by
  decide

theorem fmhaCacheRound_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaCacheRound = some st' ∧
      st'.regs 1 0 = st.regs 2 7 + 31 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaCacheRound, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem fmhaCacheShift_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaCacheShift = some st' ∧
      st'.regs 1 12 = (st.regs 1 0).sshiftRight 5 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaCacheShift, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem fmhaEntrySel_value (st : TlaState)
    (h : 0 ≤ (st.regs 1 12).toInt) :
    (fmhaEntrySel.step st).regs 1 10 = st.regs 1 12 := by
  have h' : (readSelSrc st fmhaEntrySel.src1 0).toInt ≥
      (readSelSrc st fmhaEntrySel.src2 0).toInt := by
    simpa [fmhaEntrySel, readSelSrc, readTlaSrcState, srcIndex] using h
  have hv : fmhaEntrySel.value st 0 = st.regs 1 12 := by
    exact tlaSelStep_fused_ge st fmhaEntrySel 0 fmhaEntrySel_fusedCmp h'
  change (writeTlaMasked st.regs ⟨1, 0, 10, 1, 1, 1⟩ ⟨1, 0, true⟩
    (fmhaEntrySel.value st)) 1 10 = st.regs 1 12
  simp [writeTlaMasked, Exec.laneActive, hv]

theorem fmhaEntryDelta_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaEntryDelta = some st' ∧
      st'.regs 2 2 = st.regs 1 10 - st.regs 1 12 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaEntryDelta, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive,
    BitVec.sub_eq_add_neg]

/-- The Individual-path KV-loop entry: the loop starts at the cache-tile
boundary, ends at the total KV length, and the cache-relative start is zero. -/
structure FmhaIndividualLoopBridge (st : TlaState) (seqKv seqKvCache : Nat) : Prop where
  counter : st.regs 1 10 = BitVec.ofNat 32 (fmhaCacheTileCount seqKvCache)
  bound : st.regs 1 14 = BitVec.ofNat 32 (seqKv + seqKvCache)
  start : st.regs 2 2 = 0#32

/-- The cache-tile shift of a non-negative cache length. -/
theorem fmhaCacheShift_ofNat (seqKvCache : Nat)
    (h : seqKvCache + 31 < 2 ^ 31) :
    (BitVec.ofNat 32 (seqKvCache + 31)).sshiftRight 5 =
      BitVec.ofNat 32 (fmhaCacheTileCount seqKvCache) := by
  rw [BitVec.sshiftRight_eq]
  have hlt : seqKvCache + 31 < 2 ^ 32 := by omega
  have hx : (BitVec.ofNat 32 (seqKvCache + 31)).toInt =
      ((seqKvCache + 31 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
  rw [hx]
  have hs : ((seqKvCache + 31 : Nat) : Int) >>> 5 =
      (((seqKvCache + 31) >>> 5 : Nat) : Int) := by
    rw [Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact (Int.natCast_ediv (seqKvCache + 31) (2 ^ 5)).symm
  rw [hs, BitVec.ofInt_natCast]
  rfl

/-- The cache-tile count is non-negative. -/
theorem fmhaCacheTileCount_nonneg (seqKvCache : Nat)
    (h : seqKvCache + 31 < 2 ^ 31) :
    0 ≤ (BitVec.ofNat 32 (fmhaCacheTileCount seqKvCache)).toInt := by
  rw [BitVec.toInt_ofNat']
  have hle : -(↑(2 ^ 32) / 2) ≤
      ((↑(fmhaCacheTileCount seqKvCache) : Nat) : Int) := by omega
  have hlt : ((↑(fmhaCacheTileCount seqKvCache) : Nat) : Int) <
      (↑(2 ^ 32) + 1) / 2 := by
    have hc : fmhaCacheTileCount seqKvCache ≤ seqKvCache + 31 := by
      unfold fmhaCacheTileCount
      exact Nat.shiftRight_le (seqKvCache + 31) 5
    omega
  rw [Int.bmod_eq_of_le hle hlt]
  omega

/-- Executing PC 156 and the PC 477/482/487/492 cache-tile entry drives the
Individual loop bridge from the problem-shape inputs. -/
theorem fmhaIndividualInputs_entry (st0 st1 st2 st3 st4 st5 : TlaState)
    (seqKv seqKvCache : Nat) (hin : FmhaIndividualInputs st0 seqKv seqKvCache)
    (h156 : tlaAluStateStep? st0 fmhaBoundFinal = some st1)
    (h477 : tlaAluStateStep? st1 fmhaCacheRound = some st2)
    (h482 : tlaAluStateStep? st2 fmhaCacheShift = some st3)
    (h487 : st4 = fmhaEntrySel.step st3)
    (h492 : tlaAluStateStep? st4 fmhaEntryDelta = some st5) :
    FmhaIndividualLoopBridge st5 seqKv seqKvCache := by
  have hb : st1.regs 1 14 = st0.regs 2 6 + st0.regs 2 7 := by
    obtain ⟨s', hs', hv⟩ := fmhaBoundFinal_value st0
    rw [h156] at hs'
    cases hs'
    exact hv
  have hb6 : st1.regs 2 6 = st0.regs 2 6 := by
    unfold tlaAluStateStep? at h156
    simp [fmhaBoundFinal, tlaAluFun, writeTlaMasked, Exec.laneActive] at h156
    cases h156
    simp [writeTlaMasked, Exec.laneActive]
  have hb7 : st1.regs 2 7 = st0.regs 2 7 := by
    unfold tlaAluStateStep? at h156
    simp [fmhaBoundFinal, tlaAluFun, writeTlaMasked, Exec.laneActive] at h156
    cases h156
    simp [writeTlaMasked, Exec.laneActive]
  have hr : st2.regs 1 0 = st1.regs 2 7 + 31 := by
    obtain ⟨s', hs', hv⟩ := fmhaCacheRound_value st1
    rw [h477] at hs'
    cases hs'
    exact hv
  have hs : st3.regs 1 12 = (st2.regs 1 0).sshiftRight 5 := by
    obtain ⟨s', hs', hv⟩ := fmhaCacheShift_value st2
    rw [h482] at hs'
    cases hs'
    exact hv
  have hround : st2.regs 1 0 = BitVec.ofNat 32 (seqKvCache + 31) := by
    rw [hr, hb7, hin.seqKvCacheWord]
    change BitVec.ofNat 32 seqKvCache + BitVec.ofNat 32 31 =
      BitVec.ofNat 32 (seqKvCache + 31)
    rw [BitVec.ofNat_add_ofNat]
  have hsel : st4.regs 1 10 = st3.regs 1 12 := by
    rw [h487]
    apply fmhaEntrySel_value
    rw [hs, hround, fmhaCacheShift_ofNat seqKvCache hin.cacheBound]
    exact fmhaCacheTileCount_nonneg seqKvCache hin.cacheBound
  have hd : st5.regs 2 2 = st4.regs 1 10 - st4.regs 1 12 := by
    obtain ⟨s', hs', hv⟩ := fmhaEntryDelta_value st4
    rw [h492] at hs'
    cases hs'
    exact hv
  have hf10 : st5.regs 1 10 = st4.regs 1 10 := by
    unfold tlaAluStateStep? at h492
    simp [fmhaEntryDelta, tlaAluFun, writeTlaMasked, Exec.laneActive] at h492
    cases h492
    simp [writeTlaMasked, Exec.laneActive]
  have hf12 : st4.regs 1 12 = st3.regs 1 12 := by
    rw [h487]
    change (writeTlaMasked st3.regs ⟨1, 0, 10, 1, 1, 1⟩ ⟨1, 0, true⟩
      (fmhaEntrySel.value st3)) 1 12 = st3.regs 1 12
    simp [writeTlaMasked, Exec.laneActive]
  have hf2 : st5.regs 1 14 = st1.regs 1 14 := by
    have h1 : st2.regs 1 14 = st1.regs 1 14 := by
      unfold tlaAluStateStep? at h477
      simp [fmhaCacheRound, tlaAluFun, writeTlaMasked, Exec.laneActive] at h477
      cases h477
      simp [writeTlaMasked, Exec.laneActive]
    have h2 : st3.regs 1 14 = st2.regs 1 14 := by
      unfold tlaAluStateStep? at h482
      simp [fmhaCacheShift, tlaAluFun, writeTlaMasked, Exec.laneActive] at h482
      cases h482
      simp [writeTlaMasked, Exec.laneActive]
    have h3 : st4.regs 1 14 = st3.regs 1 14 := by
      rw [h487]
      change (writeTlaMasked st3.regs ⟨1, 0, 10, 1, 1, 1⟩ ⟨1, 0, true⟩
        (fmhaEntrySel.value st3)) 1 14 = st3.regs 1 14
      simp [writeTlaMasked, Exec.laneActive]
    have h4 : st5.regs 1 14 = st4.regs 1 14 := by
      unfold tlaAluStateStep? at h492
      simp [fmhaEntryDelta, tlaAluFun, writeTlaMasked, Exec.laneActive] at h492
      cases h492
      simp [writeTlaMasked, Exec.laneActive]
    rw [h4, h3, h2, h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hf10, hsel, hs, hround, fmhaCacheShift_ofNat seqKvCache hin.cacheBound]
  · rw [hf2, hb, hin.seqKvWord, hin.seqKvCacheWord, BitVec.ofNat_add_ofNat]
  · rw [hd, hf12, hsel, BitVec.sub_self]

/-- Dropping the cached prefix specializes the loop bridge to the zero-start
Individual launch bridge used by the prefill runs. -/
theorem fmhaIndividualLoopBridge_zeroCache (st : TlaState) (seqKv : Nat)
    (h : FmhaIndividualLoopBridge st seqKv 0)
    (hpos : 0 < seqKv) (hword : seqKv < 2 ^ 32) :
    FmhaIndividualLaunchBridge st seqKv := by
  refine ⟨?_, ?_, hpos, hword⟩
  · rw [h.counter, fmhaCacheTileCount_zero]
  · rw [h.bound, Nat.add_zero]

end IntelGpu
