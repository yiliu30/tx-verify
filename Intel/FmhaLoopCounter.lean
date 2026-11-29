-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLoopTail

@[expose] public section

/-!
# The FMHA loop counter and bound

The loop tail increments `r1.10` by one and computes the tile bound
`r2.2 = r1.14 >> 5` (the KV length divided by the 32-element tile). This
module proves both ALU steps and rewrites the exit condition in terms of the
sequence length.
-/

namespace IntelGpu

/-- The PC-24 prologue write `r1.10 = ~r6.6`. -/
def fmhaCounterNot : TlaAlu :=
  ⟨.not, ⟨1, 0, true⟩, .r ⟨1, 0, 10, 1, 1, 1⟩,
    .reg ⟨6, 0, 6, 0, 1, 0⟩, .imm 0 .d32, none⟩

/-- The PC-26 prologue write `r1.14 = r1.10 + r10.7`. -/
def fmhaBoundAdd : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨1, 0, 14, 1, 1, 1⟩,
    .reg ⟨1, 0, 10, 0, 1, 0⟩, .reg ⟨10, 0, 7, 0, 1, 0⟩, none⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaCounterNot :
    (fmhaParsedAt 24).bind parseTlaAluInstr = some fmhaCounterNot := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaBoundAdd :
    (fmhaParsedAt 26).bind parseTlaAluInstr = some fmhaBoundAdd := by
  decide

theorem fmhaCounterNot_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaCounterNot = some st' ∧
      st'.regs 1 10 = ~~~ (st.regs 6 6) := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaCounterNot, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem fmhaBoundAdd_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaBoundAdd = some st' ∧
      st'.regs 1 14 = st.regs 1 10 + st.regs 10 7 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaBoundAdd, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

/-- The two first prologue writes: `r1.14 = ~r6.6 + r10.7`. -/
theorem fmhaCounterBound_first (st st1 st2 : TlaState)
    (h1 : tlaAluStateStep? st fmhaCounterNot = some st1)
    (h2 : tlaAluStateStep? st1 fmhaBoundAdd = some st2) :
    st2.regs 1 14 = ~~~ (st.regs 6 6) + st.regs 10 7 := by
  have hv1 : st1.regs 1 10 = ~~~ (st.regs 6 6) := by
    obtain ⟨s', hs', hv⟩ := fmhaCounterNot_value st
    rw [h1] at hs'
    cases hs'
    exact hv
  have hfr : st1.regs 10 7 = st.regs 10 7 := by
    unfold tlaAluStateStep? at h1
    simp [fmhaCounterNot, tlaAluFun, writeTlaMasked, Exec.laneActive] at h1
    cases h1
    simp [writeTlaMasked, Exec.laneActive]
  have hv2 : st2.regs 1 14 = st1.regs 1 10 + st1.regs 10 7 := by
    obtain ⟨s', hs', hv⟩ := fmhaBoundAdd_value st1
    rw [h2] at hs'
    cases hs'
    exact hv
  rw [hv2, hv1, hfr]

/-- PC 100: `r1.10 = r3.0 << 1` is the 2-byte LSC block-descriptor width
(`head_size_qk * 2`), not the loop counter. -/
def fmhaCounterFinal : TlaAlu :=
  ⟨.shl, ⟨1, 0, true⟩, .r ⟨1, 0, 10, 1, 1, 1⟩,
    .reg ⟨3, 0, 0, 0, 1, 0⟩, .imm 1 .w16, none⟩

/-- PC 156: the final pre-loop write to the bound: `r1.14 = r2.6 + r2.7. -/
def fmhaBoundFinal : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨1, 0, 14, 1, 1, 1⟩,
    .reg ⟨2, 0, 6, 0, 1, 0⟩, .reg ⟨2, 0, 7, 0, 1, 0⟩, none⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaCounterFinal :
    (fmhaParsedAt 100).bind parseTlaAluInstr = some fmhaCounterFinal := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaBoundFinal :
    (fmhaParsedAt 156).bind parseTlaAluInstr = some fmhaBoundFinal := by
  decide

theorem fmhaCounterFinal_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaCounterFinal = some st' ∧
      st'.regs 1 10 = st.regs 3 0 <<< 1 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaCounterFinal, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem fmhaBoundFinal_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaBoundFinal = some st' ∧
      st'.regs 1 14 = st.regs 2 6 + st.regs 2 7 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaBoundFinal, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

def fmhaLoopInc : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨1, 0, 10, 1, 1, 1⟩,
    .reg ⟨1, 0, 10, 0, 1, 0⟩, .imm 1 .w16, none⟩

def fmhaLoopBound : TlaAlu :=
  ⟨.shr, ⟨1, 0, true⟩, .r ⟨2, 0, 2, 1, 1, 1⟩,
    .reg ⟨1, 0, 14, 0, 1, 0⟩, .imm 5 .w16, none⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaLoopInc :
    (fmhaParsedAt 1675).bind parseTlaAluInstr = some fmhaLoopInc := by decide

set_option maxRecDepth 1000000 in
theorem parseFmhaLoopBound :
    (fmhaParsedAt 1677).bind parseTlaAluInstr = some fmhaLoopBound := by decide

theorem fmhaLoopInc_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaLoopInc = some st' ∧
      st'.regs 1 10 = st.regs 1 10 + 1 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaLoopInc, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem fmhaLoopBound_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaLoopBound = some st' ∧
      st'.regs 2 2 = st.regs 1 14 >>> 5 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaLoopBound, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

/-- After the increment and the bound, the exit condition is
`(seq_kv >> 5) <= counter + 1`. -/
theorem fmhaLoopExit_counter (st st1 st2 : TlaState)
    (h1 : tlaAluStateStep? st fmhaLoopInc = some st1)
    (h2 : tlaAluStateStep? st1 fmhaLoopBound = some st2) :
    (¬ st2.regs 1 10 < st2.regs 2 2) ↔ (st.regs 1 14 >>> 5) ≤ st.regs 1 10 + 1 := by
  have hv1 : st1.regs 1 10 = st.regs 1 10 + 1 := by
    obtain ⟨s', hs', hv⟩ := fmhaLoopInc_value st
    rw [h1] at hs'
    cases hs'
    exact hv
  have hfr : st1.regs 1 14 = st.regs 1 14 := by
    unfold tlaAluStateStep? at h1
    simp [fmhaLoopInc, tlaAluFun, writeTlaMasked, Exec.laneActive] at h1
    cases h1
    simp [writeTlaMasked, Exec.laneActive]
  have hfr2 : st2.regs 1 10 = st1.regs 1 10 := by
    unfold tlaAluStateStep? at h2
    simp [fmhaLoopBound, tlaAluFun, writeTlaMasked, Exec.laneActive] at h2
    cases h2
    simp [writeTlaMasked, Exec.laneActive]
  have hv2 : st2.regs 2 2 = st.regs 1 14 >>> 5 := by
    obtain ⟨s', hs', hv⟩ := fmhaLoopBound_value st1
    rw [h2] at hs'
    cases hs'
    rw [hv, hfr]
  rw [hfr2, hv1, hv2]
  exact BitVec.not_lt

/-- The prologue tile-counter initialization at PC 39:
`r1.10 = r10.0 + r9.0`. -/
def fmhaLoopInit : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨1, 0, 10, 1, 1, 1⟩,
    .reg ⟨10, 0, 0, 0, 1, 0⟩, .reg ⟨9, 0, 0, 0, 1, 0⟩, none⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaLoopInit :
    (fmhaParsedAt 39).bind parseTlaAluInstr = some fmhaLoopInit := by decide

theorem fmhaLoopInit_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaLoopInit = some st' ∧
      st'.regs 1 10 = st.regs 10 0 + st.regs 9 0 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaLoopInit, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

end IntelGpu
