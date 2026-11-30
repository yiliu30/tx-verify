-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseLogPath
public import Intel.TlaCmpGate
public import Intel.TlaJmpCond
public import Intel.TlaSel

@[expose] public section

/-!
# LSE control predicates and data sites

The software-log2 path is entered when the log input is a positive finite
FP32 word:

* PC 1941 sets `f3.0` from `0 < r2.2` (unsigned word comparison);
* PC 1942 masks the sign bit into `r2.1`;
* PC 1943 conditionally sets `f3.0` from `r2.1 < 0x7F800000`;
* PC 1944 jumps to `_0_136` (PC 1948) when `f3.0` is set.

`lseSoftwarePath` composes the three steps and proves the jump is taken.
The same module also records the remaining data sites: PCs 1949/1952/1953
(subnormal comparison and two selects), 1954/1956 (integer bias adds) and
1959 (self move).
-/

namespace IntelGpu

def lsePosCmp : TlaCmp :=
  ⟨"(W) cmp", ⟨16, 0, true⟩, "gt", 3, 0,
    .reg ⟨2, 0, 2, 0, 1, 0⟩, .imm 0 .d32⟩

set_option maxRecDepth 1000000 in
theorem parseLsePosCmp :
    (lseParsedAt 1941).bind parseTlaCmpInstr = some lsePosCmp := by decide

def lseFiniteCmp : TlaCmp :=
  ⟨"(W&f3.0) cmp", ⟨16, 0, true⟩, "lt", 3, 0,
    .reg ⟨2, 0, 1, 0, 1, 0⟩, .imm (0x7F800000 : Int) .d32⟩

set_option maxRecDepth 1000000 in
theorem parseLseFiniteCmp :
    (lseParsedAt 1943).bind parseTlaCmpInstr = some lseFiniteCmp := by decide

def lseSubCmp : TlaCmp :=
  ⟨"(W) cmp", ⟨16, 0, true⟩, "lt", 3, 1,
    .reg ⟨2, 0, 2, 0, 1, 0⟩, .imm (0x800000 : Int) .d32⟩

set_option maxRecDepth 1000000 in
theorem parseLseSubCmp :
    (lseParsedAt 1949).bind parseTlaCmpInstr = some lseSubCmp := by decide

def lseFiniteJmp : TlaJmp := ⟨"(W&f3.0) jmpi", "_0_136"⟩

set_option maxRecDepth 1000000 in
theorem parseLseFiniteJmp :
    (lseParsedAt 1944).bind parseTlaJmpInstr = some lseFiniteJmp := by decide

def lseSkipJmp : TlaJmp := ⟨"(W) jmpi", "_0_138"⟩

set_option maxRecDepth 1000000 in
theorem parseLseSkipJmp :
    (lseParsedAt 1947).bind parseTlaJmpInstr = some lseSkipJmp := by decide

def lseLogSel7 : TlaSel :=
  ⟨"(W&f3.1)", ⟨1, 0, true⟩, "", .r ⟨2, 0, 7, 1, 1, 1⟩,
    .src (.reg ⟨2, 0, 1, 0, 1, 0⟩), .src (.imm 0 .d32)⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogSel7 :
    (lseParsedAt 1952).bind parseTlaSelInstr = some lseLogSel7 := by decide

def lseLogSel1 : TlaSel :=
  ⟨"(W&f3.1)", ⟨1, 0, true⟩, "", .r ⟨2, 0, 1, 1, 1, 1⟩,
    .src (.reg ⟨2, 0, 3, 0, 1, 0⟩), .src (.reg ⟨2, 0, 2, 0, 1, 0⟩)⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogSel1 :
    (lseParsedAt 1953).bind parseTlaSelInstr = some lseLogSel1 := by decide

def lseLogBiasSub : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨2, 0, 2, 1, 1, 1⟩,
    .reg ⟨2, 0, 1, 0, 1, 0⟩, .imm (-1059760811 : Int) .d32, none⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogBiasSub :
    (lseParsedAt 1954).bind parseTlaAluInstr = some lseLogBiasSub := by decide

def lseLogBiasAdd : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨2, 0, 6, 1, 1, 1⟩,
    .reg ⟨2, 0, 1, 0, 1, 0⟩, .imm (1059760811 : Int) .d32, none⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogBiasAdd :
    (lseParsedAt 1956).bind parseTlaAluInstr = some lseLogBiasAdd := by decide

def lseLogMov : TlaMov :=
  ⟨⟨1, 0, true⟩, .reg ⟨2, 0, 1, 1, 1, 1⟩, .reg ⟨2, 0, 1, 0, 1, 0⟩⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogMov :
    (lseParsedAt 1959).bind parseTlaMovInstr = some lseLogMov := by decide

theorem lsePosCmp_condFlag : lsePosCmp.condFlag = none := by decide

theorem lsePosCmp_holds (st : TlaState) :
    lsePosCmp.holds st = decide (0#32 < st.regs 2 2) := by
  simp [lsePosCmp, TlaCmp.holds, TlaCmp.valL, TlaCmp.valR, readTlaSrcState, srcIndex]

theorem lsePosCmp_step (st : TlaState) :
    TlaCmp.step st lsePosCmp =
      { st with flags := writeBank st.flags 3 0 (if lsePosCmp.holds st then 1 else 0) } := by
  rw [TlaCmp.step_unconditional st lsePosCmp lsePosCmp_condFlag]
  simp [TlaCmp.writeFlag, lsePosCmp]

theorem lseFiniteCmp_condFlag : lseFiniteCmp.condFlag = some (3, 0) := by decide

theorem lseFiniteCmp_holds (st : TlaState) :
    lseFiniteCmp.holds st = decide (st.regs 2 1 < (0x7F800000 : Word)) := by
  simp [lseFiniteCmp, TlaCmp.holds, TlaCmp.valL, TlaCmp.valR, readTlaSrcState, srcIndex]

theorem lseFiniteCmp_step (st : TlaState) (h : st.flags 3 0 ≠ 0) :
    TlaCmp.step st lseFiniteCmp =
      { st with flags := writeBank st.flags 3 0 (if lseFiniteCmp.holds st then 1 else 0) } := by
  unfold TlaCmp.step
  rw [lseFiniteCmp_condFlag]
  simp only
  rw [if_neg h]
  simp [TlaCmp.writeFlag, lseFiniteCmp]

theorem lseSubCmp_condFlag : lseSubCmp.condFlag = none := by decide

theorem lseSubCmp_holds (st : TlaState) :
    lseSubCmp.holds st = decide (st.regs 2 2 < (0x800000 : Word)) := by
  simp [lseSubCmp, TlaCmp.holds, TlaCmp.valL, TlaCmp.valR, readTlaSrcState, srcIndex]

theorem lseSubCmp_step (st : TlaState) :
    TlaCmp.step st lseSubCmp =
      { st with flags := writeBank st.flags 3 1 (if lseSubCmp.holds st then 1 else 0) } := by
  rw [TlaCmp.step_unconditional st lseSubCmp lseSubCmp_condFlag]
  simp [TlaCmp.writeFlag, lseSubCmp]

def lseAbsMask : TlaAlu :=
  ⟨.and, ⟨1, 0, true⟩, .r ⟨2, 0, 1, 1, 1, 1⟩,
    .reg ⟨2, 0, 2, 0, 1, 0⟩, .imm (2147483647 : Int) .d32, none⟩

theorem lseAbsMask_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st lseAbsMask = some st' ∧
      st'.regs 2 1 = st.regs 2 2 &&& 0x7FFFFFFF := by
  refine ⟨_, rfl, ?_⟩
  simp [lseAbsMask, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem lseLogSel7_flag : lseLogSel7.flag? = some (3, 1) := by decide

theorem lseLogSel7_fused : lseLogSel7.fusedCmp? = none := by decide

theorem lseLogSel7_value (st : TlaState) :
    TlaSel.value st lseLogSel7 0 =
      (if st.flags 3 1 = 0 then (0#32 : Word) else st.regs 2 1) := by
  unfold TlaSel.value
  rw [lseLogSel7_fused]
  simp only
  rw [lseLogSel7_flag]
  simp [readSelSrc, lseLogSel7, readTlaSrcState, srcIndex]

theorem lseLogSel1_flag : lseLogSel1.flag? = some (3, 1) := by decide

theorem lseLogSel1_fused : lseLogSel1.fusedCmp? = none := by decide

theorem lseLogSel1_value (st : TlaState) :
    TlaSel.value st lseLogSel1 0 =
      (if st.flags 3 1 = 0 then st.regs 2 2 else st.regs 2 3) := by
  unfold TlaSel.value
  rw [lseLogSel1_fused]
  simp only
  rw [lseLogSel1_flag]
  simp [readSelSrc, lseLogSel1, readTlaSrcState, srcIndex]

theorem lseLogBiasSub_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st lseLogBiasSub = some st' ∧
      st'.regs 2 2 = st.regs 2 1 + (BitVec.ofInt 32 (-1059760811)) := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogBiasSub, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem lseLogBiasAdd_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st lseLogBiasAdd = some st' ∧
      st'.regs 2 6 = st.regs 2 1 + (BitVec.ofInt 32 1059760811) := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogBiasAdd, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem lseLogMov_value (rf : RegFile) :
    tlaMovStep rf lseLogMov 2 1 = rf 2 1 := by
  unfold tlaMovStep
  simp [lseLogMov, readTlaSrc, srcIndex, writeTlaMasked, Exec.laneActive]

theorem lseFiniteJmp_cond : parseTlaCond lseFiniteJmp.predicate = .flag 3 0 false := by
  decide

set_option maxRecDepth 1000000 in
theorem lseFiniteJmp_target : tlaLabelPc lseCode "_0_136" = some 1948 := by decide

theorem lseSkipJmp_cond : parseTlaCond lseSkipJmp.predicate = .always := by decide

set_option maxRecDepth 1000000 in
theorem lseSkipJmp_target : tlaLabelPc lseCode "_0_138" = some 1973 := by decide

theorem TlaCmp.writeFlag_regs (st : TlaState) (c : TlaCmp) (r j : Nat) :
    (c.writeFlag st).regs r j = st.regs r j := by
  simp [TlaCmp.writeFlag]

theorem TlaCmp.step_regs (st : TlaState) (c : TlaCmp) (r j : Nat) :
    (TlaCmp.step st c).regs r j = st.regs r j := by
  unfold TlaCmp.step
  split
  · split <;> simp [TlaCmp.writeFlag_regs]
  · simp [TlaCmp.writeFlag_regs]

theorem lseAbsMask_frame (st st' : TlaState)
    (h : tlaAluStateStep? st lseAbsMask = some st') :
    st'.flags = st.flags := by
  unfold tlaAluStateStep? at h
  simp [lseAbsMask, tlaAluFun] at h
  cases h
  rfl

theorem lseSoftwarePath (st st1 st2 st3 : TlaState)
    (hpos : 0#32 < st.regs 2 2)
    (hfin : (st.regs 2 2 &&& 0x7FFFFFFF) < (0x7F800000 : Word))
    (h1 : TlaCmp.step st lsePosCmp = st1)
    (h2 : tlaAluStateStep? st1 lseAbsMask = some st2)
    (h3 : TlaCmp.step st2 lseFiniteCmp = st3) :
    (parseTlaCond lseFiniteJmp.predicate).taken st3 = true := by
  have hpos_holds : lsePosCmp.holds st = true := by
    rw [lsePosCmp_holds]
    exact decide_eq_true hpos
  have h1flags : st1.flags 3 0 = 1#32 := by
    rw [← h1, lsePosCmp_step]
    simp [hpos_holds, writeBank]
  have h1regs : st1.regs 2 2 = st.regs 2 2 := by
    rw [← h1]
    exact TlaCmp.step_regs st lsePosCmp 2 2
  obtain ⟨s2, hs2, hv2⟩ := lseAbsMask_value st1
  have hst2 : s2 = st2 := Option.some.inj (hs2.symm.trans h2)
  rw [hst2] at hv2
  have h2flags : st2.flags = st1.flags := lseAbsMask_frame st1 st2 h2
  have h2flag : st2.flags 3 0 = 1#32 := by
    rw [h2flags, h1flags]
  have hne : st2.flags 3 0 ≠ 0 := by
    rw [h2flag]
    decide
  have h2regs : st2.regs 2 1 = st.regs 2 2 &&& 0x7FFFFFFF := by
    rw [hv2, h1regs]
  have hfin_holds : lseFiniteCmp.holds st2 = true := by
    rw [lseFiniteCmp_holds, h2regs]
    exact decide_eq_true hfin
  have h3flags : st3.flags 3 0 = 1#32 := by
    rw [← h3, lseFiniteCmp_step st2 hne]
    simp [hfin_holds, writeBank]
  rw [lseFiniteJmp_cond]
  simp [TlaCond.taken, h3flags]

end IntelGpu
