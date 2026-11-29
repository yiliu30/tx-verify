-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaQGuard

@[expose] public section

/-!
# From the launch inputs to the Q guard

For the conformance launch (`num_heads_q = 1`, one batch head) the
FastDivmod branch at PC 29 is not taken. The prologue then writes the
scheduler Q block at PC 24/26, and PCs 27, 28 and 31 preserve `r1.14`.
PC 32 jumps to `_0_024` (PC 41), where stages 373's guard reads the block.
-/

namespace IntelGpu

/-- PC 24/26: `r1.14 = (gridY - 1) - blockY` as a word. -/
theorem fmhaQBlock_ofNat (y qBlocks : Nat) (hy : y < qBlocks)
    (hq : qBlocks < 2 ^ 32) :
    ~~~(BitVec.ofNat 32 y) + BitVec.ofNat 32 qBlocks =
      BitVec.ofNat 32 (qBlocks - 1 - y) := by
  have hyWord : y < 2 ^ 32 := by omega
  have hnot : ~~~(BitVec.ofNat 32 y) = BitVec.ofNat 32 (2 ^ 32 - 1 - y) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hnot, BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have harith : 2 ^ 32 - 1 - y + qBlocks = (qBlocks - 1 - y) + 2 ^ 32 := by omega
  rw [harith, Nat.add_mod_right, Nat.mod_eq_of_lt]
  omega

/-- PC 20: `(W) cmp (eq)f2.0 null r10.12 1:w`. -/
def fmhaHeadsCmp : TlaCmp :=
  ⟨"(W) cmp", ⟨16, 0, true⟩, "eq", 2, 0,
    .reg ⟨10, 0, 12, 0, 1, 0⟩, .imm 1 .w16⟩

/-- PC 29: `(W&~f2.0) jmpi _0_022`. -/
def fmhaHeadsJmp : TlaJmp := ⟨"(W&~f2.0) jmpi", "_0_022"⟩

/-- PC 32: `(W) jmpi _0_024`. -/
def fmhaPathAJmp : TlaJmp := ⟨"(W) jmpi", "_0_024"⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaHeadsCmp :
    (fmhaParsedAt 20).bind parseTlaCmpInstr = some fmhaHeadsCmp := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaHeadsJmp :
    (fmhaParsedAt 29).bind parseTlaJmpInstr = some fmhaHeadsJmp := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaPathAJmp :
    (fmhaParsedAt 32).bind parseTlaJmpInstr = some fmhaPathAJmp := by
  decide

theorem fmhaHeadsCmp_step (st : TlaState) :
    TlaCmp.step st fmhaHeadsCmp =
      { st with flags :=
          writeBank st.flags 2 0 (if fmhaHeadsCmp.holds st then 1 else 0) } := by
  have h : fmhaHeadsCmp.condFlag = none := by decide
  rw [TlaCmp.step_unconditional st fmhaHeadsCmp h]
  simp [fmhaHeadsCmp, TlaCmp.writeFlag]

theorem fmhaHeadsCmp_holds (st : TlaState) (h : st.regs 10 12 = 1#32) :
    fmhaHeadsCmp.holds st = true := by
  simp [fmhaHeadsCmp, TlaCmp.holds, TlaCmp.valL, TlaCmp.valR,
    readTlaSrcState, srcIndex, h]

theorem fmhaHeadsJmp_cond :
    parseTlaCond fmhaHeadsJmp.predicate = .flag 2 0 true := by
  decide

theorem fmhaHeadsJmp_not_taken (st : TlaState) (h : st.flags 2 0 ≠ 0) :
    (parseTlaCond fmhaHeadsJmp.predicate).taken st = false := by
  rw [fmhaHeadsJmp_cond]
  simp [TlaCond.taken]
  exact h

/-- PC 27: `macl r9.0 = r1.11 * r10.9`. -/
def fmhaDivMacl : TlaAlu :=
  ⟨.macl, ⟨1, 0, true⟩, .r ⟨9, 0, 0, 1, 1, 1⟩,
    .reg ⟨1, 0, 11, 0, 1, 0⟩, .reg ⟨10, 0, 9, 0, 1, 0⟩, none⟩

/-- PC 28: `add r1.13 = r6.7 - r9.0`. -/
def fmhaDivAdd : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨1, 0, 13, 1, 1, 1⟩,
    .reg ⟨6, 0, 7, 0, 1, 0⟩, .negReg ⟨9, 0, 0, 0, 1, 0⟩, none⟩

/-- PC 31: `mov r1.12 = r1.13`. -/
def fmhaDivMov : TlaMov :=
  ⟨⟨1, 0, true⟩, .reg ⟨1, 0, 12, 1, 1, 1⟩, .reg ⟨1, 0, 13, 0, 1, 0⟩⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaDivMacl :
    (fmhaParsedAt 27).bind parseTlaAluInstr = some fmhaDivMacl := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaDivAdd :
    (fmhaParsedAt 28).bind parseTlaAluInstr = some fmhaDivAdd := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaDivMov :
    (fmhaParsedAt 31).bind parseTlaMovInstr = some fmhaDivMov := by
  decide

/-- PC 27 does not touch `r1.14`. -/
theorem fmhaDivMacl_frame (st st' : TlaState)
    (h : tlaAluStateStep? st fmhaDivMacl = some st') :
    st'.regs 1 14 = st.regs 1 14 := by
  unfold tlaAluStateStep? at h
  simp [fmhaDivMacl, tlaAluFun, writeTlaMasked, Exec.laneActive] at h
  cases h
  simp [writeTlaMasked, Exec.laneActive]

/-- PC 28 does not touch `r1.14`. -/
theorem fmhaDivAdd_frame (st st' : TlaState)
    (h : tlaAluStateStep? st fmhaDivAdd = some st') :
    st'.regs 1 14 = st.regs 1 14 := by
  unfold tlaAluStateStep? at h
  simp [fmhaDivAdd, tlaAluFun, writeTlaMasked, Exec.laneActive] at h
  cases h
  simp [writeTlaMasked, Exec.laneActive, BitVec.sub_eq_add_neg]

/-- PC 31 does not touch `r1.14`. -/
theorem fmhaDivMov_frame (st : TlaState) :
    (tlaMovStep st.regs fmhaDivMov) 1 14 = st.regs 1 14 := by
  unfold tlaMovStep
  simp [fmhaDivMov, writeTlaMasked, Exec.laneActive]

/-- The launch inputs for the one-head conformance instance. -/
structure FmhaQBlockInputs (st : TlaState) (qBlocks seqLenQo y : Nat) : Prop where
  blockYWord : st.regs 6 6 = BitVec.ofNat 32 y
  gridYWord : st.regs 10 7 = BitVec.ofNat 32 qBlocks
  seqLenQoWord : st.regs 2 5 = BitVec.ofNat 32 seqLenQo
  numHeadsQWord : st.regs 10 12 = 1#32
  blockYLt : y < qBlocks
  qBlocksEq : qBlocks = (seqLenQo + 255) / 256
  seqLenQoBound : seqLenQo < 2 ^ 32

/-- PC 32 lands on `_0_024` (PC 41). -/
theorem fmhaPathAJmp_target : fmhaLabelPc "_0_024" = some 41 := by
  decide

/-- The PC-29 jump is not taken for a one-head launch. -/
theorem fmhaHeads_pathA (st st1 : TlaState)
    (h20 : TlaCmp.step st fmhaHeadsCmp = st1)
    (h : st.regs 10 12 = 1#32) :
    (parseTlaCond fmhaHeadsJmp.predicate).taken st1 = false := by
  have hholds : fmhaHeadsCmp.holds st = true := fmhaHeadsCmp_holds st h
  have hflag : st1.flags 2 0 ≠ 0 := by
    rw [← h20, fmhaHeadsCmp_step]
    simp [hholds, writeBank]
  exact fmhaHeadsJmp_not_taken st1 hflag

/-- PCs 24/26 write the scheduler Q block, and PCs 27/28 preserve it. -/
theorem fmhaQBlock_from_inputs (st st1 st2 st3 st4 st5 : TlaState)
    (qBlocks seqLenQo y : Nat) (hin : FmhaQBlockInputs st qBlocks seqLenQo y)
    (h20 : TlaCmp.step st fmhaHeadsCmp = st1)
    (h24 : tlaAluStateStep? st1 fmhaCounterNot = some st2)
    (h26 : tlaAluStateStep? st2 fmhaBoundAdd = some st3)
    (h27 : tlaAluStateStep? st3 fmhaDivMacl = some st4)
    (h28 : tlaAluStateStep? st4 fmhaDivAdd = some st5) :
    st5.regs 1 14 = BitVec.ofNat 32 (qBlocks - 1 - y) := by
  have hseq : seqLenQo < 2 ^ 32 := hin.seqLenQoBound
  have hq : qBlocks < 2 ^ 32 := by
    rw [hin.qBlocksEq, Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
    omega
  have h66 : st1.regs 6 6 = st.regs 6 6 := by
    rw [← h20, fmhaHeadsCmp_step]
  have h107 : st1.regs 10 7 = st.regs 10 7 := by
    rw [← h20, fmhaHeadsCmp_step]
  have hb : st3.regs 1 14 = ~~~ (st1.regs 6 6) + st1.regs 10 7 :=
    fmhaCounterBound_first st1 st2 st3 h24 h26
  have hval : st3.regs 1 14 = BitVec.ofNat 32 (qBlocks - 1 - y) := by
    rw [hb, h66, h107, hin.blockYWord, hin.gridYWord,
      fmhaQBlock_ofNat y qBlocks hin.blockYLt hq]
  have f27 : st4.regs 1 14 = st3.regs 1 14 := fmhaDivMacl_frame st3 st4 h27
  have f28 : st5.regs 1 14 = st4.regs 1 14 := fmhaDivAdd_frame st4 st5 h28
  rw [f28, f27, hval]

/-- The path-A moves preserve `r10.7` and `r2.5` on the way to PC 41. -/
theorem fmhaPathA_inputs_frame (st st1 st2 st3 st4 st5 st6 : TlaState)
    (h20 : TlaCmp.step st fmhaHeadsCmp = st1)
    (h24 : tlaAluStateStep? st1 fmhaCounterNot = some st2)
    (h26 : tlaAluStateStep? st2 fmhaBoundAdd = some st3)
    (h27 : tlaAluStateStep? st3 fmhaDivMacl = some st4)
    (h28 : tlaAluStateStep? st4 fmhaDivAdd = some st5)
    (h31 : st6.regs = tlaMovStep st5.regs fmhaDivMov) :
    st6.regs 10 7 = st.regs 10 7 ∧ st6.regs 2 5 = st.regs 2 5 := by
  have g24a : st2.regs 10 7 = st1.regs 10 7 := by
    unfold tlaAluStateStep? at h24
    simp [fmhaCounterNot, tlaAluFun, writeTlaMasked, Exec.laneActive] at h24
    cases h24
    simp [writeTlaMasked, Exec.laneActive]
  have g24b : st2.regs 2 5 = st1.regs 2 5 := by
    unfold tlaAluStateStep? at h24
    simp [fmhaCounterNot, tlaAluFun, writeTlaMasked, Exec.laneActive] at h24
    cases h24
    simp [writeTlaMasked, Exec.laneActive]
  have g26a : st3.regs 10 7 = st2.regs 10 7 := by
    unfold tlaAluStateStep? at h26
    simp [fmhaBoundAdd, tlaAluFun, writeTlaMasked, Exec.laneActive] at h26
    cases h26
    simp [writeTlaMasked, Exec.laneActive]
  have g26b : st3.regs 2 5 = st2.regs 2 5 := by
    unfold tlaAluStateStep? at h26
    simp [fmhaBoundAdd, tlaAluFun, writeTlaMasked, Exec.laneActive] at h26
    cases h26
    simp [writeTlaMasked, Exec.laneActive]
  have g27a : st4.regs 10 7 = st3.regs 10 7 := by
    unfold tlaAluStateStep? at h27
    simp [fmhaDivMacl, tlaAluFun, writeTlaMasked, Exec.laneActive] at h27
    cases h27
    simp [writeTlaMasked, Exec.laneActive]
  have g27b : st4.regs 2 5 = st3.regs 2 5 := by
    unfold tlaAluStateStep? at h27
    simp [fmhaDivMacl, tlaAluFun, writeTlaMasked, Exec.laneActive] at h27
    cases h27
    simp [writeTlaMasked, Exec.laneActive]
  have g28a : st5.regs 10 7 = st4.regs 10 7 := by
    unfold tlaAluStateStep? at h28
    simp [fmhaDivAdd, tlaAluFun, writeTlaMasked, Exec.laneActive] at h28
    cases h28
    simp [writeTlaMasked, Exec.laneActive]
  have g28b : st5.regs 2 5 = st4.regs 2 5 := by
    unfold tlaAluStateStep? at h28
    simp [fmhaDivAdd, tlaAluFun, writeTlaMasked, Exec.laneActive] at h28
    cases h28
    simp [writeTlaMasked, Exec.laneActive]
  have g31 : st6.regs 10 7 = st5.regs 10 7 := by
    rw [h31]
    exact tlaMovStep_frame st5.regs ⟨1, 0, true⟩ ⟨1, 0, 12, 1, 1, 1⟩
      (.reg ⟨1, 0, 13, 0, 1, 0⟩) 10 7 (by decide)
  have g31b : st6.regs 2 5 = st5.regs 2 5 := by
    rw [h31]
    exact tlaMovStep_frame st5.regs ⟨1, 0, true⟩ ⟨1, 0, 12, 1, 1, 1⟩
      (.reg ⟨1, 0, 13, 0, 1, 0⟩) 2 5 (by decide)
  have e20a : st1.regs 10 7 = st.regs 10 7 := by
    rw [← h20, fmhaHeadsCmp_step]
  have e20b : st1.regs 2 5 = st.regs 2 5 := by
    rw [← h20, fmhaHeadsCmp_step]
  exact ⟨g31.trans (g28a.trans (g27a.trans (g26a.trans (g24a.trans e20a)))),
    g31b.trans (g28b.trans (g27b.trans (g26b.trans (g24b.trans e20b))))⟩

/-- From the one-head launch inputs, the prologue and path A reach the Q
guard, which passes. -/
theorem fmhaQGuard_from_inputs
    (st st1 st2 st3 st4 st5 st6 st7 st8 : TlaState)
    (qBlocks seqLenQo y : Nat) (hin : FmhaQBlockInputs st qBlocks seqLenQo y)
    (h20 : TlaCmp.step st fmhaHeadsCmp = st1)
    (h24 : tlaAluStateStep? st1 fmhaCounterNot = some st2)
    (h26 : tlaAluStateStep? st2 fmhaBoundAdd = some st3)
    (h27 : tlaAluStateStep? st3 fmhaDivMacl = some st4)
    (h28 : tlaAluStateStep? st4 fmhaDivAdd = some st5)
    (h31 : st6.regs = tlaMovStep st5.regs fmhaDivMov)
    (h42 : tlaAluStateStep? st6 fmhaQGuardShift = some st7)
    (h43 : TlaCmp.step st7 fmhaQGuardCmp = st8) :
    st8.flags 1 1 ≠ 0 ∧
      (parseTlaCond fmhaQGuardJmp.predicate).taken st8 = false := by
  have hblock := fmhaQBlock_from_inputs st st1 st2 st3 st4 st5
    qBlocks seqLenQo y hin h20 h24 h26 h27 h28
  have h14 : st6.regs 1 14 = BitVec.ofNat 32 (qBlocks - 1 - y) := by
    rw [h31]
    rw [fmhaDivMov_frame st5, hblock]
  have hframe := fmhaPathA_inputs_frame st st1 st2 st3 st4 st5 st6
    h20 h24 h26 h27 h28 h31
  have hy : y < qBlocks := hin.blockYLt
  have hguard : FmhaQGuardInputs st6 (qBlocks - 1 - y) qBlocks seqLenQo :=
    ⟨h14, hframe.1.trans hin.gridYWord, hframe.2.trans hin.seqLenQoWord,
      by omega, hin.qBlocksEq, hin.seqLenQoBound⟩
  exact fmhaQGuard_passes st6 st7 st8 (qBlocks - 1 - y) qBlocks seqLenQo
    hguard h42 h43

end IntelGpu
