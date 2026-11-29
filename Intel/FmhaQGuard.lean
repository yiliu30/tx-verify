-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLaunchEntry
public import Intel.FmhaLoop

@[expose] public section

/-!
# The Q-tile early guard

PC 42 shifts the scheduler's Q-block index into `r1.15`; PC 43 compares it
with `seq_len_qo`; PC 44 jumps to `_0_025` when the guard fails. For a valid
Individual coordinate, `qBlock < ceil(seq_len_qo / 256)`, so
`qBlock * 256 < seq_len_qo`: the comparison sets `f1.1` and the jump is not
taken, leaving the body at `_0_026` (PC 45).
-/

namespace IntelGpu

/-- PC 42: `r1.15 = r1.14 << 8`. -/
def fmhaQGuardShift : TlaAlu :=
  ⟨.shl, ⟨1, 0, true⟩, .r ⟨1, 0, 15, 1, 1, 1⟩,
    .reg ⟨1, 0, 14, 0, 1, 0⟩, .imm 8 .w16, none⟩

/-- PC 43: `(W) cmp (lt)f1.1 null r1.15:ud r2.5:ud`. -/
def fmhaQGuardCmp : TlaCmp :=
  ⟨"(W) cmp", ⟨16, 0, true⟩, "lt", 1, 1,
    .reg ⟨1, 0, 15, 0, 1, 0⟩, .reg ⟨2, 0, 5, 0, 1, 0⟩⟩

/-- PC 44: `(W&~f1.1) jmpi _0_025`. -/
def fmhaQGuardJmp : TlaJmp := ⟨"(W&~f1.1) jmpi", "_0_025"⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaQGuardShift :
    (fmhaParsedAt 42).bind parseTlaAluInstr = some fmhaQGuardShift := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaQGuardCmp :
    (fmhaParsedAt 43).bind parseTlaCmpInstr = some fmhaQGuardCmp := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaQGuardJmp :
    (fmhaParsedAt 44).bind parseTlaJmpInstr = some fmhaQGuardJmp := by
  decide

/-- A left shift of a word-sized `ofNat`. -/
theorem fmhaWordShiftLeft_ofNat (q : Nat) (hq : q * 256 < 2 ^ 32) :
    BitVec.ofNat 32 q <<< 8 = BitVec.ofNat 32 (q * 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  have hp : 2 ^ 8 = 256 := by decide
  rw [hp]
  have hq' : q < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hq', Nat.mod_eq_of_lt hq]

/-- `qBlock < ceil(seq / 256)` implies `qBlock * 256 < seq`. -/
theorem fmhaQBlock_mul_lt (seq qBlock : Nat)
    (h : qBlock < (seq + 255) / 256) : qBlock * 256 < seq := by
  rw [Nat.lt_div_iff_mul_lt (by decide : 0 < 256)] at h
  omega

/-- The Q-guard inputs: the scheduler's Q block, the grid Y size and the Q
sequence length, with the scheduler bound. -/
structure FmhaQGuardInputs (st : TlaState) (qBlock qBlocks seqLenQo : Nat) : Prop where
  qBlockWord : st.regs 1 14 = BitVec.ofNat 32 qBlock
  qBlocksWord : st.regs 10 7 = BitVec.ofNat 32 qBlocks
  seqLenQoWord : st.regs 2 5 = BitVec.ofNat 32 seqLenQo
  qBlockLt : qBlock < qBlocks
  qBlocksEq : qBlocks = (seqLenQo + 255) / 256
  seqLenQoBound : seqLenQo < 2 ^ 32

theorem fmhaQGuardShift_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaQGuardShift = some st' ∧
      st'.regs 1 15 = st.regs 1 14 <<< 8 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaQGuardShift, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem fmhaQGuardCmp_holds (st : TlaState) :
    fmhaQGuardCmp.holds st = decide (st.regs 1 15 < st.regs 2 5) := by
  simp [fmhaQGuardCmp, TlaCmp.holds, TlaCmp.valL, TlaCmp.valR,
    readTlaSrcState, srcIndex]

theorem fmhaQGuardCmp_step (st : TlaState) :
    TlaCmp.step st fmhaQGuardCmp =
      { st with flags :=
          writeBank st.flags 1 1 (if fmhaQGuardCmp.holds st then 1 else 0) } := by
  have h : fmhaQGuardCmp.condFlag = none := by decide
  rw [TlaCmp.step_unconditional st fmhaQGuardCmp h]
  simp [fmhaQGuardCmp, TlaCmp.writeFlag]

theorem fmhaQGuardJmp_cond :
    parseTlaCond fmhaQGuardJmp.predicate = .flag 1 1 true := by
  decide

theorem fmhaQGuardJmp_not_taken (st : TlaState) (h : st.flags 1 1 ≠ 0) :
    (parseTlaCond fmhaQGuardJmp.predicate).taken st = false := by
  rw [fmhaQGuardJmp_cond]
  simp [TlaCond.taken]
  exact h

set_option maxRecDepth 1000000 in
/-- The guard target `_0_025` is PC 1957; the body label `_0_026` is PC 45. -/
theorem fmhaQGuard_targets :
    fmhaLabelPc "_0_025" = some 1957 ∧ fmhaLabelPc "_0_026" = some 45 := by
  constructor <;> decide

/-- The Q-block in `r1.14` passes the early guard: the comparison sets
`f1.1` and the `_0_025` jump is not taken. -/
theorem fmhaQGuard_passes (st st1 st2 : TlaState)
    (qBlock qBlocks seqLenQo : Nat)
    (hin : FmhaQGuardInputs st qBlock qBlocks seqLenQo)
    (h42 : tlaAluStateStep? st fmhaQGuardShift = some st1)
    (h43 : TlaCmp.step st1 fmhaQGuardCmp = st2) :
    st2.flags 1 1 ≠ 0 ∧
      (parseTlaCond fmhaQGuardJmp.predicate).taken st2 = false := by
  have hqBlocks : qBlock < (seqLenQo + 255) / 256 := by
    rw [← hin.qBlocksEq]
    exact hin.qBlockLt
  have hmul : qBlock * 256 < seqLenQo := fmhaQBlock_mul_lt seqLenQo qBlock hqBlocks
  have hseq : seqLenQo < 2 ^ 32 := hin.seqLenQoBound
  have hqBound : qBlock * 256 < 2 ^ 32 := by omega
  have hshift : st1.regs 1 15 = BitVec.ofNat 32 (qBlock * 256) := by
    obtain ⟨s', hs', hv⟩ := fmhaQGuardShift_value st
    rw [h42] at hs'
    cases hs'
    rw [hv, hin.qBlockWord, fmhaWordShiftLeft_ofNat qBlock hqBound]
  have h25 : st1.regs 2 5 = st.regs 2 5 := by
    unfold tlaAluStateStep? at h42
    simp [fmhaQGuardShift, tlaAluFun, writeTlaMasked, Exec.laneActive] at h42
    cases h42
    simp [writeTlaMasked, Exec.laneActive]
  have hlt : st1.regs 1 15 < st1.regs 2 5 := by
    rw [hshift, h25, hin.seqLenQoWord]
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hqBound, Nat.mod_eq_of_lt hseq]
    exact hmul
  have hholds : fmhaQGuardCmp.holds st1 = true := by
    rw [fmhaQGuardCmp_holds]
    exact decide_eq_true hlt
  have hflag : st2.flags 1 1 ≠ 0 := by
    rw [← h43, fmhaQGuardCmp_step]
    simp [hholds, writeBank]
  exact ⟨hflag, fmhaQGuardJmp_not_taken st2 hflag⟩

end IntelGpu
