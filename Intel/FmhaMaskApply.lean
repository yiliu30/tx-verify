-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaMask

@[expose] public section

/-!
# The mask broadcast

PCs 1171-1202 apply the per-lane masked score to 32 score registers with
`sel (lt)f0.0 rX rX acc0.0`. The fused `lt` select is the minimum, so each
register becomes `min(score, maskedScore)`.
-/

namespace IntelGpu

/-- The mask-broadcast select form for a destination register. -/
def fmhaMaskApplySel (reg : Nat) : TlaSel :=
  ⟨"", ⟨16, 0, true⟩, "(lt)f0.0", .r ⟨reg, 0, 0, 1, 1, 1⟩,
    .src (.reg ⟨reg, 0, 0, 1, 1, 0⟩), .acc 0 0⟩

/-- The destination register of a mask-broadcast select, if the statement is one. -/
def fmhaMaskApplyReg (i : TlaInstr) : Option Nat :=
  match parseTlaSelInstr i with
  | some s =>
      match s.predOp, s.cond, s.dst, s.src1, s.src2 with
      | "", "(lt)f0.0", .r g, .src (.reg _), .acc 0 0 => some g.num
      | _, _, _, _, _ => none
  | none => none

/-- The mask-broadcast destinations in PC 1171-1202. -/
def fmhaMaskApplyRegs : List Nat :=
  (List.range 74).filter (fun r =>
    ((fmhaPrefillPc.filter (fun p => 1171 ≤ p.1 ∧ p.1 ≤ 1202)).filterMap
      (fun p => fmhaMaskApplyReg p.2)).contains r)

set_option maxRecDepth 1000000 in
/-- 32 score registers are masked. -/
theorem fmhaMaskApply_count :
    ((fmhaPrefillPc.filter (fun p => 1171 ≤ p.1 ∧ p.1 ≤ 1202)).filterMap
      (fun p => fmhaMaskApplyReg p.2)).length = 32 := by
  decide

set_option maxRecDepth 1000000 in
/-- They are exactly `r42`-`r73`. -/
theorem fmhaMaskApply_regs :
    fmhaMaskApplyRegs = (List.range 32).map (fun i => 42 + i) := by
  decide

set_option maxRecDepth 1000000 in
/-- PC 1171 is the first mask-broadcast select (`r66`). -/
theorem parseFmhaMaskApply :
    (fmhaParsedAt 1171).bind parseTlaSelInstr = some (fmhaMaskApplySel 66) := by
  decide

theorem fmhaMaskApplySel_fused (reg : Nat) :
    (fmhaMaskApplySel reg).fusedCmp? = some "lt" := by
  have h : parseCmpFlag "(lt)f0.0" = some ("lt", 0, 0) := by decide
  simp [fmhaMaskApplySel, TlaSel.fusedCmp?, h]

/-- The minimum branch keeps the score. -/
theorem fmhaMaskApplySel_keep (st : TlaState) (reg : Nat)
    (h : (st.regs reg 0).toInt ≤ (st.acc 0 0).toInt) :
    (fmhaMaskApplySel reg).value st 0 = st.regs reg 0 := by
  by_cases hlt : (st.regs reg 0).toInt < (st.acc 0 0).toInt
  · apply tlaSelStep_fused_lt st (fmhaMaskApplySel reg) 0
      (fmhaMaskApplySel_fused reg)
    simpa [fmhaMaskApplySel, readSelSrc, readTlaSrcState, srcIndex] using hlt
  · have hge : (st.acc 0 0).toInt ≤ (st.regs reg 0).toInt := by omega
    have hv : (fmhaMaskApplySel reg).value st 0 = st.acc 0 0 := by
      apply tlaSelStep_fused_lt_false st (fmhaMaskApplySel reg) 0
        (fmhaMaskApplySel_fused reg)
      simpa [fmhaMaskApplySel, readSelSrc, readTlaSrcState, srcIndex] using hge
    have hword : st.acc 0 0 = st.regs reg 0 := by
      apply BitVec.toInt_inj.mp
      omega
    rw [hv, hword]

/-- The other branch keeps the masked score. -/
theorem fmhaMaskApplySel_takeMask (st : TlaState) (reg : Nat)
    (h : (st.acc 0 0).toInt ≤ (st.regs reg 0).toInt) :
    (fmhaMaskApplySel reg).value st 0 = st.acc 0 0 := by
  by_cases hlt : (st.acc 0 0).toInt < (st.regs reg 0).toInt
  · have hv := tlaSelStep_fused_lt_false st (fmhaMaskApplySel reg) 0
      (fmhaMaskApplySel_fused reg) (Int.le_of_lt hlt)
    rw [hv]
    simp [fmhaMaskApplySel, readSelSrc, readTlaSrcState, srcIndex]
  · have hge : (st.acc 0 0).toInt ≤ (st.regs reg 0).toInt := by omega
    have hv := tlaSelStep_fused_lt_false st (fmhaMaskApplySel reg) 0
      (fmhaMaskApplySel_fused reg) hge
    rw [hv]
    simp [fmhaMaskApplySel, readSelSrc, readTlaSrcState, srcIndex]

/-- The select writes the minimum into `rX.0`. -/
theorem fmhaMaskApplySel_step (st : TlaState) (reg : Nat)
    (h : (st.regs reg 0).toInt ≤ (st.acc 0 0).toInt) :
    ((fmhaMaskApplySel reg).step st).regs reg 0 = st.regs reg 0 := by
  have hv : TlaSel.value st (fmhaMaskApplySel reg) 0 = st.regs reg 0 :=
    fmhaMaskApplySel_keep st reg h
  change writeTlaMasked st.regs ⟨reg, 0, 0, 1, 1, 1⟩ ⟨16, 0, true⟩
    (TlaSel.value st (fmhaMaskApplySel reg)) reg 0 = st.regs reg 0
  simp [writeTlaMasked, Exec.laneActive, hv]

end IntelGpu
