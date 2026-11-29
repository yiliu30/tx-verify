-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaZeroFillRun

@[expose] public section

/-!
# The masked-score select

PC 1169 compares the mask coordinate and PC 1170 selects the score or
minus infinity. The `(f3.1) sel` is an outer-predicate select, so a set flag
keeps `r2.2` and a clear flag writes `0xFF800000`.
-/

namespace IntelGpu

/-- PC 1169: `cmp (lt)f3.1 null r4.0 r2.6`. -/
def fmhaMaskCmp : TlaCmp :=
  ⟨"", ⟨16, 0, true⟩, "lt", 3, 1,
    .reg ⟨4, 0, 0, 1, 1, 0⟩, .reg ⟨2, 0, 6, 0, 1, 0⟩⟩

/-- PC 1170: `(f3.1) sel acc0.0 = r2.2 : 0xFF800000`. -/
def fmhaMaskSel : TlaSel :=
  ⟨"(f3.1)", ⟨16, 0, true⟩, "", .acc 0 0,
    .src (.reg ⟨2, 0, 2, 0, 1, 0⟩), .src (.imm 4286578688 .d32)⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaMaskCmp :
    (fmhaParsedAt 1169).bind parseTlaCmpInstr = some fmhaMaskCmp := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaMaskSel :
    (fmhaParsedAt 1170).bind parseTlaSelInstr = some fmhaMaskSel := by
  decide

theorem fmhaMaskCmp_holds (st : TlaState) :
    fmhaMaskCmp.holds st = decide (st.regs 4 0 < st.regs 2 6) := by
  simp [fmhaMaskCmp, TlaCmp.holds, TlaCmp.valL, TlaCmp.valR,
    readTlaSrcState, srcIndex]

theorem fmhaMaskCmp_step (st : TlaState) :
    TlaCmp.step st fmhaMaskCmp =
      { st with flags :=
          writeBank st.flags 3 1 (if fmhaMaskCmp.holds st then 1 else 0) } := by
  have h : fmhaMaskCmp.condFlag = none := by decide
  rw [TlaCmp.step_unconditional st fmhaMaskCmp h]
  simp [fmhaMaskCmp, TlaCmp.writeFlag]

theorem fmhaMaskSel_fused : fmhaMaskSel.fusedCmp? = none := by
  decide

theorem fmhaMaskSel_flag : fmhaMaskSel.flag? = some (3, 1) := by
  decide

/-- A set mask flag keeps the score. -/
theorem fmhaMaskSel_keep (st : TlaState) (h : st.flags 3 1 ≠ 0) :
    (fmhaMaskSel.step st).acc 0 0 = st.regs 2 2 := by
  have hv : fmhaMaskSel.value st 0 = st.regs 2 2 :=
    tlaSelStep_true st fmhaMaskSel 3 1 fmhaMaskSel_fused fmhaMaskSel_flag h 0
  change writeBank st.acc 0 0 (fmhaMaskSel.value st 0) 0 0 = st.regs 2 2
  rw [hv]
  simp [writeBank]

/-- A clear mask flag writes minus infinity. -/
theorem fmhaMaskSel_kill (st : TlaState) (h : st.flags 3 1 = 0) :
    (fmhaMaskSel.step st).acc 0 0 = 4286578688 := by
  have hv : fmhaMaskSel.value st 0 = 4286578688 :=
    tlaSelStep_false st fmhaMaskSel 3 1 fmhaMaskSel_fused fmhaMaskSel_flag h 0
  change writeBank st.acc 0 0 (fmhaMaskSel.value st 0) 0 0 = (4286578688 : Word)
  rw [hv]
  simp [writeBank]

/-- After PC 1169, a true comparison keeps the score at PC 1170. -/
theorem fmhaMask_keep (st st' : TlaState)
    (hcmp : TlaCmp.step st fmhaMaskCmp = st')
    (h : fmhaMaskCmp.holds st = true) :
    (fmhaMaskSel.step st').acc 0 0 = st.regs 2 2 := by
  have hflag : st'.flags 3 1 ≠ 0 := by
    rw [← hcmp, fmhaMaskCmp_step]
    simp [h, writeBank]
  have hr : st'.regs 2 2 = st.regs 2 2 := by
    rw [← hcmp, fmhaMaskCmp_step]
  rw [fmhaMaskSel_keep st' hflag, hr]

/-- After PC 1169, a false comparison writes minus infinity at PC 1170. -/
theorem fmhaMask_kill (st st' : TlaState)
    (hcmp : TlaCmp.step st fmhaMaskCmp = st')
    (h : fmhaMaskCmp.holds st = false) :
    (fmhaMaskSel.step st').acc 0 0 = 4286578688 := by
  have hflag : st'.flags 3 1 = 0 := by
    rw [← hcmp, fmhaMaskCmp_step]
    simp [h, writeBank]
  exact fmhaMaskSel_kill st' hflag

end IntelGpu
