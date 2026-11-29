-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaMaskApply

@[expose] public section

/-!
# The row max and running max

PC 1266 reduces the re-packed score pairs into the row max in `acc0.0`, and
PC 1268 updates the running max in `r4.0` with `max(r251, acc0)`. The fused
`ge` select is the maximum.
-/

namespace IntelGpu

/-- PC 1266: `(W) sel (ge)f0.0 acc0.0 = max(r7, r4)`. -/
def fmhaRowMaxSel : TlaSel :=
  ⟨"(W)", ⟨16, 0, true⟩, "(ge)f0.0", .acc 0 0,
    .src (.reg ⟨7, 0, 0, 1, 1, 0⟩), .src (.reg ⟨4, 0, 0, 1, 1, 0⟩)⟩

/-- PC 1268: `sel (ge)f0.0 r4.0 = max(r251, acc0)`. -/
def fmhaRunningMaxSel : TlaSel :=
  ⟨"", ⟨16, 0, true⟩, "(ge)f0.0", .r ⟨4, 0, 0, 1, 1, 1⟩,
    .src (.reg ⟨251, 0, 0, 1, 1, 0⟩), .acc 0 0⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaRowMaxSel :
    (fmhaParsedAt 1266).bind parseTlaSelInstr = some fmhaRowMaxSel := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaRunningMaxSel :
    (fmhaParsedAt 1268).bind parseTlaSelInstr = some fmhaRunningMaxSel := by
  decide

theorem fmhaRowMaxSel_fused : fmhaRowMaxSel.fusedCmp? = some "ge" := by decide

theorem fmhaRunningMaxSel_fused : fmhaRunningMaxSel.fusedCmp? = some "ge" := by
  decide

/-- The row-max select returns `r7` when it is at least `r4`. -/
theorem fmhaRowMaxSel_ge (st : TlaState)
    (h : (st.regs 7 0).toInt ≥ (st.regs 4 0).toInt) :
    TlaSel.value st fmhaRowMaxSel 0 = st.regs 7 0 := by
  apply tlaSelStep_fused_ge st fmhaRowMaxSel 0 fmhaRowMaxSel_fused
  simpa [fmhaRowMaxSel, readSelSrc, readTlaSrcState, srcIndex] using h

/-- Otherwise it returns `r4`. -/
theorem fmhaRowMaxSel_lt (st : TlaState)
    (h : (st.regs 4 0).toInt > (st.regs 7 0).toInt) :
    TlaSel.value st fmhaRowMaxSel 0 = st.regs 4 0 := by
  have hv := tlaSelStep_fused_ge_false st fmhaRowMaxSel 0
    fmhaRowMaxSel_fused (by simpa [fmhaRowMaxSel, readSelSrc, readTlaSrcState, srcIndex] using h)
  simpa [fmhaRowMaxSel, readSelSrc, readTlaSrcState, srcIndex] using hv

/-- The running-max select returns `r251` when it is at least `acc0`. -/
theorem fmhaRunningMaxSel_ge (st : TlaState)
    (h : (st.regs 251 0).toInt ≥ (st.acc 0 0).toInt) :
    TlaSel.value st fmhaRunningMaxSel 0 = st.regs 251 0 := by
  apply tlaSelStep_fused_ge st fmhaRunningMaxSel 0 fmhaRunningMaxSel_fused
  simpa [fmhaRunningMaxSel, readSelSrc, readTlaSrcState, srcIndex] using h

/-- Otherwise it returns `acc0`. -/
theorem fmhaRunningMaxSel_lt (st : TlaState)
    (h : (st.acc 0 0).toInt > (st.regs 251 0).toInt) :
    TlaSel.value st fmhaRunningMaxSel 0 = st.acc 0 0 := by
  have h' : (readSelSrc st fmhaRunningMaxSel.src2 0).toInt >
      (readSelSrc st fmhaRunningMaxSel.src1 0).toInt := by
    simpa [fmhaRunningMaxSel, readSelSrc, readTlaSrcState, srcIndex] using h
  have hv := tlaSelStep_fused_ge_false st fmhaRunningMaxSel 0
    fmhaRunningMaxSel_fused h'
  simpa [fmhaRunningMaxSel, readSelSrc, readTlaSrcState, srcIndex] using hv

/-- The row max is written to `acc0.0`. -/
theorem fmhaRowMaxSel_step (st : TlaState)
    (h : (st.regs 7 0).toInt ≥ (st.regs 4 0).toInt) :
    (fmhaRowMaxSel.step st).acc 0 0 = st.regs 7 0 := by
  have hv : TlaSel.value st fmhaRowMaxSel 0 = st.regs 7 0 := fmhaRowMaxSel_ge st h
  change writeBank st.acc 0 0 (TlaSel.value st fmhaRowMaxSel 0) 0 0 = st.regs 7 0
  rw [hv]
  simp [writeBank]

/-- The running max is written to `r4.0`. -/
theorem fmhaRunningMaxSel_step (st : TlaState)
    (h : (st.regs 251 0).toInt ≥ (st.acc 0 0).toInt) :
    (fmhaRunningMaxSel.step st).regs 4 0 = st.regs 251 0 := by
  have hv : TlaSel.value st fmhaRunningMaxSel 0 = st.regs 251 0 :=
    fmhaRunningMaxSel_ge st h
  change (writeTlaMasked st.regs ⟨4, 0, 0, 1, 1, 1⟩ ⟨16, 0, true⟩
    (TlaSel.value st fmhaRunningMaxSel)) 4 0 = st.regs 251 0
  simp [writeTlaMasked, Exec.laneActive, hv]

/-- The destination register of a pair-wise `(ge)` select, if the statement is one. -/
def fmhaPairMaxReg (i : TlaInstr) : Option Nat :=
  match parseTlaSelInstr i with
  | some s =>
      match s.cond, s.dst, s.src1, s.src2 with
      | "(ge)f0.0", .r g, .src (.reg _), .src (.reg _) =>
          if 26 ≤ g.num ∧ g.num ≤ 41 then some g.num else none
      | _, _, _, _ => none
  | none => none

/-- The pair-max destinations in PC 1204-1236. -/
def fmhaPairMaxRegs : List Nat :=
  (List.range 42).filter (fun r =>
    ((fmhaPrefillPc.filter (fun p => 1204 ≤ p.1 ∧ p.1 ≤ 1236)).filterMap
      (fun p => fmhaPairMaxReg p.2)).contains r)

set_option maxRecDepth 1000000 in
/-- The first reduction stage has 16 pair-max selects. -/
theorem fmhaPairMax_count :
    ((fmhaPrefillPc.filter (fun p => 1204 ≤ p.1 ∧ p.1 ≤ 1236)).filterMap
      (fun p => fmhaPairMaxReg p.2)).length = 16 := by
  decide

set_option maxRecDepth 1000000 in
/-- They target `r26`-`r41`. -/
theorem fmhaPairMax_regs :
    fmhaPairMaxRegs = (List.range 16).map (fun i => 26 + i) := by
  decide

end IntelGpu
