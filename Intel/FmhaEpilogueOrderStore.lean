-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueWindowRun
public import Intel.FmhaEpilogueMulRun
public import Intel.FmhaEpilogueStoreAsm
public import Intel.FmhaEpilogueFirstWindow
public import Intel.FmhaEpilogueSecondWindow

@[expose] public section

/-!
# The first window store in program order

The actual program order runs the first window's eight muls (PCs
1777-1784), then the first two muls of the second window (PCs 1785-1786),
then the store at PC 1787. `firstWindowProgramRun` proves the interleaved
run still yields the verified `fp32Mul` values in `r218..r225`, and
`firstWindowProgramStore` proves the store at PC 1787 writes tile values
within half an ulp of those products.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
theorem firstNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 0).take 8 = firstNormEntries := by
  decide

theorem firstNormEntries_mem : ∀ e ∈ firstNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [firstNormEntries_eq_table]

theorem windowFrame_mul_ne (m m' : TlaFullMachine) (ctl : TlaCtl) (pc : Nat)
    (a : TlaAlu) (d : Grf) (ha : parseTlaAluPlain (fmhaInstrAt pc) = some a)
    (hd : a.dst = .r d)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl))
    {r : Nat} (hne : r ≠ d.num) :
    m'.state.regs r = m.state.regs r := by
  rw [fmhaEpilogueStep_alu m _ a ha] at h
  cases hstep : tlaAluFloatStateStep? fp32AluModel m.state a with
  | none => simp [hstep] at h
  | some st =>
      simp [hstep] at h
      obtain ⟨rfl, rfl⟩ := h
      exact tlaAluFloatStateStep?_frame fp32AluModel m.state st a d hd hstep hne

def w1Prefix : List Nat := [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784]
def w1Inter : List Nat := [1785, 1786]

set_option maxRecDepth 1000000 in
theorem firstWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m w1Prefix = some m1)
    (h2 : runPcs m1 w1Inter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (218 + i) k = fp32Mul (m.state.regs (74 + i) k) (m.state.regs 4 i) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := firstNormRun m.state
  have hmap : runPcs m w1Prefix =
      (runLseOps m.state firstNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m firstNormEntries firstNormEntries_mem
    rw [show firstNormEntries.map (fun e => e.pc) = w1Prefix from by decide] at hmul
    simpa [firstNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (218 + i) k = m1.state.regs (218 + i) k := by
    have hfr := runPcs_frame m1 m' w1Inter (218 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [w1Inter] at hpc
    rcases hpc with rfl | rfl
    · exact windowFrame_mul_ne m1' m1'' ctl 1785
        (fmhaNormMulEntryAlu (⟨1785, 210, 82, 0, 8⟩ : FmhaNormMulEntry))
        ⟨210, 0, 0, 1, 1, 1⟩ (by decide) (by decide) hs
        (by show 218 + i ≠ 210; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1786
        (fmhaNormMulEntryAlu (⟨1786, 211, 83, 0, 9⟩ : FmhaNormMulEntry))
        ⟨211, 0, 0, 1, 1, 1⟩ (by decide) (by decide) hs
        (by show 218 + i ≠ 211; omega)
  rw [hframe, hm1]
  have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    omega
  rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hv1 k hk
  · exact hv2 k hk
  · exact hv3 k hk
  · exact hv4 k hk
  · exact hv5 k hk
  · exact hv6 k hk
  · exact hv7 k hk
  · exact hv8 k hk

set_option maxRecDepth 1000000 in
theorem w1Prefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 218 + j)
    (h : runPcs m w1Prefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' w1Prefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [w1Prefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1777 (fmhaNormMulEntryAlu (⟨1777, 218, 74, 0, 0⟩ : FmhaNormMulEntry)) (⟨218, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1778 (fmhaNormMulEntryAlu (⟨1778, 219, 75, 0, 1⟩ : FmhaNormMulEntry)) (⟨219, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1779 (fmhaNormMulEntryAlu (⟨1779, 220, 76, 0, 2⟩ : FmhaNormMulEntry)) (⟨220, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1780 (fmhaNormMulEntryAlu (⟨1780, 221, 77, 0, 3⟩ : FmhaNormMulEntry)) (⟨221, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1781 (fmhaNormMulEntryAlu (⟨1781, 222, 78, 0, 4⟩ : FmhaNormMulEntry)) (⟨222, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1782 (fmhaNormMulEntryAlu (⟨1782, 223, 79, 0, 5⟩ : FmhaNormMulEntry)) (⟨223, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1783 (fmhaNormMulEntryAlu (⟨1783, 224, 80, 0, 6⟩ : FmhaNormMulEntry)) (⟨224, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1784 (fmhaNormMulEntryAlu (⟨1784, 225, 81, 0, 7⟩ : FmhaNormMulEntry)) (⟨225, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem w1Inter_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : r ≠ 210 ∧ r ≠ 211)
    (h : runPcs m w1Inter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' w1Inter r h
  intro pc hpc m1' m1'' ctl hs
  simp [w1Inter] at hpc
  rcases hpc with rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1785 (fmhaNormMulEntryAlu (⟨1785, 210, 82, 0, 8⟩ : FmhaNormMulEntry)) (⟨210, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hrr.1
  · exact windowFrame_mul_ne m1' m1'' ctl 1786 (fmhaNormMulEntryAlu (⟨1786, 211, 83, 0, 9⟩ : FmhaNormMulEntry)) (⟨211, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hrr.2

theorem firstWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m w1Prefix = some m1)
    (h2 : runPcs m1 w1Inter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1787 = some p)
    (hp : parseTlaAddr store1787.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1787.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (74 + row) col) (m.state.regs 4 row)) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (74 + row) col) * f32SignedValue (m.state.regs 4 row)).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (74 + row) col) (m.state.regs 4 row)) := by
  have hv := firstWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (74 + row) = m.state.regs (74 + row) := by
    have hp1 : m1.state.regs (74 + row) = m.state.regs (74 + row) :=
      w1Prefix_frame m m1 (74 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (74 + row) = m1.state.regs (74 + row) :=
      w1Inter_frame m1 m' (74 + row) ⟨by omega, by omega⟩ h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      w1Prefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      w1Inter_frame m1 m' 4 ⟨by omega, by omega⟩ h2
    rw [hp2, hp1]
  have hn : m'.state.regs (218 + row) col =
      fp32Mul (m'.state.regs (74 + row) col) (m'.state.regs 4 row) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec row]
  have hok' : f32MulOk (m'.state.regs (74 + row) col) (m'.state.regs 4 row) := by
    rw [congrFun hsrc col, congrFun hrec row]
    exact hok
  have hw : store1787.window? = some ⟨218, 8⟩ := by decide
  have hl : store1787.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨218, 8⟩ store1787 = some p :=
    loadStoreStep_store m'.state mem bti _ store1787 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1787 p 218
    (fun r => 74 + r) (fun _ => 4) (fun r => r) hstore a hp row col hr hc ha hn hok'
  simpa [congrFun hsrc col, congrFun hrec row] using hb


end IntelGpu
