-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueFirstWindow
public import Intel.FmhaEpilogueSecondWindow
public import Intel.FmhaEpilogueRemainingWindows
public import Intel.FmhaEpilogueFullRun
public import Intel.FmhaOStoreWindow

@[expose] public section

/-!
# Epilogue store windows, from registers to memory

Each window run is followed by its `rBASE:8` O-store. For every
active row and column the stored tile value is within half an ulp of
`fp32Mul` of the pre-window source and reciprocal. The load-bearing
input is `storeWindow_fp32_value_lane`, a lane-aware generalization of
stage 432; the window runs supply the register values and the frame
facts that link the post-run sources to the pre-run state.
-/

namespace IntelGpu

theorem storeWindow_fp32_value_lane (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (base : Nat)
    (srcOf recOf recLane : Nat → Nat)
    (h : tlaBlock2dStoreW? st mem bti ⟨base, 8⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hn : st.regs (base + row) col =
      fp32Mul (st.regs (srcOf row) col) (st.regs (recOf row) (recLane row)))
    (hok : f32MulOk (st.regs (srcOf row) col) (st.regs (recOf row) (recLane row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st bti) (row * 8 + col)) -
      f32SignedValue (st.regs (srcOf row) col) *
        f32SignedValue (st.regs (recOf row) (recLane row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (srcOf row) col) (st.regs (recOf row) (recLane row))) := by
  rw [storeWindow_readTileC base st mem bti b p h a hp row col hr hc ha]
  unfold readTileC
  rw [hn]
  exact f32SignedValue_fp32Mul_halfUlp _ _ hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2

theorem fmhaNormWindowAux (st : TlaState) (es : List FmhaNormMulEntry)
    (hsub : es.all (fun e => e.src1Sub = 0) = true)
    (hnd : (es.map (fun e => e.dstReg)).Nodup)
    (h4 : es.all (fun e => decide (e.dstReg ≠ 4)) = true)
    (hrbw : es.all (fun e => es.all (fun e' =>
        if e'.dstReg = e.src1Reg then decide (e.pc < e'.pc) else true)) = true)
    (hsorted : sortedNat (es.map (fun e => e.pc)) = true) :
    ∃ st', runLseOps st (es.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st' ∧
      (∀ e ∈ es, ∀ k < 16,
        st'.regs e.dstReg k = fp32Mul (st.regs e.src1Reg k) (st.regs 4 e.src2Sub)) ∧
      (∀ r, r ∉ es.map (fun e => e.dstReg) → ∀ j, st'.regs r j = st.regs r j) := by
  have hsub' : ∀ e ∈ es, e.src1Sub = 0 := by
    intro e he
    exact of_decide_eq_true ((List.all_eq_true.mp hsub) e he)
  have h4' : ∀ e ∈ es, e.dstReg ≠ 4 := by
    intro e he
    exact of_decide_eq_true ((List.all_eq_true.mp h4) e he)
  have hrbw' : ∀ e ∈ es, ∀ e' ∈ es, e'.dstReg = e.src1Reg → e.pc < e'.pc := by
    intro e he e' he' hEq
    have hinner := (List.all_eq_true.mp hrbw) e he
    have hinner2 := (List.all_eq_true.mp hinner) e' he'
    by_cases hdst : e'.dstReg = e.src1Reg
    · simp [hdst] at hinner2; exact hinner2
    · exact absurd hEq hdst
  have hsorted' : es.Pairwise (fun a b => a.pc < b.pc) := by
    have h := sortedNat_pairwise (es.map (fun e => e.pc)) hsorted
    rwa [List.pairwise_map] at h
  exact fmhaNormMulRunAux st es hsub' hnd h4' hrbw' hsorted'

theorem firstWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st firstNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨218, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (74 + row) col) (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (74 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (74 + row) col) (st.regs 4 (0 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st firstNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (firstNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1777, 218, 74, 0, 0⟩ (by simp [firstNormEntries])
    have fs := hframe 74 (by simp [firstNormEntries]) col
    have f4 := hframe 4 (by simp [firstNormEntries]) 0
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 218
      (fun r => 74 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1778, 219, 75, 0, 1⟩ (by simp [firstNormEntries])
    have fs := hframe 75 (by simp [firstNormEntries]) col
    have f4 := hframe 4 (by simp [firstNormEntries]) 1
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 218
      (fun r => 74 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1779, 220, 76, 0, 2⟩ (by simp [firstNormEntries])
    have fs := hframe 76 (by simp [firstNormEntries]) col
    have f4 := hframe 4 (by simp [firstNormEntries]) 2
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 218
      (fun r => 74 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1780, 221, 77, 0, 3⟩ (by simp [firstNormEntries])
    have fs := hframe 77 (by simp [firstNormEntries]) col
    have f4 := hframe 4 (by simp [firstNormEntries]) 3
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 218
      (fun r => 74 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1781, 222, 78, 0, 4⟩ (by simp [firstNormEntries])
    have fs := hframe 78 (by simp [firstNormEntries]) col
    have f4 := hframe 4 (by simp [firstNormEntries]) 4
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 218
      (fun r => 74 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1782, 223, 79, 0, 5⟩ (by simp [firstNormEntries])
    have fs := hframe 79 (by simp [firstNormEntries]) col
    have f4 := hframe 4 (by simp [firstNormEntries]) 5
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 218
      (fun r => 74 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1783, 224, 80, 0, 6⟩ (by simp [firstNormEntries])
    have fs := hframe 80 (by simp [firstNormEntries]) col
    have f4 := hframe 4 (by simp [firstNormEntries]) 6
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 218
      (fun r => 74 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1784, 225, 81, 0, 7⟩ (by simp [firstNormEntries])
    have fs := hframe 81 (by simp [firstNormEntries]) col
    have f4 := hframe 4 (by simp [firstNormEntries]) 7
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 218
      (fun r => 74 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem secondWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st secondNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨210, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (82 + row) col) (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (82 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (82 + row) col) (st.regs 4 (8 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st secondNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (secondNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1785, 210, 82, 0, 8⟩ (by simp [secondNormEntries])
    have fs := hframe 82 (by simp [secondNormEntries]) col
    have f4 := hframe 4 (by simp [secondNormEntries]) 8
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 210
      (fun r => 82 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1786, 211, 83, 0, 9⟩ (by simp [secondNormEntries])
    have fs := hframe 83 (by simp [secondNormEntries]) col
    have f4 := hframe 4 (by simp [secondNormEntries]) 9
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 210
      (fun r => 82 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1788, 212, 84, 0, 10⟩ (by simp [secondNormEntries])
    have fs := hframe 84 (by simp [secondNormEntries]) col
    have f4 := hframe 4 (by simp [secondNormEntries]) 10
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 210
      (fun r => 82 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1789, 213, 85, 0, 11⟩ (by simp [secondNormEntries])
    have fs := hframe 85 (by simp [secondNormEntries]) col
    have f4 := hframe 4 (by simp [secondNormEntries]) 11
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 210
      (fun r => 82 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1790, 214, 86, 0, 12⟩ (by simp [secondNormEntries])
    have fs := hframe 86 (by simp [secondNormEntries]) col
    have f4 := hframe 4 (by simp [secondNormEntries]) 12
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 210
      (fun r => 82 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1791, 215, 87, 0, 13⟩ (by simp [secondNormEntries])
    have fs := hframe 87 (by simp [secondNormEntries]) col
    have f4 := hframe 4 (by simp [secondNormEntries]) 13
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 210
      (fun r => 82 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1792, 216, 88, 0, 14⟩ (by simp [secondNormEntries])
    have fs := hframe 88 (by simp [secondNormEntries]) col
    have f4 := hframe 4 (by simp [secondNormEntries]) 14
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 210
      (fun r => 82 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1793, 217, 89, 0, 15⟩ (by simp [secondNormEntries])
    have fs := hframe 89 (by simp [secondNormEntries]) col
    have f4 := hframe 4 (by simp [secondNormEntries]) 15
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 210
      (fun r => 82 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem thirdWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st thirdNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨202, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (90 + row) col) (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (90 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (90 + row) col) (st.regs 4 (0 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st thirdNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (thirdNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1796, 202, 90, 0, 0⟩ (by simp [thirdNormEntries])
    have fs := hframe 90 (by simp [thirdNormEntries]) col
    have f4 := hframe 4 (by simp [thirdNormEntries]) 0
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 202
      (fun r => 90 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1797, 203, 91, 0, 1⟩ (by simp [thirdNormEntries])
    have fs := hframe 91 (by simp [thirdNormEntries]) col
    have f4 := hframe 4 (by simp [thirdNormEntries]) 1
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 202
      (fun r => 90 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1799, 204, 92, 0, 2⟩ (by simp [thirdNormEntries])
    have fs := hframe 92 (by simp [thirdNormEntries]) col
    have f4 := hframe 4 (by simp [thirdNormEntries]) 2
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 202
      (fun r => 90 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1800, 205, 93, 0, 3⟩ (by simp [thirdNormEntries])
    have fs := hframe 93 (by simp [thirdNormEntries]) col
    have f4 := hframe 4 (by simp [thirdNormEntries]) 3
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 202
      (fun r => 90 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1801, 206, 94, 0, 4⟩ (by simp [thirdNormEntries])
    have fs := hframe 94 (by simp [thirdNormEntries]) col
    have f4 := hframe 4 (by simp [thirdNormEntries]) 4
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 202
      (fun r => 90 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1802, 207, 95, 0, 5⟩ (by simp [thirdNormEntries])
    have fs := hframe 95 (by simp [thirdNormEntries]) col
    have f4 := hframe 4 (by simp [thirdNormEntries]) 5
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 202
      (fun r => 90 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1803, 208, 96, 0, 6⟩ (by simp [thirdNormEntries])
    have fs := hframe 96 (by simp [thirdNormEntries]) col
    have f4 := hframe 4 (by simp [thirdNormEntries]) 6
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 202
      (fun r => 90 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1804, 209, 97, 0, 7⟩ (by simp [thirdNormEntries])
    have fs := hframe 97 (by simp [thirdNormEntries]) col
    have f4 := hframe 4 (by simp [thirdNormEntries]) 7
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 202
      (fun r => 90 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem fourthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st fourthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨7, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (98 + row) col) (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (98 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (98 + row) col) (st.regs 4 (8 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st fourthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (fourthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1807, 7, 98, 0, 8⟩ (by simp [fourthNormEntries])
    have fs := hframe 98 (by simp [fourthNormEntries]) col
    have f4 := hframe 4 (by simp [fourthNormEntries]) 8
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 7
      (fun r => 98 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1808, 8, 99, 0, 9⟩ (by simp [fourthNormEntries])
    have fs := hframe 99 (by simp [fourthNormEntries]) col
    have f4 := hframe 4 (by simp [fourthNormEntries]) 9
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 7
      (fun r => 98 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1810, 9, 100, 0, 10⟩ (by simp [fourthNormEntries])
    have fs := hframe 100 (by simp [fourthNormEntries]) col
    have f4 := hframe 4 (by simp [fourthNormEntries]) 10
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 7
      (fun r => 98 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1811, 10, 101, 0, 11⟩ (by simp [fourthNormEntries])
    have fs := hframe 101 (by simp [fourthNormEntries]) col
    have f4 := hframe 4 (by simp [fourthNormEntries]) 11
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 7
      (fun r => 98 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1812, 11, 102, 0, 12⟩ (by simp [fourthNormEntries])
    have fs := hframe 102 (by simp [fourthNormEntries]) col
    have f4 := hframe 4 (by simp [fourthNormEntries]) 12
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 7
      (fun r => 98 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1813, 12, 103, 0, 13⟩ (by simp [fourthNormEntries])
    have fs := hframe 103 (by simp [fourthNormEntries]) col
    have f4 := hframe 4 (by simp [fourthNormEntries]) 13
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 7
      (fun r => 98 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1814, 13, 104, 0, 14⟩ (by simp [fourthNormEntries])
    have fs := hframe 104 (by simp [fourthNormEntries]) col
    have f4 := hframe 4 (by simp [fourthNormEntries]) 14
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 7
      (fun r => 98 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1815, 14, 105, 0, 15⟩ (by simp [fourthNormEntries])
    have fs := hframe 105 (by simp [fourthNormEntries]) col
    have f4 := hframe 4 (by simp [fourthNormEntries]) 15
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 7
      (fun r => 98 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem fifthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st fifthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨15, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (106 + row) col) (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (106 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (106 + row) col) (st.regs 4 (0 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st fifthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (fifthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1819, 15, 106, 0, 0⟩ (by simp [fifthNormEntries])
    have fs := hframe 106 (by simp [fifthNormEntries]) col
    have f4 := hframe 4 (by simp [fifthNormEntries]) 0
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 15
      (fun r => 106 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1820, 16, 107, 0, 1⟩ (by simp [fifthNormEntries])
    have fs := hframe 107 (by simp [fifthNormEntries]) col
    have f4 := hframe 4 (by simp [fifthNormEntries]) 1
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 15
      (fun r => 106 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1822, 17, 108, 0, 2⟩ (by simp [fifthNormEntries])
    have fs := hframe 108 (by simp [fifthNormEntries]) col
    have f4 := hframe 4 (by simp [fifthNormEntries]) 2
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 15
      (fun r => 106 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1823, 18, 109, 0, 3⟩ (by simp [fifthNormEntries])
    have fs := hframe 109 (by simp [fifthNormEntries]) col
    have f4 := hframe 4 (by simp [fifthNormEntries]) 3
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 15
      (fun r => 106 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1824, 19, 110, 0, 4⟩ (by simp [fifthNormEntries])
    have fs := hframe 110 (by simp [fifthNormEntries]) col
    have f4 := hframe 4 (by simp [fifthNormEntries]) 4
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 15
      (fun r => 106 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1825, 20, 111, 0, 5⟩ (by simp [fifthNormEntries])
    have fs := hframe 111 (by simp [fifthNormEntries]) col
    have f4 := hframe 4 (by simp [fifthNormEntries]) 5
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 15
      (fun r => 106 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1826, 21, 112, 0, 6⟩ (by simp [fifthNormEntries])
    have fs := hframe 112 (by simp [fifthNormEntries]) col
    have f4 := hframe 4 (by simp [fifthNormEntries]) 6
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 15
      (fun r => 106 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1827, 22, 113, 0, 7⟩ (by simp [fifthNormEntries])
    have fs := hframe 113 (by simp [fifthNormEntries]) col
    have f4 := hframe 4 (by simp [fifthNormEntries]) 7
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 15
      (fun r => 106 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem sixthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st sixthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨23, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (114 + row) col) (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (114 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (114 + row) col) (st.regs 4 (8 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st sixthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (sixthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1830, 23, 114, 0, 8⟩ (by simp [sixthNormEntries])
    have fs := hframe 114 (by simp [sixthNormEntries]) col
    have f4 := hframe 4 (by simp [sixthNormEntries]) 8
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 23
      (fun r => 114 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1831, 24, 115, 0, 9⟩ (by simp [sixthNormEntries])
    have fs := hframe 115 (by simp [sixthNormEntries]) col
    have f4 := hframe 4 (by simp [sixthNormEntries]) 9
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 23
      (fun r => 114 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1833, 25, 116, 0, 10⟩ (by simp [sixthNormEntries])
    have fs := hframe 116 (by simp [sixthNormEntries]) col
    have f4 := hframe 4 (by simp [sixthNormEntries]) 10
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 23
      (fun r => 114 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1834, 26, 117, 0, 11⟩ (by simp [sixthNormEntries])
    have fs := hframe 117 (by simp [sixthNormEntries]) col
    have f4 := hframe 4 (by simp [sixthNormEntries]) 11
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 23
      (fun r => 114 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1835, 27, 118, 0, 12⟩ (by simp [sixthNormEntries])
    have fs := hframe 118 (by simp [sixthNormEntries]) col
    have f4 := hframe 4 (by simp [sixthNormEntries]) 12
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 23
      (fun r => 114 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1836, 28, 119, 0, 13⟩ (by simp [sixthNormEntries])
    have fs := hframe 119 (by simp [sixthNormEntries]) col
    have f4 := hframe 4 (by simp [sixthNormEntries]) 13
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 23
      (fun r => 114 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1837, 29, 120, 0, 14⟩ (by simp [sixthNormEntries])
    have fs := hframe 120 (by simp [sixthNormEntries]) col
    have f4 := hframe 4 (by simp [sixthNormEntries]) 14
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 23
      (fun r => 114 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1838, 30, 121, 0, 15⟩ (by simp [sixthNormEntries])
    have fs := hframe 121 (by simp [sixthNormEntries]) col
    have f4 := hframe 4 (by simp [sixthNormEntries]) 15
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 23
      (fun r => 114 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem seventhWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st seventhNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨31, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (122 + row) col) (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (122 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (122 + row) col) (st.regs 4 (0 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st seventhNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (seventhNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1842, 31, 122, 0, 0⟩ (by simp [seventhNormEntries])
    have fs := hframe 122 (by simp [seventhNormEntries]) col
    have f4 := hframe 4 (by simp [seventhNormEntries]) 0
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 31
      (fun r => 122 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1843, 32, 123, 0, 1⟩ (by simp [seventhNormEntries])
    have fs := hframe 123 (by simp [seventhNormEntries]) col
    have f4 := hframe 4 (by simp [seventhNormEntries]) 1
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 31
      (fun r => 122 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1845, 33, 124, 0, 2⟩ (by simp [seventhNormEntries])
    have fs := hframe 124 (by simp [seventhNormEntries]) col
    have f4 := hframe 4 (by simp [seventhNormEntries]) 2
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 31
      (fun r => 122 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1846, 34, 125, 0, 3⟩ (by simp [seventhNormEntries])
    have fs := hframe 125 (by simp [seventhNormEntries]) col
    have f4 := hframe 4 (by simp [seventhNormEntries]) 3
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 31
      (fun r => 122 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1847, 35, 126, 0, 4⟩ (by simp [seventhNormEntries])
    have fs := hframe 126 (by simp [seventhNormEntries]) col
    have f4 := hframe 4 (by simp [seventhNormEntries]) 4
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 31
      (fun r => 122 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1848, 36, 127, 0, 5⟩ (by simp [seventhNormEntries])
    have fs := hframe 127 (by simp [seventhNormEntries]) col
    have f4 := hframe 4 (by simp [seventhNormEntries]) 5
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 31
      (fun r => 122 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1849, 37, 128, 0, 6⟩ (by simp [seventhNormEntries])
    have fs := hframe 128 (by simp [seventhNormEntries]) col
    have f4 := hframe 4 (by simp [seventhNormEntries]) 6
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 31
      (fun r => 122 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1850, 38, 129, 0, 7⟩ (by simp [seventhNormEntries])
    have fs := hframe 129 (by simp [seventhNormEntries]) col
    have f4 := hframe 4 (by simp [seventhNormEntries]) 7
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 31
      (fun r => 122 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem eighthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st eighthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨39, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (130 + row) col) (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (130 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (130 + row) col) (st.regs 4 (8 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st eighthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (eighthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1853, 39, 130, 0, 8⟩ (by simp [eighthNormEntries])
    have fs := hframe 130 (by simp [eighthNormEntries]) col
    have f4 := hframe 4 (by simp [eighthNormEntries]) 8
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 39
      (fun r => 130 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1854, 40, 131, 0, 9⟩ (by simp [eighthNormEntries])
    have fs := hframe 131 (by simp [eighthNormEntries]) col
    have f4 := hframe 4 (by simp [eighthNormEntries]) 9
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 39
      (fun r => 130 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1856, 41, 132, 0, 10⟩ (by simp [eighthNormEntries])
    have fs := hframe 132 (by simp [eighthNormEntries]) col
    have f4 := hframe 4 (by simp [eighthNormEntries]) 10
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 39
      (fun r => 130 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1857, 42, 133, 0, 11⟩ (by simp [eighthNormEntries])
    have fs := hframe 133 (by simp [eighthNormEntries]) col
    have f4 := hframe 4 (by simp [eighthNormEntries]) 11
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 39
      (fun r => 130 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1858, 43, 134, 0, 12⟩ (by simp [eighthNormEntries])
    have fs := hframe 134 (by simp [eighthNormEntries]) col
    have f4 := hframe 4 (by simp [eighthNormEntries]) 12
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 39
      (fun r => 130 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1859, 44, 135, 0, 13⟩ (by simp [eighthNormEntries])
    have fs := hframe 135 (by simp [eighthNormEntries]) col
    have f4 := hframe 4 (by simp [eighthNormEntries]) 13
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 39
      (fun r => 130 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1860, 45, 136, 0, 14⟩ (by simp [eighthNormEntries])
    have fs := hframe 136 (by simp [eighthNormEntries]) col
    have f4 := hframe 4 (by simp [eighthNormEntries]) 14
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 39
      (fun r => 130 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1861, 46, 137, 0, 15⟩ (by simp [eighthNormEntries])
    have fs := hframe 137 (by simp [eighthNormEntries]) col
    have f4 := hframe 4 (by simp [eighthNormEntries]) 15
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 39
      (fun r => 130 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem ninthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st ninthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨47, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (138 + row) col) (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (138 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (138 + row) col) (st.regs 4 (0 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st ninthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (ninthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1865, 47, 138, 0, 0⟩ (by simp [ninthNormEntries])
    have fs := hframe 138 (by simp [ninthNormEntries]) col
    have f4 := hframe 4 (by simp [ninthNormEntries]) 0
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 47
      (fun r => 138 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1866, 48, 139, 0, 1⟩ (by simp [ninthNormEntries])
    have fs := hframe 139 (by simp [ninthNormEntries]) col
    have f4 := hframe 4 (by simp [ninthNormEntries]) 1
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 47
      (fun r => 138 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1868, 49, 140, 0, 2⟩ (by simp [ninthNormEntries])
    have fs := hframe 140 (by simp [ninthNormEntries]) col
    have f4 := hframe 4 (by simp [ninthNormEntries]) 2
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 47
      (fun r => 138 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1869, 50, 141, 0, 3⟩ (by simp [ninthNormEntries])
    have fs := hframe 141 (by simp [ninthNormEntries]) col
    have f4 := hframe 4 (by simp [ninthNormEntries]) 3
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 47
      (fun r => 138 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1870, 51, 142, 0, 4⟩ (by simp [ninthNormEntries])
    have fs := hframe 142 (by simp [ninthNormEntries]) col
    have f4 := hframe 4 (by simp [ninthNormEntries]) 4
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 47
      (fun r => 138 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1871, 52, 143, 0, 5⟩ (by simp [ninthNormEntries])
    have fs := hframe 143 (by simp [ninthNormEntries]) col
    have f4 := hframe 4 (by simp [ninthNormEntries]) 5
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 47
      (fun r => 138 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1872, 53, 144, 0, 6⟩ (by simp [ninthNormEntries])
    have fs := hframe 144 (by simp [ninthNormEntries]) col
    have f4 := hframe 4 (by simp [ninthNormEntries]) 6
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 47
      (fun r => 138 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1873, 54, 145, 0, 7⟩ (by simp [ninthNormEntries])
    have fs := hframe 145 (by simp [ninthNormEntries]) col
    have f4 := hframe 4 (by simp [ninthNormEntries]) 7
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 47
      (fun r => 138 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem tenthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st tenthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨55, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (146 + row) col) (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (146 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (146 + row) col) (st.regs 4 (8 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st tenthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (tenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1876, 55, 146, 0, 8⟩ (by simp [tenthNormEntries])
    have fs := hframe 146 (by simp [tenthNormEntries]) col
    have f4 := hframe 4 (by simp [tenthNormEntries]) 8
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 55
      (fun r => 146 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1877, 56, 147, 0, 9⟩ (by simp [tenthNormEntries])
    have fs := hframe 147 (by simp [tenthNormEntries]) col
    have f4 := hframe 4 (by simp [tenthNormEntries]) 9
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 55
      (fun r => 146 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1879, 57, 148, 0, 10⟩ (by simp [tenthNormEntries])
    have fs := hframe 148 (by simp [tenthNormEntries]) col
    have f4 := hframe 4 (by simp [tenthNormEntries]) 10
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 55
      (fun r => 146 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1880, 58, 149, 0, 11⟩ (by simp [tenthNormEntries])
    have fs := hframe 149 (by simp [tenthNormEntries]) col
    have f4 := hframe 4 (by simp [tenthNormEntries]) 11
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 55
      (fun r => 146 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1881, 59, 150, 0, 12⟩ (by simp [tenthNormEntries])
    have fs := hframe 150 (by simp [tenthNormEntries]) col
    have f4 := hframe 4 (by simp [tenthNormEntries]) 12
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 55
      (fun r => 146 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1882, 60, 151, 0, 13⟩ (by simp [tenthNormEntries])
    have fs := hframe 151 (by simp [tenthNormEntries]) col
    have f4 := hframe 4 (by simp [tenthNormEntries]) 13
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 55
      (fun r => 146 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1883, 61, 152, 0, 14⟩ (by simp [tenthNormEntries])
    have fs := hframe 152 (by simp [tenthNormEntries]) col
    have f4 := hframe 4 (by simp [tenthNormEntries]) 14
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 55
      (fun r => 146 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1884, 62, 153, 0, 15⟩ (by simp [tenthNormEntries])
    have fs := hframe 153 (by simp [tenthNormEntries]) col
    have f4 := hframe 4 (by simp [tenthNormEntries]) 15
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 55
      (fun r => 146 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem eleventhWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st eleventhNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨63, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (154 + row) col) (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (154 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (154 + row) col) (st.regs 4 (0 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st eleventhNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (eleventhNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1888, 63, 154, 0, 0⟩ (by simp [eleventhNormEntries])
    have fs := hframe 154 (by simp [eleventhNormEntries]) col
    have f4 := hframe 4 (by simp [eleventhNormEntries]) 0
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 63
      (fun r => 154 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1889, 64, 155, 0, 1⟩ (by simp [eleventhNormEntries])
    have fs := hframe 155 (by simp [eleventhNormEntries]) col
    have f4 := hframe 4 (by simp [eleventhNormEntries]) 1
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 63
      (fun r => 154 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1891, 65, 156, 0, 2⟩ (by simp [eleventhNormEntries])
    have fs := hframe 156 (by simp [eleventhNormEntries]) col
    have f4 := hframe 4 (by simp [eleventhNormEntries]) 2
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 63
      (fun r => 154 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1892, 66, 157, 0, 3⟩ (by simp [eleventhNormEntries])
    have fs := hframe 157 (by simp [eleventhNormEntries]) col
    have f4 := hframe 4 (by simp [eleventhNormEntries]) 3
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 63
      (fun r => 154 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1893, 67, 158, 0, 4⟩ (by simp [eleventhNormEntries])
    have fs := hframe 158 (by simp [eleventhNormEntries]) col
    have f4 := hframe 4 (by simp [eleventhNormEntries]) 4
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 63
      (fun r => 154 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1894, 68, 159, 0, 5⟩ (by simp [eleventhNormEntries])
    have fs := hframe 159 (by simp [eleventhNormEntries]) col
    have f4 := hframe 4 (by simp [eleventhNormEntries]) 5
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 63
      (fun r => 154 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1895, 69, 160, 0, 6⟩ (by simp [eleventhNormEntries])
    have fs := hframe 160 (by simp [eleventhNormEntries]) col
    have f4 := hframe 4 (by simp [eleventhNormEntries]) 6
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 63
      (fun r => 154 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1896, 70, 161, 0, 7⟩ (by simp [eleventhNormEntries])
    have fs := hframe 161 (by simp [eleventhNormEntries]) col
    have f4 := hframe 4 (by simp [eleventhNormEntries]) 7
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 63
      (fun r => 154 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem twelfthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st twelfthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨71, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (162 + row) col) (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (162 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (162 + row) col) (st.regs 4 (8 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st twelfthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (twelfthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1899, 71, 162, 0, 8⟩ (by simp [twelfthNormEntries])
    have fs := hframe 162 (by simp [twelfthNormEntries]) col
    have f4 := hframe 4 (by simp [twelfthNormEntries]) 8
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 71
      (fun r => 162 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1900, 72, 163, 0, 9⟩ (by simp [twelfthNormEntries])
    have fs := hframe 163 (by simp [twelfthNormEntries]) col
    have f4 := hframe 4 (by simp [twelfthNormEntries]) 9
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 71
      (fun r => 162 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1902, 73, 164, 0, 10⟩ (by simp [twelfthNormEntries])
    have fs := hframe 164 (by simp [twelfthNormEntries]) col
    have f4 := hframe 4 (by simp [twelfthNormEntries]) 10
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 71
      (fun r => 162 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1903, 74, 165, 0, 11⟩ (by simp [twelfthNormEntries])
    have fs := hframe 165 (by simp [twelfthNormEntries]) col
    have f4 := hframe 4 (by simp [twelfthNormEntries]) 11
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 71
      (fun r => 162 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1904, 75, 166, 0, 12⟩ (by simp [twelfthNormEntries])
    have fs := hframe 166 (by simp [twelfthNormEntries]) col
    have f4 := hframe 4 (by simp [twelfthNormEntries]) 12
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 71
      (fun r => 162 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1905, 76, 167, 0, 13⟩ (by simp [twelfthNormEntries])
    have fs := hframe 167 (by simp [twelfthNormEntries]) col
    have f4 := hframe 4 (by simp [twelfthNormEntries]) 13
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 71
      (fun r => 162 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1906, 77, 168, 0, 14⟩ (by simp [twelfthNormEntries])
    have fs := hframe 168 (by simp [twelfthNormEntries]) col
    have f4 := hframe 4 (by simp [twelfthNormEntries]) 14
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 71
      (fun r => 162 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1907, 78, 169, 0, 15⟩ (by simp [twelfthNormEntries])
    have fs := hframe 169 (by simp [twelfthNormEntries]) col
    have f4 := hframe 4 (by simp [twelfthNormEntries]) 15
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 71
      (fun r => 162 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem thirteenthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st thirteenthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨79, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (170 + row) col) (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (170 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (170 + row) col) (st.regs 4 (0 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st thirteenthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (thirteenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1911, 79, 170, 0, 0⟩ (by simp [thirteenthNormEntries])
    have fs := hframe 170 (by simp [thirteenthNormEntries]) col
    have f4 := hframe 4 (by simp [thirteenthNormEntries]) 0
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 79
      (fun r => 170 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1912, 80, 171, 0, 1⟩ (by simp [thirteenthNormEntries])
    have fs := hframe 171 (by simp [thirteenthNormEntries]) col
    have f4 := hframe 4 (by simp [thirteenthNormEntries]) 1
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 79
      (fun r => 170 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1914, 81, 172, 0, 2⟩ (by simp [thirteenthNormEntries])
    have fs := hframe 172 (by simp [thirteenthNormEntries]) col
    have f4 := hframe 4 (by simp [thirteenthNormEntries]) 2
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 79
      (fun r => 170 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1915, 82, 173, 0, 3⟩ (by simp [thirteenthNormEntries])
    have fs := hframe 173 (by simp [thirteenthNormEntries]) col
    have f4 := hframe 4 (by simp [thirteenthNormEntries]) 3
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 79
      (fun r => 170 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1916, 83, 174, 0, 4⟩ (by simp [thirteenthNormEntries])
    have fs := hframe 174 (by simp [thirteenthNormEntries]) col
    have f4 := hframe 4 (by simp [thirteenthNormEntries]) 4
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 79
      (fun r => 170 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1917, 84, 175, 0, 5⟩ (by simp [thirteenthNormEntries])
    have fs := hframe 175 (by simp [thirteenthNormEntries]) col
    have f4 := hframe 4 (by simp [thirteenthNormEntries]) 5
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 79
      (fun r => 170 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1918, 85, 176, 0, 6⟩ (by simp [thirteenthNormEntries])
    have fs := hframe 176 (by simp [thirteenthNormEntries]) col
    have f4 := hframe 4 (by simp [thirteenthNormEntries]) 6
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 79
      (fun r => 170 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1919, 86, 177, 0, 7⟩ (by simp [thirteenthNormEntries])
    have fs := hframe 177 (by simp [thirteenthNormEntries]) col
    have f4 := hframe 4 (by simp [thirteenthNormEntries]) 7
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 79
      (fun r => 170 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem fourteenthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st fourteenthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨87, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (178 + row) col) (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (178 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (178 + row) col) (st.regs 4 (8 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st fourteenthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (fourteenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1922, 87, 178, 0, 8⟩ (by simp [fourteenthNormEntries])
    have fs := hframe 178 (by simp [fourteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fourteenthNormEntries]) 8
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 87
      (fun r => 178 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1923, 88, 179, 0, 9⟩ (by simp [fourteenthNormEntries])
    have fs := hframe 179 (by simp [fourteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fourteenthNormEntries]) 9
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 87
      (fun r => 178 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1925, 89, 180, 0, 10⟩ (by simp [fourteenthNormEntries])
    have fs := hframe 180 (by simp [fourteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fourteenthNormEntries]) 10
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 87
      (fun r => 178 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1926, 90, 181, 0, 11⟩ (by simp [fourteenthNormEntries])
    have fs := hframe 181 (by simp [fourteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fourteenthNormEntries]) 11
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 87
      (fun r => 178 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1927, 91, 182, 0, 12⟩ (by simp [fourteenthNormEntries])
    have fs := hframe 182 (by simp [fourteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fourteenthNormEntries]) 12
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 87
      (fun r => 178 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1928, 92, 183, 0, 13⟩ (by simp [fourteenthNormEntries])
    have fs := hframe 183 (by simp [fourteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fourteenthNormEntries]) 13
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 87
      (fun r => 178 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1929, 93, 184, 0, 14⟩ (by simp [fourteenthNormEntries])
    have fs := hframe 184 (by simp [fourteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fourteenthNormEntries]) 14
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 87
      (fun r => 178 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1930, 94, 185, 0, 15⟩ (by simp [fourteenthNormEntries])
    have fs := hframe 185 (by simp [fourteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fourteenthNormEntries]) 15
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 87
      (fun r => 178 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem fifteenthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st fifteenthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨95, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (186 + row) col) (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (186 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (186 + row) col) (st.regs 4 (0 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st fifteenthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (fifteenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1934, 95, 186, 0, 0⟩ (by simp [fifteenthNormEntries])
    have fs := hframe 186 (by simp [fifteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fifteenthNormEntries]) 0
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 95
      (fun r => 186 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1935, 96, 187, 0, 1⟩ (by simp [fifteenthNormEntries])
    have fs := hframe 187 (by simp [fifteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fifteenthNormEntries]) 1
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 95
      (fun r => 186 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1937, 97, 188, 0, 2⟩ (by simp [fifteenthNormEntries])
    have fs := hframe 188 (by simp [fifteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fifteenthNormEntries]) 2
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 95
      (fun r => 186 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1938, 98, 189, 0, 3⟩ (by simp [fifteenthNormEntries])
    have fs := hframe 189 (by simp [fifteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fifteenthNormEntries]) 3
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 95
      (fun r => 186 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1939, 99, 190, 0, 4⟩ (by simp [fifteenthNormEntries])
    have fs := hframe 190 (by simp [fifteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fifteenthNormEntries]) 4
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 95
      (fun r => 186 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1940, 100, 191, 0, 5⟩ (by simp [fifteenthNormEntries])
    have fs := hframe 191 (by simp [fifteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fifteenthNormEntries]) 5
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 95
      (fun r => 186 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1941, 101, 192, 0, 6⟩ (by simp [fifteenthNormEntries])
    have fs := hframe 192 (by simp [fifteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fifteenthNormEntries]) 6
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 95
      (fun r => 186 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1942, 102, 193, 0, 7⟩ (by simp [fifteenthNormEntries])
    have fs := hframe 193 (by simp [fifteenthNormEntries]) col
    have f4 := hframe 4 (by simp [fifteenthNormEntries]) 7
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 95
      (fun r => 186 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

theorem sixteenthWindowStore (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st sixteenthNormOps = some st1)
    (hstore : tlaBlock2dStoreW? st1 mem bti ⟨103, 8⟩ b = some p)
    (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (194 + row) col) (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (194 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (194 + row) col) (st.regs 4 (8 + row))) := by
  obtain ⟨st1', hrun', hval, hframe⟩ := fmhaNormWindowAux st sixteenthNormEntries
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrunmap : runLseOps st
      (sixteenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st1 := hrun
  have hst : st1' = st1 := by
    rw [hrunmap] at hrun'
    exact (Option.some.inj hrun').symm
  rw [hst] at hval hframe
  have hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨
      row = 6 ∨ row = 7 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv := hval ⟨1945, 103, 194, 0, 8⟩ (by simp [sixteenthNormEntries])
    have fs := hframe 194 (by simp [sixteenthNormEntries]) col
    have f4 := hframe 4 (by simp [sixteenthNormEntries]) 8
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 103
      (fun r => 194 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 0 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1946, 104, 195, 0, 9⟩ (by simp [sixteenthNormEntries])
    have fs := hframe 195 (by simp [sixteenthNormEntries]) col
    have f4 := hframe 4 (by simp [sixteenthNormEntries]) 9
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 103
      (fun r => 194 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 1 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1948, 105, 196, 0, 10⟩ (by simp [sixteenthNormEntries])
    have fs := hframe 196 (by simp [sixteenthNormEntries]) col
    have f4 := hframe 4 (by simp [sixteenthNormEntries]) 10
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 103
      (fun r => 194 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 2 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1949, 106, 197, 0, 11⟩ (by simp [sixteenthNormEntries])
    have fs := hframe 197 (by simp [sixteenthNormEntries]) col
    have f4 := hframe 4 (by simp [sixteenthNormEntries]) 11
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 103
      (fun r => 194 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 3 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1950, 107, 198, 0, 12⟩ (by simp [sixteenthNormEntries])
    have fs := hframe 198 (by simp [sixteenthNormEntries]) col
    have f4 := hframe 4 (by simp [sixteenthNormEntries]) 12
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 103
      (fun r => 194 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 4 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1951, 108, 199, 0, 13⟩ (by simp [sixteenthNormEntries])
    have fs := hframe 199 (by simp [sixteenthNormEntries]) col
    have f4 := hframe 4 (by simp [sixteenthNormEntries]) 13
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 103
      (fun r => 194 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 5 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1952, 109, 200, 0, 14⟩ (by simp [sixteenthNormEntries])
    have fs := hframe 200 (by simp [sixteenthNormEntries]) col
    have f4 := hframe 4 (by simp [sixteenthNormEntries]) 14
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 103
      (fun r => 194 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 6 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb
  · have hv := hval ⟨1953, 110, 201, 0, 15⟩ (by simp [sixteenthNormEntries])
    have fs := hframe 201 (by simp [sixteenthNormEntries]) col
    have f4 := hframe 4 (by simp [sixteenthNormEntries]) 15
    have hb := storeWindow_fp32_value_lane st1 mem bti b p 103
      (fun r => 194 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp 7 col
      (by omega) hc ha (by rw [hv col (by omega), fs, f4])
      (by rw [fs, f4]; exact hok)
    rw [fs, f4] at hb
    exact hb

set_option maxRecDepth 1000000 in
/-- Every epilogue store window is bounded by the FP32 product. -/
structure FmhaEpilogueStoreSummary where
  first : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st firstNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨218, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (74 + row) col) (st.regs 4 (0 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (74 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (74 + row) col) (st.regs 4 (0 + row)))
  second : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st secondNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨210, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (82 + row) col) (st.regs 4 (8 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (82 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (82 + row) col) (st.regs 4 (8 + row)))
  third : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st thirdNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨202, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (90 + row) col) (st.regs 4 (0 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (90 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (90 + row) col) (st.regs 4 (0 + row)))
  fourth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st fourthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨7, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (98 + row) col) (st.regs 4 (8 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (98 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (98 + row) col) (st.regs 4 (8 + row)))
  fifth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st fifthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨15, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (106 + row) col) (st.regs 4 (0 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (106 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (106 + row) col) (st.regs 4 (0 + row)))
  sixth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st sixthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨23, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (114 + row) col) (st.regs 4 (8 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (114 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (114 + row) col) (st.regs 4 (8 + row)))
  seventh : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st seventhNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨31, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (122 + row) col) (st.regs 4 (0 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (122 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (122 + row) col) (st.regs 4 (0 + row)))
  eighth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st eighthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨39, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (130 + row) col) (st.regs 4 (8 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (130 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (130 + row) col) (st.regs 4 (8 + row)))
  ninth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st ninthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨47, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (138 + row) col) (st.regs 4 (0 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (138 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (138 + row) col) (st.regs 4 (0 + row)))
  tenth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st tenthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨55, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (146 + row) col) (st.regs 4 (8 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (146 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (146 + row) col) (st.regs 4 (8 + row)))
  eleventh : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st eleventhNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨63, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (154 + row) col) (st.regs 4 (0 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (154 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (154 + row) col) (st.regs 4 (0 + row)))
  twelfth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st twelfthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨71, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (162 + row) col) (st.regs 4 (8 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (162 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (162 + row) col) (st.regs 4 (8 + row)))
  thirteenth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st thirteenthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨79, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (170 + row) col) (st.regs 4 (0 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (170 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (170 + row) col) (st.regs 4 (0 + row)))
  fourteenth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st fourteenthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨87, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (178 + row) col) (st.regs 4 (8 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (178 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (178 + row) col) (st.regs 4 (8 + row)))
  fifteenth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st fifteenthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨95, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (186 + row) col) (st.regs 4 (0 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (186 + row) col) * f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (186 + row) col) (st.regs 4 (0 + row)))
  sixteenth : ∀ (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (_ : runLseOps st sixteenthNormOps = some st1)
    (_ : tlaBlock2dStoreW? st1 mem bti ⟨103, 8⟩ b = some p)
    (_ : parseTlaAddr b.addr = some a)
    (row col : Nat) (_ : row < 8) (_ : col < 8)
    (_ : b.exec.elementActive (row * 8 + col) = true)
    (_ : f32MulOk (st.regs (194 + row) col) (st.regs 4 (8 + row))),
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (194 + row) col) * f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (194 + row) col) (st.regs 4 (8 + row)))

theorem fmha_epilogue_store_summary : FmhaEpilogueStoreSummary :=
  { first := firstWindowStore
    second := secondWindowStore
    third := thirdWindowStore
    fourth := fourthWindowStore
    fifth := fifthWindowStore
    sixth := sixthWindowStore
    seventh := seventhWindowStore
    eighth := eighthWindowStore
    ninth := ninthWindowStore
    tenth := tenthWindowStore
    eleventh := eleventhWindowStore
    twelfth := twelfthWindowStore
    thirteenth := thirteenthWindowStore
    fourteenth := fourteenthWindowStore
    fifteenth := fifteenthWindowStore
    sixteenth := sixteenthWindowStore }

end IntelGpu
