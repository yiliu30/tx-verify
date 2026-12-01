-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueOrderStore

@[expose] public section

/-!
# All window stores in program order

Each window runs in its actual PC order: the window muls, the
housekeeping operations that follow them, the next window's first two
muls, and then the store. The interleaved steps are framed away, so the
store still sees the verified `fp32Mul` values.
-/

namespace IntelGpu

set_option maxRecDepth 1000000

set_option maxRecDepth 1000000 in
theorem secondNormEntries_mem : ∀ e ∈ secondNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [secondNormEntries_eq_table]

def secondPrefix : List Nat := [1785, 1786, 1788, 1789, 1790, 1791, 1792, 1793]
def secondInter : List Nat := [1794, 1795, 1796, 1797]

set_option maxRecDepth 1000000 in
theorem secondPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 210 + j)
    (h : runPcs m secondPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' secondPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [secondPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1785 (fmhaNormMulEntryAlu (⟨1785, 210, 82, 0, 8⟩ : FmhaNormMulEntry)) (⟨210, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1786 (fmhaNormMulEntryAlu (⟨1786, 211, 83, 0, 9⟩ : FmhaNormMulEntry)) (⟨211, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1788 (fmhaNormMulEntryAlu (⟨1788, 212, 84, 0, 10⟩ : FmhaNormMulEntry)) (⟨212, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1789 (fmhaNormMulEntryAlu (⟨1789, 213, 85, 0, 11⟩ : FmhaNormMulEntry)) (⟨213, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1790 (fmhaNormMulEntryAlu (⟨1790, 214, 86, 0, 12⟩ : FmhaNormMulEntry)) (⟨214, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1791 (fmhaNormMulEntryAlu (⟨1791, 215, 87, 0, 13⟩ : FmhaNormMulEntry)) (⟨215, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1792 (fmhaNormMulEntryAlu (⟨1792, 216, 88, 0, 14⟩ : FmhaNormMulEntry)) (⟨216, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1793 (fmhaNormMulEntryAlu (⟨1793, 217, 89, 0, 15⟩ : FmhaNormMulEntry)) (⟨217, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem secondInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 202) (hr2 : r ≠ 203)
    (h : runPcs m secondInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' secondInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [secondInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1796 (fmhaNormMulEntryAlu (⟨1796, 202, 90, 0, 0⟩ : FmhaNormMulEntry)) (⟨202, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1797 (fmhaNormMulEntryAlu (⟨1797, 203, 91, 0, 1⟩ : FmhaNormMulEntry)) (⟨203, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem secondWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m secondPrefix = some m1)
    (h2 : runPcs m1 secondInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (210 + i) k = fp32Mul (m.state.regs (82 + i) k) (m.state.regs 4 (8 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := secondNormRun m.state
  have hmap : runPcs m secondPrefix =
      (runLseOps m.state secondNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m secondNormEntries secondNormEntries_mem
    rw [show secondNormEntries.map (fun e => e.pc) = secondPrefix from by decide] at hmul
    simpa [secondNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (210 + i) k = m1.state.regs (210 + i) k := by
    have hfr := runPcs_frame m1 m' secondInter (210 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [secondInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1796 (fmhaNormMulEntryAlu (⟨1796, 202, 90, 0, 0⟩ : FmhaNormMulEntry)) (⟨202, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 210 + i ≠ 202; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1797 (fmhaNormMulEntryAlu (⟨1797, 203, 91, 0, 1⟩ : FmhaNormMulEntry)) (⟨203, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 210 + i ≠ 203; omega)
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
theorem secondWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m secondPrefix = some m1)
    (h2 : runPcs m1 secondInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1798 = some p)
    (hp : parseTlaAddr store1798.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1798.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (82 + row) col) * f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row))) := by
  have hv := secondWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (82 + row) = m.state.regs (82 + row) := by
    have hp1 : m1.state.regs (82 + row) = m.state.regs (82 + row) :=
      secondPrefix_frame m m1 (82 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (82 + row) = m1.state.regs (82 + row) :=
      secondInter_frame m1 m' (82 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      secondPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      secondInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (210 + row) col =
      fp32Mul (m'.state.regs (82 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (8 + row)]
  have hok' : f32MulOk (m'.state.regs (82 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (8 + row)]
    exact hok
  have hw : store1798.window? = some ⟨210, 8⟩ := by decide
  have hl : store1798.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨210, 8⟩ store1798 = some p :=
    loadStoreStep_store m'.state mem bti _ store1798 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1798 p 210
    (fun r => 82 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (8 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem thirdNormEntries_mem : ∀ e ∈ thirdNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [thirdNormEntries_eq_table]

def thirdPrefix : List Nat := [1796, 1797, 1799, 1800, 1801, 1802, 1803, 1804]
def thirdInter : List Nat := [1805, 1806, 1807, 1808]

set_option maxRecDepth 1000000 in
theorem thirdPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 202 + j)
    (h : runPcs m thirdPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' thirdPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [thirdPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1796 (fmhaNormMulEntryAlu (⟨1796, 202, 90, 0, 0⟩ : FmhaNormMulEntry)) (⟨202, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1797 (fmhaNormMulEntryAlu (⟨1797, 203, 91, 0, 1⟩ : FmhaNormMulEntry)) (⟨203, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1799 (fmhaNormMulEntryAlu (⟨1799, 204, 92, 0, 2⟩ : FmhaNormMulEntry)) (⟨204, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1800 (fmhaNormMulEntryAlu (⟨1800, 205, 93, 0, 3⟩ : FmhaNormMulEntry)) (⟨205, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1801 (fmhaNormMulEntryAlu (⟨1801, 206, 94, 0, 4⟩ : FmhaNormMulEntry)) (⟨206, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1802 (fmhaNormMulEntryAlu (⟨1802, 207, 95, 0, 5⟩ : FmhaNormMulEntry)) (⟨207, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1803 (fmhaNormMulEntryAlu (⟨1803, 208, 96, 0, 6⟩ : FmhaNormMulEntry)) (⟨208, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1804 (fmhaNormMulEntryAlu (⟨1804, 209, 97, 0, 7⟩ : FmhaNormMulEntry)) (⟨209, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem thirdInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 7) (hr2 : r ≠ 8)
    (h : runPcs m thirdInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' thirdInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [thirdInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1807 (fmhaNormMulEntryAlu (⟨1807, 7, 98, 0, 8⟩ : FmhaNormMulEntry)) (⟨7, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1808 (fmhaNormMulEntryAlu (⟨1808, 8, 99, 0, 9⟩ : FmhaNormMulEntry)) (⟨8, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem thirdWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m thirdPrefix = some m1)
    (h2 : runPcs m1 thirdInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (202 + i) k = fp32Mul (m.state.regs (90 + i) k) (m.state.regs 4 (0 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := thirdRun m.state
  have hmap : runPcs m thirdPrefix =
      (runLseOps m.state thirdNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m thirdNormEntries thirdNormEntries_mem
    rw [show thirdNormEntries.map (fun e => e.pc) = thirdPrefix from by decide] at hmul
    simpa [thirdNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (202 + i) k = m1.state.regs (202 + i) k := by
    have hfr := runPcs_frame m1 m' thirdInter (202 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [thirdInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1807 (fmhaNormMulEntryAlu (⟨1807, 7, 98, 0, 8⟩ : FmhaNormMulEntry)) (⟨7, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 202 + i ≠ 7; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1808 (fmhaNormMulEntryAlu (⟨1808, 8, 99, 0, 9⟩ : FmhaNormMulEntry)) (⟨8, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 202 + i ≠ 8; omega)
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
theorem thirdWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m thirdPrefix = some m1)
    (h2 : runPcs m1 thirdInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1809 = some p)
    (hp : parseTlaAddr store1809.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1809.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (90 + row) col) * f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row))) := by
  have hv := thirdWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (90 + row) = m.state.regs (90 + row) := by
    have hp1 : m1.state.regs (90 + row) = m.state.regs (90 + row) :=
      thirdPrefix_frame m m1 (90 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (90 + row) = m1.state.regs (90 + row) :=
      thirdInter_frame m1 m' (90 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      thirdPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      thirdInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (202 + row) col =
      fp32Mul (m'.state.regs (90 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (0 + row)]
  have hok' : f32MulOk (m'.state.regs (90 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (0 + row)]
    exact hok
  have hw : store1809.window? = some ⟨202, 8⟩ := by decide
  have hl : store1809.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨202, 8⟩ store1809 = some p :=
    loadStoreStep_store m'.state mem bti _ store1809 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1809 p 202
    (fun r => 90 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (0 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem fourthNormEntries_mem : ∀ e ∈ fourthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [fourthNormEntries_eq_table]

def fourthPrefix : List Nat := [1807, 1808, 1810, 1811, 1812, 1813, 1814, 1815]
def fourthInter : List Nat := [1816, 1817, 1818, 1819, 1820]

set_option maxRecDepth 1000000 in
theorem fourthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 7 + j)
    (h : runPcs m fourthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fourthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [fourthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1807 (fmhaNormMulEntryAlu (⟨1807, 7, 98, 0, 8⟩ : FmhaNormMulEntry)) (⟨7, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1808 (fmhaNormMulEntryAlu (⟨1808, 8, 99, 0, 9⟩ : FmhaNormMulEntry)) (⟨8, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1810 (fmhaNormMulEntryAlu (⟨1810, 9, 100, 0, 10⟩ : FmhaNormMulEntry)) (⟨9, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1811 (fmhaNormMulEntryAlu (⟨1811, 10, 101, 0, 11⟩ : FmhaNormMulEntry)) (⟨10, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1812 (fmhaNormMulEntryAlu (⟨1812, 11, 102, 0, 12⟩ : FmhaNormMulEntry)) (⟨11, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1813 (fmhaNormMulEntryAlu (⟨1813, 12, 103, 0, 13⟩ : FmhaNormMulEntry)) (⟨12, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1814 (fmhaNormMulEntryAlu (⟨1814, 13, 104, 0, 14⟩ : FmhaNormMulEntry)) (⟨13, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1815 (fmhaNormMulEntryAlu (⟨1815, 14, 105, 0, 15⟩ : FmhaNormMulEntry)) (⟨14, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem fourthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 15) (hr2 : r ≠ 16)
    (h : runPcs m fourthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fourthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [fourthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1819 (fmhaNormMulEntryAlu (⟨1819, 15, 106, 0, 0⟩ : FmhaNormMulEntry)) (⟨15, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1820 (fmhaNormMulEntryAlu (⟨1820, 16, 107, 0, 1⟩ : FmhaNormMulEntry)) (⟨16, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem fourthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m fourthPrefix = some m1)
    (h2 : runPcs m1 fourthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (7 + i) k = fp32Mul (m.state.regs (98 + i) k) (m.state.regs 4 (8 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := fourthRun m.state
  have hmap : runPcs m fourthPrefix =
      (runLseOps m.state fourthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m fourthNormEntries fourthNormEntries_mem
    rw [show fourthNormEntries.map (fun e => e.pc) = fourthPrefix from by decide] at hmul
    simpa [fourthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (7 + i) k = m1.state.regs (7 + i) k := by
    have hfr := runPcs_frame m1 m' fourthInter (7 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [fourthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1819 (fmhaNormMulEntryAlu (⟨1819, 15, 106, 0, 0⟩ : FmhaNormMulEntry)) (⟨15, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 7 + i ≠ 15; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1820 (fmhaNormMulEntryAlu (⟨1820, 16, 107, 0, 1⟩ : FmhaNormMulEntry)) (⟨16, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 7 + i ≠ 16; omega)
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
theorem fourthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m fourthPrefix = some m1)
    (h2 : runPcs m1 fourthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1821 = some p)
    (hp : parseTlaAddr store1821.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1821.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (98 + row) col) * f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row))) := by
  have hv := fourthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (98 + row) = m.state.regs (98 + row) := by
    have hp1 : m1.state.regs (98 + row) = m.state.regs (98 + row) :=
      fourthPrefix_frame m m1 (98 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (98 + row) = m1.state.regs (98 + row) :=
      fourthInter_frame m1 m' (98 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      fourthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      fourthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (7 + row) col =
      fp32Mul (m'.state.regs (98 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (8 + row)]
  have hok' : f32MulOk (m'.state.regs (98 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (8 + row)]
    exact hok
  have hw : store1821.window? = some ⟨7, 8⟩ := by decide
  have hl : store1821.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨7, 8⟩ store1821 = some p :=
    loadStoreStep_store m'.state mem bti _ store1821 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1821 p 7
    (fun r => 98 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (8 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem fifthNormEntries_mem : ∀ e ∈ fifthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [fifthNormEntries_eq_table]

def fifthPrefix : List Nat := [1819, 1820, 1822, 1823, 1824, 1825, 1826, 1827]
def fifthInter : List Nat := [1828, 1829, 1830, 1831]

set_option maxRecDepth 1000000 in
theorem fifthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 15 + j)
    (h : runPcs m fifthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fifthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [fifthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1819 (fmhaNormMulEntryAlu (⟨1819, 15, 106, 0, 0⟩ : FmhaNormMulEntry)) (⟨15, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1820 (fmhaNormMulEntryAlu (⟨1820, 16, 107, 0, 1⟩ : FmhaNormMulEntry)) (⟨16, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1822 (fmhaNormMulEntryAlu (⟨1822, 17, 108, 0, 2⟩ : FmhaNormMulEntry)) (⟨17, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1823 (fmhaNormMulEntryAlu (⟨1823, 18, 109, 0, 3⟩ : FmhaNormMulEntry)) (⟨18, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1824 (fmhaNormMulEntryAlu (⟨1824, 19, 110, 0, 4⟩ : FmhaNormMulEntry)) (⟨19, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1825 (fmhaNormMulEntryAlu (⟨1825, 20, 111, 0, 5⟩ : FmhaNormMulEntry)) (⟨20, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1826 (fmhaNormMulEntryAlu (⟨1826, 21, 112, 0, 6⟩ : FmhaNormMulEntry)) (⟨21, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1827 (fmhaNormMulEntryAlu (⟨1827, 22, 113, 0, 7⟩ : FmhaNormMulEntry)) (⟨22, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem fifthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 23) (hr2 : r ≠ 24)
    (h : runPcs m fifthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fifthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [fifthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1830 (fmhaNormMulEntryAlu (⟨1830, 23, 114, 0, 8⟩ : FmhaNormMulEntry)) (⟨23, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1831 (fmhaNormMulEntryAlu (⟨1831, 24, 115, 0, 9⟩ : FmhaNormMulEntry)) (⟨24, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem fifthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m fifthPrefix = some m1)
    (h2 : runPcs m1 fifthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (15 + i) k = fp32Mul (m.state.regs (106 + i) k) (m.state.regs 4 (0 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := fifthRun m.state
  have hmap : runPcs m fifthPrefix =
      (runLseOps m.state fifthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m fifthNormEntries fifthNormEntries_mem
    rw [show fifthNormEntries.map (fun e => e.pc) = fifthPrefix from by decide] at hmul
    simpa [fifthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (15 + i) k = m1.state.regs (15 + i) k := by
    have hfr := runPcs_frame m1 m' fifthInter (15 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [fifthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1830 (fmhaNormMulEntryAlu (⟨1830, 23, 114, 0, 8⟩ : FmhaNormMulEntry)) (⟨23, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 15 + i ≠ 23; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1831 (fmhaNormMulEntryAlu (⟨1831, 24, 115, 0, 9⟩ : FmhaNormMulEntry)) (⟨24, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 15 + i ≠ 24; omega)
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
theorem fifthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m fifthPrefix = some m1)
    (h2 : runPcs m1 fifthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1832 = some p)
    (hp : parseTlaAddr store1832.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1832.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (106 + row) col) * f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row))) := by
  have hv := fifthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (106 + row) = m.state.regs (106 + row) := by
    have hp1 : m1.state.regs (106 + row) = m.state.regs (106 + row) :=
      fifthPrefix_frame m m1 (106 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (106 + row) = m1.state.regs (106 + row) :=
      fifthInter_frame m1 m' (106 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      fifthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      fifthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (15 + row) col =
      fp32Mul (m'.state.regs (106 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (0 + row)]
  have hok' : f32MulOk (m'.state.regs (106 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (0 + row)]
    exact hok
  have hw : store1832.window? = some ⟨15, 8⟩ := by decide
  have hl : store1832.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨15, 8⟩ store1832 = some p :=
    loadStoreStep_store m'.state mem bti _ store1832 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1832 p 15
    (fun r => 106 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (0 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem sixthNormEntries_mem : ∀ e ∈ sixthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [sixthNormEntries_eq_table]

def sixthPrefix : List Nat := [1830, 1831, 1833, 1834, 1835, 1836, 1837, 1838]
def sixthInter : List Nat := [1839, 1840, 1841, 1842, 1843]

set_option maxRecDepth 1000000 in
theorem sixthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 23 + j)
    (h : runPcs m sixthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' sixthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [sixthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1830 (fmhaNormMulEntryAlu (⟨1830, 23, 114, 0, 8⟩ : FmhaNormMulEntry)) (⟨23, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1831 (fmhaNormMulEntryAlu (⟨1831, 24, 115, 0, 9⟩ : FmhaNormMulEntry)) (⟨24, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1833 (fmhaNormMulEntryAlu (⟨1833, 25, 116, 0, 10⟩ : FmhaNormMulEntry)) (⟨25, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1834 (fmhaNormMulEntryAlu (⟨1834, 26, 117, 0, 11⟩ : FmhaNormMulEntry)) (⟨26, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1835 (fmhaNormMulEntryAlu (⟨1835, 27, 118, 0, 12⟩ : FmhaNormMulEntry)) (⟨27, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1836 (fmhaNormMulEntryAlu (⟨1836, 28, 119, 0, 13⟩ : FmhaNormMulEntry)) (⟨28, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1837 (fmhaNormMulEntryAlu (⟨1837, 29, 120, 0, 14⟩ : FmhaNormMulEntry)) (⟨29, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1838 (fmhaNormMulEntryAlu (⟨1838, 30, 121, 0, 15⟩ : FmhaNormMulEntry)) (⟨30, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem sixthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 31) (hr2 : r ≠ 32)
    (h : runPcs m sixthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' sixthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [sixthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1842 (fmhaNormMulEntryAlu (⟨1842, 31, 122, 0, 0⟩ : FmhaNormMulEntry)) (⟨31, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1843 (fmhaNormMulEntryAlu (⟨1843, 32, 123, 0, 1⟩ : FmhaNormMulEntry)) (⟨32, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem sixthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m sixthPrefix = some m1)
    (h2 : runPcs m1 sixthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (23 + i) k = fp32Mul (m.state.regs (114 + i) k) (m.state.regs 4 (8 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := sixthRun m.state
  have hmap : runPcs m sixthPrefix =
      (runLseOps m.state sixthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m sixthNormEntries sixthNormEntries_mem
    rw [show sixthNormEntries.map (fun e => e.pc) = sixthPrefix from by decide] at hmul
    simpa [sixthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (23 + i) k = m1.state.regs (23 + i) k := by
    have hfr := runPcs_frame m1 m' sixthInter (23 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [sixthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1842 (fmhaNormMulEntryAlu (⟨1842, 31, 122, 0, 0⟩ : FmhaNormMulEntry)) (⟨31, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 23 + i ≠ 31; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1843 (fmhaNormMulEntryAlu (⟨1843, 32, 123, 0, 1⟩ : FmhaNormMulEntry)) (⟨32, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 23 + i ≠ 32; omega)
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
theorem sixthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m sixthPrefix = some m1)
    (h2 : runPcs m1 sixthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1844 = some p)
    (hp : parseTlaAddr store1844.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1844.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (114 + row) col) * f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row))) := by
  have hv := sixthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (114 + row) = m.state.regs (114 + row) := by
    have hp1 : m1.state.regs (114 + row) = m.state.regs (114 + row) :=
      sixthPrefix_frame m m1 (114 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (114 + row) = m1.state.regs (114 + row) :=
      sixthInter_frame m1 m' (114 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      sixthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      sixthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (23 + row) col =
      fp32Mul (m'.state.regs (114 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (8 + row)]
  have hok' : f32MulOk (m'.state.regs (114 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (8 + row)]
    exact hok
  have hw : store1844.window? = some ⟨23, 8⟩ := by decide
  have hl : store1844.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨23, 8⟩ store1844 = some p :=
    loadStoreStep_store m'.state mem bti _ store1844 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1844 p 23
    (fun r => 114 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (8 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem seventhNormEntries_mem : ∀ e ∈ seventhNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [seventhNormEntries_eq_table]

def seventhPrefix : List Nat := [1842, 1843, 1845, 1846, 1847, 1848, 1849, 1850]
def seventhInter : List Nat := [1851, 1852, 1853, 1854]

set_option maxRecDepth 1000000 in
theorem seventhPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 31 + j)
    (h : runPcs m seventhPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' seventhPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [seventhPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1842 (fmhaNormMulEntryAlu (⟨1842, 31, 122, 0, 0⟩ : FmhaNormMulEntry)) (⟨31, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1843 (fmhaNormMulEntryAlu (⟨1843, 32, 123, 0, 1⟩ : FmhaNormMulEntry)) (⟨32, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1845 (fmhaNormMulEntryAlu (⟨1845, 33, 124, 0, 2⟩ : FmhaNormMulEntry)) (⟨33, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1846 (fmhaNormMulEntryAlu (⟨1846, 34, 125, 0, 3⟩ : FmhaNormMulEntry)) (⟨34, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1847 (fmhaNormMulEntryAlu (⟨1847, 35, 126, 0, 4⟩ : FmhaNormMulEntry)) (⟨35, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1848 (fmhaNormMulEntryAlu (⟨1848, 36, 127, 0, 5⟩ : FmhaNormMulEntry)) (⟨36, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1849 (fmhaNormMulEntryAlu (⟨1849, 37, 128, 0, 6⟩ : FmhaNormMulEntry)) (⟨37, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1850 (fmhaNormMulEntryAlu (⟨1850, 38, 129, 0, 7⟩ : FmhaNormMulEntry)) (⟨38, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem seventhInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 39) (hr2 : r ≠ 40)
    (h : runPcs m seventhInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' seventhInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [seventhInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1853 (fmhaNormMulEntryAlu (⟨1853, 39, 130, 0, 8⟩ : FmhaNormMulEntry)) (⟨39, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1854 (fmhaNormMulEntryAlu (⟨1854, 40, 131, 0, 9⟩ : FmhaNormMulEntry)) (⟨40, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem seventhWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m seventhPrefix = some m1)
    (h2 : runPcs m1 seventhInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (31 + i) k = fp32Mul (m.state.regs (122 + i) k) (m.state.regs 4 (0 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := seventhRun m.state
  have hmap : runPcs m seventhPrefix =
      (runLseOps m.state seventhNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m seventhNormEntries seventhNormEntries_mem
    rw [show seventhNormEntries.map (fun e => e.pc) = seventhPrefix from by decide] at hmul
    simpa [seventhNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (31 + i) k = m1.state.regs (31 + i) k := by
    have hfr := runPcs_frame m1 m' seventhInter (31 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [seventhInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1853 (fmhaNormMulEntryAlu (⟨1853, 39, 130, 0, 8⟩ : FmhaNormMulEntry)) (⟨39, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 31 + i ≠ 39; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1854 (fmhaNormMulEntryAlu (⟨1854, 40, 131, 0, 9⟩ : FmhaNormMulEntry)) (⟨40, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 31 + i ≠ 40; omega)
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
theorem seventhWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m seventhPrefix = some m1)
    (h2 : runPcs m1 seventhInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1855 = some p)
    (hp : parseTlaAddr store1855.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1855.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (122 + row) col) * f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row))) := by
  have hv := seventhWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (122 + row) = m.state.regs (122 + row) := by
    have hp1 : m1.state.regs (122 + row) = m.state.regs (122 + row) :=
      seventhPrefix_frame m m1 (122 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (122 + row) = m1.state.regs (122 + row) :=
      seventhInter_frame m1 m' (122 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      seventhPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      seventhInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (31 + row) col =
      fp32Mul (m'.state.regs (122 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (0 + row)]
  have hok' : f32MulOk (m'.state.regs (122 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (0 + row)]
    exact hok
  have hw : store1855.window? = some ⟨31, 8⟩ := by decide
  have hl : store1855.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨31, 8⟩ store1855 = some p :=
    loadStoreStep_store m'.state mem bti _ store1855 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1855 p 31
    (fun r => 122 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (0 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem eighthNormEntries_mem : ∀ e ∈ eighthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [eighthNormEntries_eq_table]

def eighthPrefix : List Nat := [1853, 1854, 1856, 1857, 1858, 1859, 1860, 1861]
def eighthInter : List Nat := [1862, 1863, 1864, 1865, 1866]

set_option maxRecDepth 1000000 in
theorem eighthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 39 + j)
    (h : runPcs m eighthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' eighthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [eighthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1853 (fmhaNormMulEntryAlu (⟨1853, 39, 130, 0, 8⟩ : FmhaNormMulEntry)) (⟨39, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1854 (fmhaNormMulEntryAlu (⟨1854, 40, 131, 0, 9⟩ : FmhaNormMulEntry)) (⟨40, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1856 (fmhaNormMulEntryAlu (⟨1856, 41, 132, 0, 10⟩ : FmhaNormMulEntry)) (⟨41, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1857 (fmhaNormMulEntryAlu (⟨1857, 42, 133, 0, 11⟩ : FmhaNormMulEntry)) (⟨42, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1858 (fmhaNormMulEntryAlu (⟨1858, 43, 134, 0, 12⟩ : FmhaNormMulEntry)) (⟨43, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1859 (fmhaNormMulEntryAlu (⟨1859, 44, 135, 0, 13⟩ : FmhaNormMulEntry)) (⟨44, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1860 (fmhaNormMulEntryAlu (⟨1860, 45, 136, 0, 14⟩ : FmhaNormMulEntry)) (⟨45, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1861 (fmhaNormMulEntryAlu (⟨1861, 46, 137, 0, 15⟩ : FmhaNormMulEntry)) (⟨46, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem eighthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 47) (hr2 : r ≠ 48)
    (h : runPcs m eighthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' eighthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [eighthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1865 (fmhaNormMulEntryAlu (⟨1865, 47, 138, 0, 0⟩ : FmhaNormMulEntry)) (⟨47, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1866 (fmhaNormMulEntryAlu (⟨1866, 48, 139, 0, 1⟩ : FmhaNormMulEntry)) (⟨48, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem eighthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m eighthPrefix = some m1)
    (h2 : runPcs m1 eighthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (39 + i) k = fp32Mul (m.state.regs (130 + i) k) (m.state.regs 4 (8 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := eighthRun m.state
  have hmap : runPcs m eighthPrefix =
      (runLseOps m.state eighthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m eighthNormEntries eighthNormEntries_mem
    rw [show eighthNormEntries.map (fun e => e.pc) = eighthPrefix from by decide] at hmul
    simpa [eighthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (39 + i) k = m1.state.regs (39 + i) k := by
    have hfr := runPcs_frame m1 m' eighthInter (39 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [eighthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1865 (fmhaNormMulEntryAlu (⟨1865, 47, 138, 0, 0⟩ : FmhaNormMulEntry)) (⟨47, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 39 + i ≠ 47; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1866 (fmhaNormMulEntryAlu (⟨1866, 48, 139, 0, 1⟩ : FmhaNormMulEntry)) (⟨48, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 39 + i ≠ 48; omega)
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
theorem eighthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m eighthPrefix = some m1)
    (h2 : runPcs m1 eighthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1867 = some p)
    (hp : parseTlaAddr store1867.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1867.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (130 + row) col) * f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row))) := by
  have hv := eighthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (130 + row) = m.state.regs (130 + row) := by
    have hp1 : m1.state.regs (130 + row) = m.state.regs (130 + row) :=
      eighthPrefix_frame m m1 (130 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (130 + row) = m1.state.regs (130 + row) :=
      eighthInter_frame m1 m' (130 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      eighthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      eighthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (39 + row) col =
      fp32Mul (m'.state.regs (130 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (8 + row)]
  have hok' : f32MulOk (m'.state.regs (130 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (8 + row)]
    exact hok
  have hw : store1867.window? = some ⟨39, 8⟩ := by decide
  have hl : store1867.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨39, 8⟩ store1867 = some p :=
    loadStoreStep_store m'.state mem bti _ store1867 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1867 p 39
    (fun r => 130 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (8 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem ninthNormEntries_mem : ∀ e ∈ ninthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [ninthNormEntries_eq_table]

def ninthPrefix : List Nat := [1865, 1866, 1868, 1869, 1870, 1871, 1872, 1873]
def ninthInter : List Nat := [1874, 1875, 1876, 1877]

set_option maxRecDepth 1000000 in
theorem ninthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 47 + j)
    (h : runPcs m ninthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' ninthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [ninthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1865 (fmhaNormMulEntryAlu (⟨1865, 47, 138, 0, 0⟩ : FmhaNormMulEntry)) (⟨47, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1866 (fmhaNormMulEntryAlu (⟨1866, 48, 139, 0, 1⟩ : FmhaNormMulEntry)) (⟨48, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1868 (fmhaNormMulEntryAlu (⟨1868, 49, 140, 0, 2⟩ : FmhaNormMulEntry)) (⟨49, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1869 (fmhaNormMulEntryAlu (⟨1869, 50, 141, 0, 3⟩ : FmhaNormMulEntry)) (⟨50, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1870 (fmhaNormMulEntryAlu (⟨1870, 51, 142, 0, 4⟩ : FmhaNormMulEntry)) (⟨51, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1871 (fmhaNormMulEntryAlu (⟨1871, 52, 143, 0, 5⟩ : FmhaNormMulEntry)) (⟨52, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1872 (fmhaNormMulEntryAlu (⟨1872, 53, 144, 0, 6⟩ : FmhaNormMulEntry)) (⟨53, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1873 (fmhaNormMulEntryAlu (⟨1873, 54, 145, 0, 7⟩ : FmhaNormMulEntry)) (⟨54, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem ninthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 55) (hr2 : r ≠ 56)
    (h : runPcs m ninthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' ninthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [ninthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1876 (fmhaNormMulEntryAlu (⟨1876, 55, 146, 0, 8⟩ : FmhaNormMulEntry)) (⟨55, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1877 (fmhaNormMulEntryAlu (⟨1877, 56, 147, 0, 9⟩ : FmhaNormMulEntry)) (⟨56, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem ninthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m ninthPrefix = some m1)
    (h2 : runPcs m1 ninthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (47 + i) k = fp32Mul (m.state.regs (138 + i) k) (m.state.regs 4 (0 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := ninthRun m.state
  have hmap : runPcs m ninthPrefix =
      (runLseOps m.state ninthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m ninthNormEntries ninthNormEntries_mem
    rw [show ninthNormEntries.map (fun e => e.pc) = ninthPrefix from by decide] at hmul
    simpa [ninthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (47 + i) k = m1.state.regs (47 + i) k := by
    have hfr := runPcs_frame m1 m' ninthInter (47 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [ninthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1876 (fmhaNormMulEntryAlu (⟨1876, 55, 146, 0, 8⟩ : FmhaNormMulEntry)) (⟨55, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 47 + i ≠ 55; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1877 (fmhaNormMulEntryAlu (⟨1877, 56, 147, 0, 9⟩ : FmhaNormMulEntry)) (⟨56, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 47 + i ≠ 56; omega)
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
theorem ninthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m ninthPrefix = some m1)
    (h2 : runPcs m1 ninthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1878 = some p)
    (hp : parseTlaAddr store1878.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1878.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (138 + row) col) * f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row))) := by
  have hv := ninthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (138 + row) = m.state.regs (138 + row) := by
    have hp1 : m1.state.regs (138 + row) = m.state.regs (138 + row) :=
      ninthPrefix_frame m m1 (138 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (138 + row) = m1.state.regs (138 + row) :=
      ninthInter_frame m1 m' (138 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      ninthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      ninthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (47 + row) col =
      fp32Mul (m'.state.regs (138 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (0 + row)]
  have hok' : f32MulOk (m'.state.regs (138 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (0 + row)]
    exact hok
  have hw : store1878.window? = some ⟨47, 8⟩ := by decide
  have hl : store1878.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨47, 8⟩ store1878 = some p :=
    loadStoreStep_store m'.state mem bti _ store1878 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1878 p 47
    (fun r => 138 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (0 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem tenthNormEntries_mem : ∀ e ∈ tenthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [tenthNormEntries_eq_table]

def tenthPrefix : List Nat := [1876, 1877, 1879, 1880, 1881, 1882, 1883, 1884]
def tenthInter : List Nat := [1885, 1886, 1887, 1888, 1889]

set_option maxRecDepth 1000000 in
theorem tenthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 55 + j)
    (h : runPcs m tenthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' tenthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [tenthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1876 (fmhaNormMulEntryAlu (⟨1876, 55, 146, 0, 8⟩ : FmhaNormMulEntry)) (⟨55, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1877 (fmhaNormMulEntryAlu (⟨1877, 56, 147, 0, 9⟩ : FmhaNormMulEntry)) (⟨56, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1879 (fmhaNormMulEntryAlu (⟨1879, 57, 148, 0, 10⟩ : FmhaNormMulEntry)) (⟨57, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1880 (fmhaNormMulEntryAlu (⟨1880, 58, 149, 0, 11⟩ : FmhaNormMulEntry)) (⟨58, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1881 (fmhaNormMulEntryAlu (⟨1881, 59, 150, 0, 12⟩ : FmhaNormMulEntry)) (⟨59, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1882 (fmhaNormMulEntryAlu (⟨1882, 60, 151, 0, 13⟩ : FmhaNormMulEntry)) (⟨60, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1883 (fmhaNormMulEntryAlu (⟨1883, 61, 152, 0, 14⟩ : FmhaNormMulEntry)) (⟨61, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1884 (fmhaNormMulEntryAlu (⟨1884, 62, 153, 0, 15⟩ : FmhaNormMulEntry)) (⟨62, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem tenthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 63) (hr2 : r ≠ 64)
    (h : runPcs m tenthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' tenthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [tenthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1888 (fmhaNormMulEntryAlu (⟨1888, 63, 154, 0, 0⟩ : FmhaNormMulEntry)) (⟨63, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1889 (fmhaNormMulEntryAlu (⟨1889, 64, 155, 0, 1⟩ : FmhaNormMulEntry)) (⟨64, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem tenthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m tenthPrefix = some m1)
    (h2 : runPcs m1 tenthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (55 + i) k = fp32Mul (m.state.regs (146 + i) k) (m.state.regs 4 (8 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := tenthRun m.state
  have hmap : runPcs m tenthPrefix =
      (runLseOps m.state tenthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m tenthNormEntries tenthNormEntries_mem
    rw [show tenthNormEntries.map (fun e => e.pc) = tenthPrefix from by decide] at hmul
    simpa [tenthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (55 + i) k = m1.state.regs (55 + i) k := by
    have hfr := runPcs_frame m1 m' tenthInter (55 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [tenthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1888 (fmhaNormMulEntryAlu (⟨1888, 63, 154, 0, 0⟩ : FmhaNormMulEntry)) (⟨63, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 55 + i ≠ 63; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1889 (fmhaNormMulEntryAlu (⟨1889, 64, 155, 0, 1⟩ : FmhaNormMulEntry)) (⟨64, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 55 + i ≠ 64; omega)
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
theorem tenthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m tenthPrefix = some m1)
    (h2 : runPcs m1 tenthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1890 = some p)
    (hp : parseTlaAddr store1890.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1890.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (146 + row) col) * f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row))) := by
  have hv := tenthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (146 + row) = m.state.regs (146 + row) := by
    have hp1 : m1.state.regs (146 + row) = m.state.regs (146 + row) :=
      tenthPrefix_frame m m1 (146 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (146 + row) = m1.state.regs (146 + row) :=
      tenthInter_frame m1 m' (146 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      tenthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      tenthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (55 + row) col =
      fp32Mul (m'.state.regs (146 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (8 + row)]
  have hok' : f32MulOk (m'.state.regs (146 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (8 + row)]
    exact hok
  have hw : store1890.window? = some ⟨55, 8⟩ := by decide
  have hl : store1890.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨55, 8⟩ store1890 = some p :=
    loadStoreStep_store m'.state mem bti _ store1890 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1890 p 55
    (fun r => 146 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (8 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem eleventhNormEntries_mem : ∀ e ∈ eleventhNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [eleventhNormEntries_eq_table]

def eleventhPrefix : List Nat := [1888, 1889, 1891, 1892, 1893, 1894, 1895, 1896]
def eleventhInter : List Nat := [1897, 1898, 1899, 1900]

set_option maxRecDepth 1000000 in
theorem eleventhPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 63 + j)
    (h : runPcs m eleventhPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' eleventhPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [eleventhPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1888 (fmhaNormMulEntryAlu (⟨1888, 63, 154, 0, 0⟩ : FmhaNormMulEntry)) (⟨63, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1889 (fmhaNormMulEntryAlu (⟨1889, 64, 155, 0, 1⟩ : FmhaNormMulEntry)) (⟨64, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1891 (fmhaNormMulEntryAlu (⟨1891, 65, 156, 0, 2⟩ : FmhaNormMulEntry)) (⟨65, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1892 (fmhaNormMulEntryAlu (⟨1892, 66, 157, 0, 3⟩ : FmhaNormMulEntry)) (⟨66, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1893 (fmhaNormMulEntryAlu (⟨1893, 67, 158, 0, 4⟩ : FmhaNormMulEntry)) (⟨67, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1894 (fmhaNormMulEntryAlu (⟨1894, 68, 159, 0, 5⟩ : FmhaNormMulEntry)) (⟨68, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1895 (fmhaNormMulEntryAlu (⟨1895, 69, 160, 0, 6⟩ : FmhaNormMulEntry)) (⟨69, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1896 (fmhaNormMulEntryAlu (⟨1896, 70, 161, 0, 7⟩ : FmhaNormMulEntry)) (⟨70, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem eleventhInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 71) (hr2 : r ≠ 72)
    (h : runPcs m eleventhInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' eleventhInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [eleventhInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1899 (fmhaNormMulEntryAlu (⟨1899, 71, 162, 0, 8⟩ : FmhaNormMulEntry)) (⟨71, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1900 (fmhaNormMulEntryAlu (⟨1900, 72, 163, 0, 9⟩ : FmhaNormMulEntry)) (⟨72, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem eleventhWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m eleventhPrefix = some m1)
    (h2 : runPcs m1 eleventhInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (63 + i) k = fp32Mul (m.state.regs (154 + i) k) (m.state.regs 4 (0 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := eleventhRun m.state
  have hmap : runPcs m eleventhPrefix =
      (runLseOps m.state eleventhNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m eleventhNormEntries eleventhNormEntries_mem
    rw [show eleventhNormEntries.map (fun e => e.pc) = eleventhPrefix from by decide] at hmul
    simpa [eleventhNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (63 + i) k = m1.state.regs (63 + i) k := by
    have hfr := runPcs_frame m1 m' eleventhInter (63 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [eleventhInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1899 (fmhaNormMulEntryAlu (⟨1899, 71, 162, 0, 8⟩ : FmhaNormMulEntry)) (⟨71, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 63 + i ≠ 71; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1900 (fmhaNormMulEntryAlu (⟨1900, 72, 163, 0, 9⟩ : FmhaNormMulEntry)) (⟨72, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 63 + i ≠ 72; omega)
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
theorem eleventhWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m eleventhPrefix = some m1)
    (h2 : runPcs m1 eleventhInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1901 = some p)
    (hp : parseTlaAddr store1901.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1901.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (154 + row) col) * f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row))) := by
  have hv := eleventhWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (154 + row) = m.state.regs (154 + row) := by
    have hp1 : m1.state.regs (154 + row) = m.state.regs (154 + row) :=
      eleventhPrefix_frame m m1 (154 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (154 + row) = m1.state.regs (154 + row) :=
      eleventhInter_frame m1 m' (154 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      eleventhPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      eleventhInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (63 + row) col =
      fp32Mul (m'.state.regs (154 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (0 + row)]
  have hok' : f32MulOk (m'.state.regs (154 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (0 + row)]
    exact hok
  have hw : store1901.window? = some ⟨63, 8⟩ := by decide
  have hl : store1901.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨63, 8⟩ store1901 = some p :=
    loadStoreStep_store m'.state mem bti _ store1901 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1901 p 63
    (fun r => 154 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (0 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem twelfthNormEntries_mem : ∀ e ∈ twelfthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [twelfthNormEntries_eq_table]

def twelfthPrefix : List Nat := [1899, 1900, 1902, 1903, 1904, 1905, 1906, 1907]
def twelfthInter : List Nat := [1908, 1909, 1910, 1911, 1912]

set_option maxRecDepth 1000000 in
theorem twelfthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 71 + j)
    (h : runPcs m twelfthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' twelfthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [twelfthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1899 (fmhaNormMulEntryAlu (⟨1899, 71, 162, 0, 8⟩ : FmhaNormMulEntry)) (⟨71, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1900 (fmhaNormMulEntryAlu (⟨1900, 72, 163, 0, 9⟩ : FmhaNormMulEntry)) (⟨72, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1902 (fmhaNormMulEntryAlu (⟨1902, 73, 164, 0, 10⟩ : FmhaNormMulEntry)) (⟨73, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1903 (fmhaNormMulEntryAlu (⟨1903, 74, 165, 0, 11⟩ : FmhaNormMulEntry)) (⟨74, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1904 (fmhaNormMulEntryAlu (⟨1904, 75, 166, 0, 12⟩ : FmhaNormMulEntry)) (⟨75, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1905 (fmhaNormMulEntryAlu (⟨1905, 76, 167, 0, 13⟩ : FmhaNormMulEntry)) (⟨76, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1906 (fmhaNormMulEntryAlu (⟨1906, 77, 168, 0, 14⟩ : FmhaNormMulEntry)) (⟨77, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1907 (fmhaNormMulEntryAlu (⟨1907, 78, 169, 0, 15⟩ : FmhaNormMulEntry)) (⟨78, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem twelfthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 79) (hr2 : r ≠ 80)
    (h : runPcs m twelfthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' twelfthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [twelfthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1911 (fmhaNormMulEntryAlu (⟨1911, 79, 170, 0, 0⟩ : FmhaNormMulEntry)) (⟨79, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1912 (fmhaNormMulEntryAlu (⟨1912, 80, 171, 0, 1⟩ : FmhaNormMulEntry)) (⟨80, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem twelfthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m twelfthPrefix = some m1)
    (h2 : runPcs m1 twelfthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (71 + i) k = fp32Mul (m.state.regs (162 + i) k) (m.state.regs 4 (8 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := twelfthRun m.state
  have hmap : runPcs m twelfthPrefix =
      (runLseOps m.state twelfthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m twelfthNormEntries twelfthNormEntries_mem
    rw [show twelfthNormEntries.map (fun e => e.pc) = twelfthPrefix from by decide] at hmul
    simpa [twelfthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (71 + i) k = m1.state.regs (71 + i) k := by
    have hfr := runPcs_frame m1 m' twelfthInter (71 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [twelfthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1911 (fmhaNormMulEntryAlu (⟨1911, 79, 170, 0, 0⟩ : FmhaNormMulEntry)) (⟨79, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 71 + i ≠ 79; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1912 (fmhaNormMulEntryAlu (⟨1912, 80, 171, 0, 1⟩ : FmhaNormMulEntry)) (⟨80, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 71 + i ≠ 80; omega)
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
theorem twelfthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m twelfthPrefix = some m1)
    (h2 : runPcs m1 twelfthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1913 = some p)
    (hp : parseTlaAddr store1913.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1913.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (162 + row) col) * f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row))) := by
  have hv := twelfthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (162 + row) = m.state.regs (162 + row) := by
    have hp1 : m1.state.regs (162 + row) = m.state.regs (162 + row) :=
      twelfthPrefix_frame m m1 (162 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (162 + row) = m1.state.regs (162 + row) :=
      twelfthInter_frame m1 m' (162 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      twelfthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      twelfthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (71 + row) col =
      fp32Mul (m'.state.regs (162 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (8 + row)]
  have hok' : f32MulOk (m'.state.regs (162 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (8 + row)]
    exact hok
  have hw : store1913.window? = some ⟨71, 8⟩ := by decide
  have hl : store1913.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨71, 8⟩ store1913 = some p :=
    loadStoreStep_store m'.state mem bti _ store1913 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1913 p 71
    (fun r => 162 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (8 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem thirteenthNormEntries_mem : ∀ e ∈ thirteenthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [thirteenthNormEntries_eq_table]

def thirteenthPrefix : List Nat := [1911, 1912, 1914, 1915, 1916, 1917, 1918, 1919]
def thirteenthInter : List Nat := [1920, 1921, 1922, 1923]

set_option maxRecDepth 1000000 in
theorem thirteenthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 79 + j)
    (h : runPcs m thirteenthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' thirteenthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [thirteenthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1911 (fmhaNormMulEntryAlu (⟨1911, 79, 170, 0, 0⟩ : FmhaNormMulEntry)) (⟨79, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1912 (fmhaNormMulEntryAlu (⟨1912, 80, 171, 0, 1⟩ : FmhaNormMulEntry)) (⟨80, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1914 (fmhaNormMulEntryAlu (⟨1914, 81, 172, 0, 2⟩ : FmhaNormMulEntry)) (⟨81, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1915 (fmhaNormMulEntryAlu (⟨1915, 82, 173, 0, 3⟩ : FmhaNormMulEntry)) (⟨82, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1916 (fmhaNormMulEntryAlu (⟨1916, 83, 174, 0, 4⟩ : FmhaNormMulEntry)) (⟨83, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1917 (fmhaNormMulEntryAlu (⟨1917, 84, 175, 0, 5⟩ : FmhaNormMulEntry)) (⟨84, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1918 (fmhaNormMulEntryAlu (⟨1918, 85, 176, 0, 6⟩ : FmhaNormMulEntry)) (⟨85, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1919 (fmhaNormMulEntryAlu (⟨1919, 86, 177, 0, 7⟩ : FmhaNormMulEntry)) (⟨86, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem thirteenthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 87) (hr2 : r ≠ 88)
    (h : runPcs m thirteenthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' thirteenthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [thirteenthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1922 (fmhaNormMulEntryAlu (⟨1922, 87, 178, 0, 8⟩ : FmhaNormMulEntry)) (⟨87, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1923 (fmhaNormMulEntryAlu (⟨1923, 88, 179, 0, 9⟩ : FmhaNormMulEntry)) (⟨88, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem thirteenthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m thirteenthPrefix = some m1)
    (h2 : runPcs m1 thirteenthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (79 + i) k = fp32Mul (m.state.regs (170 + i) k) (m.state.regs 4 (0 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := thirteenthRun m.state
  have hmap : runPcs m thirteenthPrefix =
      (runLseOps m.state thirteenthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m thirteenthNormEntries thirteenthNormEntries_mem
    rw [show thirteenthNormEntries.map (fun e => e.pc) = thirteenthPrefix from by decide] at hmul
    simpa [thirteenthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (79 + i) k = m1.state.regs (79 + i) k := by
    have hfr := runPcs_frame m1 m' thirteenthInter (79 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [thirteenthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1922 (fmhaNormMulEntryAlu (⟨1922, 87, 178, 0, 8⟩ : FmhaNormMulEntry)) (⟨87, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 79 + i ≠ 87; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1923 (fmhaNormMulEntryAlu (⟨1923, 88, 179, 0, 9⟩ : FmhaNormMulEntry)) (⟨88, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 79 + i ≠ 88; omega)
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
theorem thirteenthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m thirteenthPrefix = some m1)
    (h2 : runPcs m1 thirteenthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1924 = some p)
    (hp : parseTlaAddr store1924.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1924.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (170 + row) col) * f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row))) := by
  have hv := thirteenthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (170 + row) = m.state.regs (170 + row) := by
    have hp1 : m1.state.regs (170 + row) = m.state.regs (170 + row) :=
      thirteenthPrefix_frame m m1 (170 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (170 + row) = m1.state.regs (170 + row) :=
      thirteenthInter_frame m1 m' (170 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      thirteenthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      thirteenthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (79 + row) col =
      fp32Mul (m'.state.regs (170 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (0 + row)]
  have hok' : f32MulOk (m'.state.regs (170 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (0 + row)]
    exact hok
  have hw : store1924.window? = some ⟨79, 8⟩ := by decide
  have hl : store1924.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨79, 8⟩ store1924 = some p :=
    loadStoreStep_store m'.state mem bti _ store1924 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1924 p 79
    (fun r => 170 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (0 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem fourteenthNormEntries_mem : ∀ e ∈ fourteenthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [fourteenthNormEntries_eq_table]

def fourteenthPrefix : List Nat := [1922, 1923, 1925, 1926, 1927, 1928, 1929, 1930]
def fourteenthInter : List Nat := [1931, 1932, 1933, 1934, 1935]

set_option maxRecDepth 1000000 in
theorem fourteenthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 87 + j)
    (h : runPcs m fourteenthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fourteenthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [fourteenthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1922 (fmhaNormMulEntryAlu (⟨1922, 87, 178, 0, 8⟩ : FmhaNormMulEntry)) (⟨87, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1923 (fmhaNormMulEntryAlu (⟨1923, 88, 179, 0, 9⟩ : FmhaNormMulEntry)) (⟨88, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1925 (fmhaNormMulEntryAlu (⟨1925, 89, 180, 0, 10⟩ : FmhaNormMulEntry)) (⟨89, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1926 (fmhaNormMulEntryAlu (⟨1926, 90, 181, 0, 11⟩ : FmhaNormMulEntry)) (⟨90, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1927 (fmhaNormMulEntryAlu (⟨1927, 91, 182, 0, 12⟩ : FmhaNormMulEntry)) (⟨91, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1928 (fmhaNormMulEntryAlu (⟨1928, 92, 183, 0, 13⟩ : FmhaNormMulEntry)) (⟨92, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1929 (fmhaNormMulEntryAlu (⟨1929, 93, 184, 0, 14⟩ : FmhaNormMulEntry)) (⟨93, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1930 (fmhaNormMulEntryAlu (⟨1930, 94, 185, 0, 15⟩ : FmhaNormMulEntry)) (⟨94, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem fourteenthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 95) (hr2 : r ≠ 96)
    (h : runPcs m fourteenthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fourteenthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [fourteenthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1934 (fmhaNormMulEntryAlu (⟨1934, 95, 186, 0, 0⟩ : FmhaNormMulEntry)) (⟨95, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1935 (fmhaNormMulEntryAlu (⟨1935, 96, 187, 0, 1⟩ : FmhaNormMulEntry)) (⟨96, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem fourteenthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m fourteenthPrefix = some m1)
    (h2 : runPcs m1 fourteenthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (87 + i) k = fp32Mul (m.state.regs (178 + i) k) (m.state.regs 4 (8 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := fourteenthRun m.state
  have hmap : runPcs m fourteenthPrefix =
      (runLseOps m.state fourteenthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m fourteenthNormEntries fourteenthNormEntries_mem
    rw [show fourteenthNormEntries.map (fun e => e.pc) = fourteenthPrefix from by decide] at hmul
    simpa [fourteenthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (87 + i) k = m1.state.regs (87 + i) k := by
    have hfr := runPcs_frame m1 m' fourteenthInter (87 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [fourteenthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1934 (fmhaNormMulEntryAlu (⟨1934, 95, 186, 0, 0⟩ : FmhaNormMulEntry)) (⟨95, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 87 + i ≠ 95; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1935 (fmhaNormMulEntryAlu (⟨1935, 96, 187, 0, 1⟩ : FmhaNormMulEntry)) (⟨96, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 87 + i ≠ 96; omega)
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
theorem fourteenthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m fourteenthPrefix = some m1)
    (h2 : runPcs m1 fourteenthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1936 = some p)
    (hp : parseTlaAddr store1936.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1936.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (178 + row) col) * f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row))) := by
  have hv := fourteenthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (178 + row) = m.state.regs (178 + row) := by
    have hp1 : m1.state.regs (178 + row) = m.state.regs (178 + row) :=
      fourteenthPrefix_frame m m1 (178 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (178 + row) = m1.state.regs (178 + row) :=
      fourteenthInter_frame m1 m' (178 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      fourteenthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      fourteenthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (87 + row) col =
      fp32Mul (m'.state.regs (178 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (8 + row)]
  have hok' : f32MulOk (m'.state.regs (178 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (8 + row)]
    exact hok
  have hw : store1936.window? = some ⟨87, 8⟩ := by decide
  have hl : store1936.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨87, 8⟩ store1936 = some p :=
    loadStoreStep_store m'.state mem bti _ store1936 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1936 p 87
    (fun r => 178 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (8 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem fifteenthNormEntries_mem : ∀ e ∈ fifteenthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [fifteenthNormEntries_eq_table]

def fifteenthPrefix : List Nat := [1934, 1935, 1937, 1938, 1939, 1940, 1941, 1942]
def fifteenthInter : List Nat := [1943, 1944, 1945, 1946]

set_option maxRecDepth 1000000 in
theorem fifteenthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 95 + j)
    (h : runPcs m fifteenthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fifteenthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [fifteenthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1934 (fmhaNormMulEntryAlu (⟨1934, 95, 186, 0, 0⟩ : FmhaNormMulEntry)) (⟨95, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1935 (fmhaNormMulEntryAlu (⟨1935, 96, 187, 0, 1⟩ : FmhaNormMulEntry)) (⟨96, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1937 (fmhaNormMulEntryAlu (⟨1937, 97, 188, 0, 2⟩ : FmhaNormMulEntry)) (⟨97, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1938 (fmhaNormMulEntryAlu (⟨1938, 98, 189, 0, 3⟩ : FmhaNormMulEntry)) (⟨98, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1939 (fmhaNormMulEntryAlu (⟨1939, 99, 190, 0, 4⟩ : FmhaNormMulEntry)) (⟨99, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1940 (fmhaNormMulEntryAlu (⟨1940, 100, 191, 0, 5⟩ : FmhaNormMulEntry)) (⟨100, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1941 (fmhaNormMulEntryAlu (⟨1941, 101, 192, 0, 6⟩ : FmhaNormMulEntry)) (⟨101, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1942 (fmhaNormMulEntryAlu (⟨1942, 102, 193, 0, 7⟩ : FmhaNormMulEntry)) (⟨102, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem fifteenthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (hr1 : r ≠ 103) (hr2 : r ≠ 104)
    (h : runPcs m fifteenthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fifteenthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [fifteenthInter] at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact windowFrame_mul_ne m1' m1'' ctl 1945 (fmhaNormMulEntryAlu (⟨1945, 103, 194, 0, 8⟩ : FmhaNormMulEntry)) (⟨103, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr1
  · exact windowFrame_mul_ne m1' m1'' ctl 1946 (fmhaNormMulEntryAlu (⟨1946, 104, 195, 0, 9⟩ : FmhaNormMulEntry)) (⟨104, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs hr2

set_option maxRecDepth 1000000 in
theorem fifteenthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m fifteenthPrefix = some m1)
    (h2 : runPcs m1 fifteenthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (95 + i) k = fp32Mul (m.state.regs (186 + i) k) (m.state.regs 4 (0 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := fifteenthRun m.state
  have hmap : runPcs m fifteenthPrefix =
      (runLseOps m.state fifteenthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m fifteenthNormEntries fifteenthNormEntries_mem
    rw [show fifteenthNormEntries.map (fun e => e.pc) = fifteenthPrefix from by decide] at hmul
    simpa [fifteenthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (95 + i) k = m1.state.regs (95 + i) k := by
    have hfr := runPcs_frame m1 m' fifteenthInter (95 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [fifteenthInter] at hpc
    rcases hpc with rfl | rfl | rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact windowFrame_mul_ne m1' m1'' ctl 1945 (fmhaNormMulEntryAlu (⟨1945, 103, 194, 0, 8⟩ : FmhaNormMulEntry)) (⟨103, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 95 + i ≠ 103; omega)
    · exact windowFrame_mul_ne m1' m1'' ctl 1946 (fmhaNormMulEntryAlu (⟨1946, 104, 195, 0, 9⟩ : FmhaNormMulEntry)) (⟨104, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (by show 95 + i ≠ 104; omega)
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
theorem fifteenthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m fifteenthPrefix = some m1)
    (h2 : runPcs m1 fifteenthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1947 = some p)
    (hp : parseTlaAddr store1947.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1947.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (186 + row) col) * f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row))) := by
  have hv := fifteenthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (186 + row) = m.state.regs (186 + row) := by
    have hp1 : m1.state.regs (186 + row) = m.state.regs (186 + row) :=
      fifteenthPrefix_frame m m1 (186 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (186 + row) = m1.state.regs (186 + row) :=
      fifteenthInter_frame m1 m' (186 + row) (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      fifteenthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      fifteenthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) (by omega) (by omega) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (95 + row) col =
      fp32Mul (m'.state.regs (186 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (0 + row)]
  have hok' : f32MulOk (m'.state.regs (186 + row) col) (m'.state.regs 4 (0 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (0 + row)]
    exact hok
  have hw : store1947.window? = some ⟨95, 8⟩ := by decide
  have hl : store1947.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨95, 8⟩ store1947 = some p :=
    loadStoreStep_store m'.state mem bti _ store1947 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1947 p 95
    (fun r => 186 + r) (fun _ => 4) (fun r => 0 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (0 + row)] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem sixteenthNormEntries_mem : ∀ e ∈ sixteenthNormEntries, e ∈ fmhaNormMulEntriesAll := by
  intro e he
  apply List.mem_of_mem_drop
  apply List.mem_of_mem_take
  rwa [sixteenthNormEntries_eq_table]

def sixteenthPrefix : List Nat := [1945, 1946, 1948, 1949, 1950, 1951, 1952, 1953]
def sixteenthInter : List Nat := [1954, 1955]

set_option maxRecDepth 1000000 in
theorem sixteenthPrefix_frame (m m' : TlaFullMachine) (r : Nat)
    (hrr : ∀ j : Nat, j < 8 → r ≠ 103 + j)
    (h : runPcs m sixteenthPrefix = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' sixteenthPrefix r h
  intro pc hpc m1' m1'' ctl hs
  simp [sixteenthPrefix] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact windowFrame_mul_ne m1' m1'' ctl 1945 (fmhaNormMulEntryAlu (⟨1945, 103, 194, 0, 8⟩ : FmhaNormMulEntry)) (⟨103, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 0 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1946 (fmhaNormMulEntryAlu (⟨1946, 104, 195, 0, 9⟩ : FmhaNormMulEntry)) (⟨104, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 1 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1948 (fmhaNormMulEntryAlu (⟨1948, 105, 196, 0, 10⟩ : FmhaNormMulEntry)) (⟨105, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 2 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1949 (fmhaNormMulEntryAlu (⟨1949, 106, 197, 0, 11⟩ : FmhaNormMulEntry)) (⟨106, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 3 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1950 (fmhaNormMulEntryAlu (⟨1950, 107, 198, 0, 12⟩ : FmhaNormMulEntry)) (⟨107, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 4 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1951 (fmhaNormMulEntryAlu (⟨1951, 108, 199, 0, 13⟩ : FmhaNormMulEntry)) (⟨108, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 5 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1952 (fmhaNormMulEntryAlu (⟨1952, 109, 200, 0, 14⟩ : FmhaNormMulEntry)) (⟨109, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 6 (by omega))
  · exact windowFrame_mul_ne m1' m1'' ctl 1953 (fmhaNormMulEntryAlu (⟨1953, 110, 201, 0, 15⟩ : FmhaNormMulEntry)) (⟨110, 0, 0, 1, 1, 1⟩ : Grf) (by decide) (by decide) hs (hrr 7 (by omega))

set_option maxRecDepth 1000000 in
theorem sixteenthInter_frame (m m' : TlaFullMachine) (r : Nat)
    (hprot : fmhaProtected r = true)
    (h : runPcs m sixteenthInter = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' sixteenthInter r h
  intro pc hpc m1' m1'' ctl hs
  simp [sixteenthInter] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

set_option maxRecDepth 1000000 in
theorem sixteenthWindowProgramRun (m m1 m' : TlaFullMachine)
    (h1 : runPcs m sixteenthPrefix = some m1)
    (h2 : runPcs m1 sixteenthInter = some m') :
    ∀ i < 8, ∀ k < 16,
      m'.state.regs (103 + i) k = fp32Mul (m.state.regs (194 + i) k) (m.state.regs 4 (8 + i)) := by
  obtain ⟨st1, hrun1, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := sixteenthRun m.state
  have hmap : runPcs m sixteenthPrefix =
      (runLseOps m.state sixteenthNormOps).map (fun st => { m with state := st }) := by
    have hmul := runPcs_mulList m sixteenthNormEntries sixteenthNormEntries_mem
    rw [show sixteenthNormEntries.map (fun e => e.pc) = sixteenthPrefix from by decide] at hmul
    simpa [sixteenthNormOps] using hmul
  have hm1 : m1 = { m with state := st1 } := by
    rw [hmap, hrun1] at h1
    exact (Option.some.inj h1).symm
  intro i hi k hk
  have hframe : m'.state.regs (103 + i) k = m1.state.regs (103 + i) k := by
    have hfr := runPcs_frame m1 m' sixteenthInter (103 + i) h2 ?_
    exact congrFun hfr k
    intro pc hpc m1' m1'' ctl hs
    simp [sixteenthInter] at hpc
    rcases hpc with rfl | rfl
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
    · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) (by first | decide | (simp [fmhaProtected]; omega))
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
theorem sixteenthWindowProgramStore (m m1 m' : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (h1 : runPcs m sixteenthPrefix = some m1)
    (h2 : runPcs m1 sixteenthInter = some m')
    (hstep : TlaBlock2d.loadStoreStep m'.state mem bti store1956 = some p)
    (hp : parseTlaAddr store1956.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1956.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr m'.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (194 + row) col) * f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row))) := by
  have hv := sixteenthWindowProgramRun m m1 m' h1 h2 row hr col (by omega)
  have hsrc : m'.state.regs (194 + row) = m.state.regs (194 + row) := by
    have hp1 : m1.state.regs (194 + row) = m.state.regs (194 + row) :=
      sixteenthPrefix_frame m m1 (194 + row) (fun j hj h => by omega) h1
    have hp2 : m'.state.regs (194 + row) = m1.state.regs (194 + row) :=
      sixteenthInter_frame m1 m' (194 + row) (by first | decide | (simp [fmhaProtected]; omega)) h2
    rw [hp2, hp1]
  have hrec : m'.state.regs 4 = m.state.regs 4 := by
    have hp1 : m1.state.regs 4 = m.state.regs 4 :=
      sixteenthPrefix_frame m m1 4 (fun j hj h => by omega) h1
    have hp2 : m'.state.regs 4 = m1.state.regs 4 :=
      sixteenthInter_frame m1 m' 4 (by first | decide | (simp [fmhaProtected]; omega)) h2
    rw [hp2, hp1]
  have hn : m'.state.regs (103 + row) col =
      fp32Mul (m'.state.regs (194 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [hv, ← congrFun hsrc col, ← congrFun hrec (8 + row)]
  have hok' : f32MulOk (m'.state.regs (194 + row) col) (m'.state.regs 4 (8 + row)) := by
    rw [congrFun hsrc col, congrFun hrec (8 + row)]
    exact hok
  have hw : store1956.window? = some ⟨103, 8⟩ := by decide
  have hl : store1956.isLoadAny = false := by decide
  have hstore : tlaBlock2dStoreW? m'.state mem bti ⟨103, 8⟩ store1956 = some p :=
    loadStoreStep_store m'.state mem bti _ store1956 p hw hl hstep
  have hb := storeWindow_fp32_value_lane m'.state mem bti store1956 p 103
    (fun r => 194 + r) (fun _ => 4) (fun r => 8 + r) hstore a hp row col hr hc ha hn hok'
  rw [congrFun hsrc col, congrFun hrec (8 + row)] at hb
  exact hb

end IntelGpu
