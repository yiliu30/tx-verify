-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueOrderAll

@[expose] public section

/-!
# Full-prefix window stores

Each window store is reached from the full store-erased epilogue prefix.
The prefix is decomposed into earlier windows' mul blocks and their
following housekeeping groups; the existing per-window frames keep the
sources and the reciprocal register intact, so the stage-455 store
theorem applies at the prefix end state.
-/

namespace IntelGpu

set_option maxRecDepth 1000000

theorem option_bind_some {α β : Type} (o : Option α) (f : α → Option β) {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

theorem runPcs_three (m : TlaFullMachine) (a b c : List Nat) (mE : TlaFullMachine)
    (h : runPcs m (a ++ (b ++ c)) = some mE) :
    ∃ m1 m2, runPcs m a = some m1 ∧ runPcs m1 b = some m2 ∧ runPcs m2 c = some mE := by
  rw [runPcs_append] at h
  obtain ⟨m1, h1, h2⟩ := option_bind_some (runPcs m a) (fun m1 => runPcs m1 (b ++ c)) h
  rw [runPcs_append] at h2
  obtain ⟨m2, h3, h4⟩ := option_bind_some (runPcs m1 b) (fun m2 => runPcs m2 c) h2
  exact ⟨m1, m2, h1, h3, h4⟩

theorem runPcs_pieces_frame (m m' : TlaFullMachine) (pieces : List (List Nat)) (r : Nat)
    (hf : ∀ piece ∈ pieces, ∀ (m1 m1' : TlaFullMachine), runPcs m1 piece = some m1' →
        m1'.state.regs r = m1.state.regs r)
    (h : runPcs m pieces.flatten = some m') :
    m'.state.regs r = m.state.regs r := by
  induction pieces generalizing m with
  | nil =>
      have hm : m = m' := by simpa [runPcs] using h
      rw [← hm]
  | cons p rest ih =>
      rw [List.flatten_cons, runPcs_append] at h
      cases hp : runPcs m p with
      | none => simp [hp] at h
      | some m1 =>
          simp [hp] at h
          have h1 : m1.state.regs r = m.state.regs r := hf p (by simp) m m1 hp
          have h2 : m'.state.regs r = m1.state.regs r :=
            ih m1 (fun q hq m1' m1'' hq' => hf q (List.mem_cons_of_mem p hq) m1' m1'' hq') h
          rw [h2, h1]


def secondHk : List Nat := [1794, 1795]

set_option maxRecDepth 1000000 in
theorem secondHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m secondHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' secondHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [secondHk] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def thirdHk : List Nat := [1805, 1806]

set_option maxRecDepth 1000000 in
theorem thirdHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m thirdHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' thirdHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [thirdHk] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def fourthHk : List Nat := [1816, 1817, 1818]

set_option maxRecDepth 1000000 in
theorem fourthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m fourthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fourthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [fourthHk] at hpc
  rcases hpc with rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def fifthHk : List Nat := [1828, 1829]

set_option maxRecDepth 1000000 in
theorem fifthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m fifthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fifthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [fifthHk] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def sixthHk : List Nat := [1839, 1840, 1841]

set_option maxRecDepth 1000000 in
theorem sixthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m sixthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' sixthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [sixthHk] at hpc
  rcases hpc with rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def seventhHk : List Nat := [1851, 1852]

set_option maxRecDepth 1000000 in
theorem seventhHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m seventhHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' seventhHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [seventhHk] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def eighthHk : List Nat := [1862, 1863, 1864]

set_option maxRecDepth 1000000 in
theorem eighthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m eighthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' eighthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [eighthHk] at hpc
  rcases hpc with rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def ninthHk : List Nat := [1874, 1875]

set_option maxRecDepth 1000000 in
theorem ninthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m ninthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' ninthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [ninthHk] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def tenthHk : List Nat := [1885, 1886, 1887]

set_option maxRecDepth 1000000 in
theorem tenthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m tenthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' tenthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [tenthHk] at hpc
  rcases hpc with rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def eleventhHk : List Nat := [1897, 1898]

set_option maxRecDepth 1000000 in
theorem eleventhHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m eleventhHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' eleventhHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [eleventhHk] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def twelfthHk : List Nat := [1908, 1909, 1910]

set_option maxRecDepth 1000000 in
theorem twelfthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m twelfthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' twelfthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [twelfthHk] at hpc
  rcases hpc with rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def thirteenthHk : List Nat := [1920, 1921]

set_option maxRecDepth 1000000 in
theorem thirteenthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m thirteenthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' thirteenthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [thirteenthHk] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def fourteenthHk : List Nat := [1931, 1932, 1933]

set_option maxRecDepth 1000000 in
theorem fourteenthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m fourteenthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fourteenthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [fourteenthHk] at hpc
  rcases hpc with rfl | rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def fifteenthHk : List Nat := [1943, 1944]

set_option maxRecDepth 1000000 in
theorem fifteenthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m fifteenthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' fifteenthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [fifteenthHk] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def sixteenthHk : List Nat := [1954, 1955]

set_option maxRecDepth 1000000 in
theorem sixteenthHk_frame (m m' : TlaFullMachine) (r : Nat) (hprot : fmhaProtected r = true)
    (h : runPcs m sixteenthHk = some m') :
    m'.state.regs r = m.state.regs r := by
  apply runPcs_frame m m' sixteenthHk r h
  intro pc hpc m1' m1'' ctl hs
  simp [sixteenthHk] at hpc
  rcases hpc with rfl | rfl
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot
  · exact fmhaEpilogueStep_safe_prot m1' m1'' _ ctl hs (by decide) hprot

def secondFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondInter]).flatten

set_option maxRecDepth 1000000 in
theorem secondFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m secondFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1798 = some p)
    (hp : parseTlaAddr store1798.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1798.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (82 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row))) := by
  have hE' : runPcs m ([w1Prefix].flatten ++ (secondPrefix ++ secondInter)) = some mE := by
    rw [show secondFullPrefix = [w1Prefix].flatten ++ (secondPrefix ++ secondInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix].flatten secondPrefix secondInter mE hE'
  have fs : mA.state.regs (82 + row) = m.state.regs (82 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix] (82 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl
    · exact w1Prefix_frame m1' m1'' (82 + row) (fun j hj h => by omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
  have hokA : f32MulOk (mA.state.regs (82 + row) col) (mA.state.regs 4 (8 + row)) := by
    rw [congrFun fs col, congrFun f4 (8 + row)]
    exact hok
  have hb := secondWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (8 + row)] at hb
  exact hb

def thirdFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdInter]).flatten

set_option maxRecDepth 1000000 in
theorem thirdFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m thirdFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1809 = some p)
    (hp : parseTlaAddr store1809.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1809.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (90 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk].flatten ++ (thirdPrefix ++ thirdInter)) = some mE := by
    rw [show thirdFullPrefix = [w1Prefix, secondPrefix, secondHk].flatten ++ (thirdPrefix ++ thirdInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk].flatten thirdPrefix thirdInter mE hE'
  have fs : mA.state.regs (90 + row) = m.state.regs (90 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk] (90 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (90 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (90 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (90 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (90 + row) col) (mA.state.regs 4 (0 + row)) := by
    rw [congrFun fs col, congrFun f4 (0 + row)]
    exact hok
  have hb := thirdWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (0 + row)] at hb
  exact hb

def fourthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthInter]).flatten

set_option maxRecDepth 1000000 in
theorem fourthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m fourthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1821 = some p)
    (hp : parseTlaAddr store1821.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1821.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (98 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk].flatten ++ (fourthPrefix ++ fourthInter)) = some mE := by
    rw [show fourthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk].flatten ++ (fourthPrefix ++ fourthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk].flatten fourthPrefix fourthInter mE hE'
  have fs : mA.state.regs (98 + row) = m.state.regs (98 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk] (98 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (98 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (98 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (98 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (98 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (98 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (98 + row) col) (mA.state.regs 4 (8 + row)) := by
    rw [congrFun fs col, congrFun f4 (8 + row)]
    exact hok
  have hb := fourthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (8 + row)] at hb
  exact hb

def fifthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthInter]).flatten

set_option maxRecDepth 1000000 in
theorem fifthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m fifthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1832 = some p)
    (hp : parseTlaAddr store1832.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1832.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (106 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk].flatten ++ (fifthPrefix ++ fifthInter)) = some mE := by
    rw [show fifthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk].flatten ++ (fifthPrefix ++ fifthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk].flatten fifthPrefix fifthInter mE hE'
  have fs : mA.state.regs (106 + row) = m.state.regs (106 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk] (106 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (106 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (106 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (106 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (106 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (106 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (106 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (106 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (106 + row) col) (mA.state.regs 4 (0 + row)) := by
    rw [congrFun fs col, congrFun f4 (0 + row)]
    exact hok
  have hb := fifthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (0 + row)] at hb
  exact hb

def sixthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthInter]).flatten

set_option maxRecDepth 1000000 in
theorem sixthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m sixthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1844 = some p)
    (hp : parseTlaAddr store1844.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1844.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (114 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk].flatten ++ (sixthPrefix ++ sixthInter)) = some mE := by
    rw [show sixthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk].flatten ++ (sixthPrefix ++ sixthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk].flatten sixthPrefix sixthInter mE hE'
  have fs : mA.state.regs (114 + row) = m.state.regs (114 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk] (114 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (114 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (114 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (114 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (114 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (114 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (114 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (114 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (114 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (114 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (114 + row) col) (mA.state.regs 4 (8 + row)) := by
    rw [congrFun fs col, congrFun f4 (8 + row)]
    exact hok
  have hb := sixthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (8 + row)] at hb
  exact hb

def seventhFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhInter]).flatten

set_option maxRecDepth 1000000 in
theorem seventhFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m seventhFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1855 = some p)
    (hp : parseTlaAddr store1855.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1855.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (122 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk].flatten ++ (seventhPrefix ++ seventhInter)) = some mE := by
    rw [show seventhFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk].flatten ++ (seventhPrefix ++ seventhInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk].flatten seventhPrefix seventhInter mE hE'
  have fs : mA.state.regs (122 + row) = m.state.regs (122 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk] (122 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (122 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (122 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (122 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (122 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (122 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (122 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (122 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (122 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (122 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (122 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (122 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (122 + row) col) (mA.state.regs 4 (0 + row)) := by
    rw [congrFun fs col, congrFun f4 (0 + row)]
    exact hok
  have hb := seventhWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (0 + row)] at hb
  exact hb

def eighthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthInter]).flatten

set_option maxRecDepth 1000000 in
theorem eighthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m eighthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1867 = some p)
    (hp : parseTlaAddr store1867.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1867.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (130 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk].flatten ++ (eighthPrefix ++ eighthInter)) = some mE := by
    rw [show eighthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk].flatten ++ (eighthPrefix ++ eighthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk].flatten eighthPrefix eighthInter mE hE'
  have fs : mA.state.regs (130 + row) = m.state.regs (130 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk] (130 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (130 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (130 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (130 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (130 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (130 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (130 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (130 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (130 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (130 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (130 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (130 + row) (by simp [fmhaProtected]; omega) hp'
    · exact seventhPrefix_frame m1' m1'' (130 + row) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' (130 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact seventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (130 + row) col) (mA.state.regs 4 (8 + row)) := by
    rw [congrFun fs col, congrFun f4 (8 + row)]
    exact hok
  have hb := eighthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (8 + row)] at hb
  exact hb

def ninthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthInter]).flatten

set_option maxRecDepth 1000000 in
theorem ninthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m ninthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1878 = some p)
    (hp : parseTlaAddr store1878.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1878.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (138 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk].flatten ++ (ninthPrefix ++ ninthInter)) = some mE := by
    rw [show ninthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk].flatten ++ (ninthPrefix ++ ninthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk].flatten ninthPrefix ninthInter mE hE'
  have fs : mA.state.regs (138 + row) = m.state.regs (138 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk] (138 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (138 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (138 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (138 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (138 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (138 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (138 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (138 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (138 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (138 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (138 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (138 + row) (by simp [fmhaProtected]; omega) hp'
    · exact seventhPrefix_frame m1' m1'' (138 + row) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' (138 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eighthPrefix_frame m1' m1'' (138 + row) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' (138 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact seventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eighthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (138 + row) col) (mA.state.regs 4 (0 + row)) := by
    rw [congrFun fs col, congrFun f4 (0 + row)]
    exact hok
  have hb := ninthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (0 + row)] at hb
  exact hb

def tenthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthInter]).flatten

set_option maxRecDepth 1000000 in
theorem tenthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m tenthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1890 = some p)
    (hp : parseTlaAddr store1890.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1890.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (146 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk].flatten ++ (tenthPrefix ++ tenthInter)) = some mE := by
    rw [show tenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk].flatten ++ (tenthPrefix ++ tenthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk].flatten tenthPrefix tenthInter mE hE'
  have fs : mA.state.regs (146 + row) = m.state.regs (146 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk] (146 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (146 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (146 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (146 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (146 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (146 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (146 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (146 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (146 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (146 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (146 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (146 + row) (by simp [fmhaProtected]; omega) hp'
    · exact seventhPrefix_frame m1' m1'' (146 + row) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' (146 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eighthPrefix_frame m1' m1'' (146 + row) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' (146 + row) (by simp [fmhaProtected]; omega) hp'
    · exact ninthPrefix_frame m1' m1'' (146 + row) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' (146 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact seventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eighthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact ninthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (146 + row) col) (mA.state.regs 4 (8 + row)) := by
    rw [congrFun fs col, congrFun f4 (8 + row)]
    exact hok
  have hb := tenthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (8 + row)] at hb
  exact hb

def eleventhFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhInter]).flatten

set_option maxRecDepth 1000000 in
theorem eleventhFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m eleventhFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1901 = some p)
    (hp : parseTlaAddr store1901.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1901.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (154 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk].flatten ++ (eleventhPrefix ++ eleventhInter)) = some mE := by
    rw [show eleventhFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk].flatten ++ (eleventhPrefix ++ eleventhInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk].flatten eleventhPrefix eleventhInter mE hE'
  have fs : mA.state.regs (154 + row) = m.state.regs (154 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk] (154 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (154 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (154 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (154 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (154 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (154 + row) (by simp [fmhaProtected]; omega) hp'
    · exact seventhPrefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' (154 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eighthPrefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' (154 + row) (by simp [fmhaProtected]; omega) hp'
    · exact ninthPrefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' (154 + row) (by simp [fmhaProtected]; omega) hp'
    · exact tenthPrefix_frame m1' m1'' (154 + row) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' (154 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact seventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eighthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact ninthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact tenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (154 + row) col) (mA.state.regs 4 (0 + row)) := by
    rw [congrFun fs col, congrFun f4 (0 + row)]
    exact hok
  have hb := eleventhWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (0 + row)] at hb
  exact hb

def twelfthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthInter]).flatten

set_option maxRecDepth 1000000 in
theorem twelfthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m twelfthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1913 = some p)
    (hp : parseTlaAddr store1913.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1913.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (162 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk].flatten ++ (twelfthPrefix ++ twelfthInter)) = some mE := by
    rw [show twelfthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk].flatten ++ (twelfthPrefix ++ twelfthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk].flatten twelfthPrefix twelfthInter mE hE'
  have fs : mA.state.regs (162 + row) = m.state.regs (162 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk] (162 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
    · exact seventhPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eighthPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
    · exact ninthPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
    · exact tenthPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eleventhPrefix_frame m1' m1'' (162 + row) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' (162 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact seventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eighthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact ninthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact tenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eleventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (162 + row) col) (mA.state.regs 4 (8 + row)) := by
    rw [congrFun fs col, congrFun f4 (8 + row)]
    exact hok
  have hb := twelfthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (8 + row)] at hb
  exact hb

def thirteenthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthInter]).flatten

set_option maxRecDepth 1000000 in
theorem thirteenthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m thirteenthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1924 = some p)
    (hp : parseTlaAddr store1924.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1924.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (170 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk].flatten ++ (thirteenthPrefix ++ thirteenthInter)) = some mE := by
    rw [show thirteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk].flatten ++ (thirteenthPrefix ++ thirteenthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk].flatten thirteenthPrefix thirteenthInter mE hE'
  have fs : mA.state.regs (170 + row) = m.state.regs (170 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk] (170 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact seventhPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eighthPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact ninthPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact tenthPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eleventhPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
    · exact twelfthPrefix_frame m1' m1'' (170 + row) (fun j hj h => by omega) hp'
    · exact twelfthHk_frame m1' m1'' (170 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact seventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eighthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact ninthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact tenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eleventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact twelfthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact twelfthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (170 + row) col) (mA.state.regs 4 (0 + row)) := by
    rw [congrFun fs col, congrFun f4 (0 + row)]
    exact hok
  have hb := thirteenthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (0 + row)] at hb
  exact hb

def fourteenthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthInter]).flatten

set_option maxRecDepth 1000000 in
theorem fourteenthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m fourteenthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1936 = some p)
    (hp : parseTlaAddr store1936.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1936.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (178 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk].flatten ++ (fourteenthPrefix ++ fourteenthInter)) = some mE := by
    rw [show fourteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk].flatten ++ (fourteenthPrefix ++ fourteenthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk].flatten fourteenthPrefix fourteenthInter mE hE'
  have fs : mA.state.regs (178 + row) = m.state.regs (178 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk] (178 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact seventhPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eighthPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact ninthPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact tenthPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eleventhPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact twelfthPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact twelfthHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirteenthPrefix_frame m1' m1'' (178 + row) (fun j hj h => by omega) hp'
    · exact thirteenthHk_frame m1' m1'' (178 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact seventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eighthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact ninthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact tenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eleventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact twelfthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact twelfthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirteenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirteenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (178 + row) col) (mA.state.regs 4 (8 + row)) := by
    rw [congrFun fs col, congrFun f4 (8 + row)]
    exact hok
  have hb := fourteenthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (8 + row)] at hb
  exact hb

def fifteenthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthInter]).flatten

set_option maxRecDepth 1000000 in
theorem fifteenthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m fifteenthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1947 = some p)
    (hp : parseTlaAddr store1947.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1947.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (186 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk].flatten ++ (fifteenthPrefix ++ fifteenthInter)) = some mE := by
    rw [show fifteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk].flatten ++ (fifteenthPrefix ++ fifteenthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk].flatten fifteenthPrefix fifteenthInter mE hE'
  have fs : mA.state.regs (186 + row) = m.state.regs (186 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk] (186 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact seventhPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eighthPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact ninthPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact tenthPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eleventhPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact twelfthPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact twelfthHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirteenthPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact thirteenthHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourteenthPrefix_frame m1' m1'' (186 + row) (fun j hj h => by omega) hp'
    · exact fourteenthHk_frame m1' m1'' (186 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact seventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eighthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact ninthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact tenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eleventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact twelfthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact twelfthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirteenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirteenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourteenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourteenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (186 + row) col) (mA.state.regs 4 (0 + row)) := by
    rw [congrFun fs col, congrFun f4 (0 + row)]
    exact hok
  have hb := fifteenthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (0 + row)] at hb
  exact hb

def sixteenthFullPrefix : List Nat := ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk, sixteenthPrefix, sixteenthInter]).flatten

set_option maxRecDepth 1000000 in
theorem sixteenthFullProgramStore (m mE : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hE : runPcs m sixteenthFullPrefix = some mE)
    (hstep : TlaBlock2d.loadStoreStep mE.state mem bti store1956 = some p)
    (hp : parseTlaAddr store1956.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1956.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mE.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (194 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row))) := by
  have hE' : runPcs m ([w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk].flatten ++ (sixteenthPrefix ++ sixteenthInter)) = some mE := by
    rw [show sixteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk].flatten ++ (sixteenthPrefix ++ sixteenthInter) from by decide] at hE
    exact hE
  obtain ⟨mA, m1, hA, h1, h2⟩ := runPcs_three m [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk].flatten sixteenthPrefix sixteenthInter mE hE'
  have fs : mA.state.regs (194 + row) = m.state.regs (194 + row) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk] (194 + row) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirdPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact sixthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact seventhPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eighthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact ninthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact tenthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact eleventhPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact twelfthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact twelfthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact thirteenthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact thirteenthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fourteenthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact fourteenthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
    · exact fifteenthPrefix_frame m1' m1'' (194 + row) (fun j hj h => by omega) hp'
    · exact fifteenthHk_frame m1' m1'' (194 + row) (by simp [fmhaProtected]; omega) hp'
  have f4 : mA.state.regs (4) = m.state.regs (4) := by
    apply runPcs_pieces_frame m mA [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk] (4) ?_ hA
    intro piece hpc m1' m1'' hp'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1Prefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact secondHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirdPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirdHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact sixthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact sixthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact seventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact seventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eighthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eighthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact ninthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact ninthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact tenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact tenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact eleventhPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact eleventhHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact twelfthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact twelfthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact thirteenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact thirteenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fourteenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fourteenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
    · exact fifteenthPrefix_frame m1' m1'' (4) (fun j hj h => by omega) hp'
    · exact fifteenthHk_frame m1' m1'' 4 (by first | decide | (simp [fmhaProtected]; omega)) hp'
  have hokA : f32MulOk (mA.state.regs (194 + row) col) (mA.state.regs 4 (8 + row)) := by
    rw [congrFun fs col, congrFun f4 (8 + row)]
    exact hok
  have hb := sixteenthWindowProgramStore mA m1 mE mem bti p a h1 h2 hstep hp
    row col hr hc ha hokA
  rw [congrFun fs col, congrFun f4 (8 + row)] at hb
  exact hb

end IntelGpu
