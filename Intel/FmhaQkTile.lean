-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaPhys
public import Intel.FmhaLoadWindowGen

@[expose] public section

/-!
# The QK^T A window tiling

The base-10 A tile is filled by four four-register Q-side loads: PC 1011
(`r10:4`), 1012 (`r14:4`), 1023 (`r18:4`) and 1010 (`r22:4`). This
module proves the tiling composition: after the four loads, every depth
`k < 16` of the `r10` tile reads the memory tile of the load covering it,
with the offset lane.
-/

namespace IntelGpu

def load1011 : TlaBlock2d :=
  ⟨"(W) load.ugm.d32x64t.a32", ⟨32, 0, true⟩, "r10:4", "ss[a0.2][r2:1-0xF240]"⟩

def load1012 : TlaBlock2d :=
  ⟨"(W) load.ugm.d32x64t.a32", ⟨32, 0, true⟩, "r14:4", "ss[a0.2][r2:1-0xF140]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1011 :
    (fmhaParsedAt 1011).bind parseTlaBlock2dInstr = some load1011 := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLoad1012 :
    (fmhaParsedAt 1012).bind parseTlaBlock2dInstr = some load1012 := by
  decide

theorem load1011_active (m k : Nat) (hm : m < 8) (hk : k < 4) :
    load1011.exec.elementActive (aLane m k) = true := by
  unfold load1011 aLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1012_active (m k : Nat) (hm : m < 8) (hk : k < 4) :
    load1012.exec.elementActive (aLane m k) = true := by
  unfold load1012 aLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

/-- A window write leaves registers outside the window alone. -/
theorem writeWindow_out (rf : RegFile) (w : TlaWindow) (e : Exec) (f : Nat → Word)
    (r j : Nat) (h : w.index r j = none) :
    writeWindow rf w e f r j = rf r j := by
  unfold writeWindow
  rw [h]

theorem load1023_active (m k : Nat) (hm : m < 8) (hk : k < 4) :
    load1023.exec.elementActive (aLane m k) = true := by
  unfold load1023 aLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1010_active (m k : Nat) (hm : m < 8) (hk : k < 4) :
    load1010.exec.elementActive (aLane m k) = true := by
  unfold load1010 aLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

/-- A window write leaves registers before or after the window alone. -/
theorem writeWindow_out_n (rf : RegFile) (base c : Nat) (e : Exec) (f : Nat → Word)
    (r j : Nat) (h : r < base ∨ base + c ≤ r) :
    writeWindow rf ⟨base, c⟩ e f r j = rf r j := by
  unfold writeWindow
  rw [TlaWindow.index_none]
  show ¬ (base ≤ r ∧ r < base + c ∧ j < 8)
  omega

/-- The register file after a load, as a window write. -/
theorem loadStep_regs (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (w : TlaWindow) (b : TlaBlock2d) (p : TlaState × TlaMem) (a : TlaAddr)
    (h : tlaBlock2dLoadW? st mem bti w b = some p)
    (hp : parseTlaAddr b.addr = some a) :
    p.1.regs = writeWindow st.regs w b.exec
      (fun l => mem.loadTile (a.effAddr st bti) l) := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only [Option.some.injEq] at h
  cases h
  rfl

set_option maxHeartbeats 4000000 in
/-- Depth `k < 4` of the `r10` tile comes from the `r10:4` load. -/
theorem qkA10_tiled_0 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 p3 p4 : TlaState × TlaMem) (a1 a2 a3 a4 : TlaAddr)
    (h1 : tlaBlock2dLoadW? st mem bti ⟨10, 4⟩ load1011 = some p1)
    (hp1 : parseTlaAddr load1011.addr = some a1)
    (h2 : tlaBlock2dLoadW? p1.1 mem bti ⟨14, 4⟩ load1012 = some p2)
    (hp2 : parseTlaAddr load1012.addr = some a2)
    (h3 : tlaBlock2dLoadW? p2.1 mem bti ⟨18, 4⟩ load1023 = some p3)
    (hp3 : parseTlaAddr load1023.addr = some a3)
    (h4 : tlaBlock2dLoadW? p3.1 mem bti ⟨22, 4⟩ load1010 = some p4)
    (hp4 : parseTlaAddr load1010.addr = some a4)
    (m k : Nat) (hm : m < 8) (hk : k < 4) :
    readTileA p4.1.regs 10 m k = mem.loadTile (a1.effAddr st bti) (aLane m k) := by
  have s1 := loadStep_regs st mem bti ⟨10, 4⟩ load1011 p1 a1 h1 hp1
  have s2 := loadStep_regs p1.1 mem bti ⟨14, 4⟩ load1012 p2 a2 h2 hp2
  have s3 := loadStep_regs p2.1 mem bti ⟨18, 4⟩ load1023 p3 a3 h3 hp3
  have s4 := loadStep_regs p3.1 mem bti ⟨22, 4⟩ load1010 p4 a4 h4 hp4
  unfold readTileA
  rw [s4, s3, s2, s1]
  rw [writeWindow_out_n _ 22 4 _ _ _ _ (by omega),
      writeWindow_out_n _ 18 4 _ _ _ _ (by omega),
      writeWindow_out_n _ 14 4 _ _ _ _ (by omega)]
  exact readTileA_window_c st.regs load1011.exec _ 10 4 m k hm hk
    (load1011_active m k hm hk)

set_option maxHeartbeats 4000000 in
/-- Depth `4 ≤ k < 8` of the `r10` tile comes from the `r14:4` load. -/
theorem qkA10_tiled_1 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 p3 p4 : TlaState × TlaMem) (a1 a2 a3 a4 : TlaAddr)
    (h1 : tlaBlock2dLoadW? st mem bti ⟨10, 4⟩ load1011 = some p1)
    (hp1 : parseTlaAddr load1011.addr = some a1)
    (h2 : tlaBlock2dLoadW? p1.1 mem bti ⟨14, 4⟩ load1012 = some p2)
    (hp2 : parseTlaAddr load1012.addr = some a2)
    (h3 : tlaBlock2dLoadW? p2.1 mem bti ⟨18, 4⟩ load1023 = some p3)
    (hp3 : parseTlaAddr load1023.addr = some a3)
    (h4 : tlaBlock2dLoadW? p3.1 mem bti ⟨22, 4⟩ load1010 = some p4)
    (hp4 : parseTlaAddr load1010.addr = some a4)
    (m k : Nat) (hm : m < 8) (hk0 : 4 ≤ k) (hk : k < 8) :
    readTileA p4.1.regs 10 m k = mem.loadTile (a2.effAddr p1.1 bti) (aLane m (k - 4)) := by
  have s1 := loadStep_regs st mem bti ⟨10, 4⟩ load1011 p1 a1 h1 hp1
  have s2 := loadStep_regs p1.1 mem bti ⟨14, 4⟩ load1012 p2 a2 h2 hp2
  have s3 := loadStep_regs p2.1 mem bti ⟨18, 4⟩ load1023 p3 a3 h3 hp3
  have s4 := loadStep_regs p3.1 mem bti ⟨22, 4⟩ load1010 p4 a4 h4 hp4
  unfold readTileA
  rw [s4, s3, s2, s1]
  rw [writeWindow_out_n _ 22 4 _ _ _ _ (by omega),
      writeWindow_out_n _ 18 4 _ _ _ _ (by omega)]
  have hidx : (⟨14, 4⟩ : TlaWindow).index (10 + k) m = some (aLane m (k - 4)) := by
    unfold TlaWindow.index aLane
    simp only [show (⟨14, 4⟩ : TlaWindow).base = 14 from rfl,
      show (⟨14, 4⟩ : TlaWindow).count = 4 from rfl]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  rw [writeWindow_active _ ⟨14, 4⟩ _ _ _ _ _ hidx]
  exact load1012_active m (k - 4) hm (by omega)

set_option maxHeartbeats 4000000 in
/-- Depth `8 ≤ k < 12` of the `r10` tile comes from the `r18:4` load. -/
theorem qkA10_tiled_2 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 p3 p4 : TlaState × TlaMem) (a1 a2 a3 a4 : TlaAddr)
    (h1 : tlaBlock2dLoadW? st mem bti ⟨10, 4⟩ load1011 = some p1)
    (hp1 : parseTlaAddr load1011.addr = some a1)
    (h2 : tlaBlock2dLoadW? p1.1 mem bti ⟨14, 4⟩ load1012 = some p2)
    (hp2 : parseTlaAddr load1012.addr = some a2)
    (h3 : tlaBlock2dLoadW? p2.1 mem bti ⟨18, 4⟩ load1023 = some p3)
    (hp3 : parseTlaAddr load1023.addr = some a3)
    (h4 : tlaBlock2dLoadW? p3.1 mem bti ⟨22, 4⟩ load1010 = some p4)
    (hp4 : parseTlaAddr load1010.addr = some a4)
    (m k : Nat) (hm : m < 8) (hk0 : 8 ≤ k) (hk : k < 12) :
    readTileA p4.1.regs 10 m k = mem.loadTile (a3.effAddr p2.1 bti) (aLane m (k - 8)) := by
  have s1 := loadStep_regs st mem bti ⟨10, 4⟩ load1011 p1 a1 h1 hp1
  have s2 := loadStep_regs p1.1 mem bti ⟨14, 4⟩ load1012 p2 a2 h2 hp2
  have s3 := loadStep_regs p2.1 mem bti ⟨18, 4⟩ load1023 p3 a3 h3 hp3
  have s4 := loadStep_regs p3.1 mem bti ⟨22, 4⟩ load1010 p4 a4 h4 hp4
  unfold readTileA
  rw [s4, s3, s2, s1]
  rw [writeWindow_out_n _ 22 4 _ _ _ _ (by omega)]
  have hidx : (⟨18, 4⟩ : TlaWindow).index (10 + k) m = some (aLane m (k - 8)) := by
    unfold TlaWindow.index aLane
    simp only [show (⟨18, 4⟩ : TlaWindow).base = 18 from rfl,
      show (⟨18, 4⟩ : TlaWindow).count = 4 from rfl]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  rw [writeWindow_active _ ⟨18, 4⟩ _ _ _ _ _ hidx]
  exact load1023_active m (k - 8) hm (by omega)

set_option maxHeartbeats 4000000 in
/-- Depth `12 ≤ k < 16` of the `r10` tile comes from the `r22:4` load. -/
theorem qkA10_tiled_3 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p1 p2 p3 p4 : TlaState × TlaMem) (a1 a2 a3 a4 : TlaAddr)
    (h1 : tlaBlock2dLoadW? st mem bti ⟨10, 4⟩ load1011 = some p1)
    (hp1 : parseTlaAddr load1011.addr = some a1)
    (h2 : tlaBlock2dLoadW? p1.1 mem bti ⟨14, 4⟩ load1012 = some p2)
    (hp2 : parseTlaAddr load1012.addr = some a2)
    (h3 : tlaBlock2dLoadW? p2.1 mem bti ⟨18, 4⟩ load1023 = some p3)
    (hp3 : parseTlaAddr load1023.addr = some a3)
    (h4 : tlaBlock2dLoadW? p3.1 mem bti ⟨22, 4⟩ load1010 = some p4)
    (hp4 : parseTlaAddr load1010.addr = some a4)
    (m k : Nat) (hm : m < 8) (hk0 : 12 ≤ k) (hk : k < 16) :
    readTileA p4.1.regs 10 m k = mem.loadTile (a4.effAddr p3.1 bti) (aLane m (k - 12)) := by
  have s3 := loadStep_regs p2.1 mem bti ⟨18, 4⟩ load1023 p3 a3 h3 hp3
  have s4 := loadStep_regs p3.1 mem bti ⟨22, 4⟩ load1010 p4 a4 h4 hp4
  unfold readTileA
  rw [s4, s3]
  have hidx : (⟨22, 4⟩ : TlaWindow).index (10 + k) m = some (aLane m (k - 12)) := by
    unfold TlaWindow.index aLane
    simp only [show (⟨22, 4⟩ : TlaWindow).base = 22 from rfl,
      show (⟨22, 4⟩ : TlaWindow).count = 4 from rfl]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  rw [writeWindow_active _ ⟨22, 4⟩ _ _ _ _ _ hidx]
  exact load1010_active m (k - 12) hm (by omega)

end IntelGpu
