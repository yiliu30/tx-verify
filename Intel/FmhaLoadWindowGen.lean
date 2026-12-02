-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaLoad

@[expose] public section

/-!
# Count-generic load windows

The load-to-tile bridges are generalized from the fixed 16- and 31-
register windows to an arbitrary window `⟨base, c⟩`, with the explicit
side conditions that the read lane lies inside the window. The QK^T
operand reloads are then instantiated: PC 1024 (an eight-register
`r10:8` load feeding the BF16 B read) and PC 1010 (a four-register
`r22:4` load feeding the A read).
-/

namespace IntelGpu

set_option maxHeartbeats 4000000 in
theorem readTileA_window_c (rf : RegFile) (e : Exec) (f : Nat → Word)
    (base c m k : Nat) (hm : m < 8) (hk : k < c)
    (ha : e.elementActive (aLane m k) = true) :
    readTileA (writeWindow rf ⟨base, c⟩ e f) base m k = f (aLane m k) := by
  unfold readTileA aLane
  change writeWindow rf ⟨base, c⟩ e f (base + k) m = f (k * 8 + m)
  have hbc : base ≤ base + k := by omega
  have hlt : base + k < base + c := by omega
  have hsub : base + k - base = k := by omega
  have hidx : (⟨base, c⟩ : TlaWindow).index (base + k) m = some (k * 8 + m) := by
    unfold TlaWindow.index
    rw [ite_eq_left ⟨hbc, hlt, hm⟩]
    congr 1
    rw [hsub]
  rw [writeWindow_active rf ⟨base, c⟩ e f (base + k) m (k * 8 + m) hidx ha]

set_option maxHeartbeats 4000000 in
theorem readTileB_window_c (rf : RegFile) (e : Exec) (f : Nat → Word)
    (base c k n : Nat) (hn : n < 8) (hk : k < 16) (hc : n + k / 8 < c)
    (ha : e.elementActive (bLane n k) = true) :
    readTileB (flat (writeWindow rf ⟨base, c⟩ e f)) base 0 k n =
      f (bLane n k) := by
  unfold readTileB flat bLane
  simp only [Nat.zero_add]
  change writeWindow rf ⟨base, c⟩ e f (base + n + k / 8) (k % 8) =
    f (n * 8 + (k / 8) * 8 + k % 8)
  have hbc : base ≤ base + n + k / 8 := by omega
  have hlt : base + n + k / 8 < base + c := by omega
  have hk8 : k % 8 < 8 := Nat.mod_lt _ (by decide)
  have hsub : base + n + k / 8 - base = n + k / 8 := by omega
  have hidx : (⟨base, c⟩ : TlaWindow).index (base + n + k / 8) (k % 8) =
      some (n * 8 + (k / 8) * 8 + k % 8) := by
    unfold TlaWindow.index
    rw [ite_eq_left ⟨hbc, hlt, hk8⟩]
    congr 1
    rw [hsub]
    omega
  rw [writeWindow_active rf ⟨base, c⟩ e f (base + n + k / 8) (k % 8)
    (n * 8 + (k / 8) * 8 + k % 8) hidx ha]

set_option maxHeartbeats 4000000 in
/-- A count-generic load feeds the A tile read on the lanes it covers. -/
theorem loadWindow_feeds_readTileA_c (st : TlaState) (mem : TlaMem)
    (bti : Nat → Word) (b : TlaBlock2d) (base c : Nat) (p : TlaState × TlaMem)
    (h : tlaBlock2dLoadW? st mem bti ⟨base, c⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (m k : Nat) (hm : m < 8) (hk : k < c)
    (ha : b.exec.elementActive (aLane m k) = true) :
    readTileA p.1.regs base m k = mem.loadTile (a.effAddr st bti) (aLane m k) := by
  let f : Nat → Word := fun l => mem.loadTile (a.effAddr st bti) l
  have hstep : tlaBlock2dLoadW? st mem bti ⟨base, c⟩ b =
      some ({ st with regs := writeWindow st.regs ⟨base, c⟩ b.exec f }, mem) := by
    simp [tlaBlock2dLoadW?, hp, f]
  rw [hstep] at h
  cases h
  exact readTileA_window_c st.regs b.exec f base c m k hm hk ha

set_option maxHeartbeats 4000000 in
/-- A count-generic load feeds the B tile read on the lanes it covers. -/
theorem loadWindow_feeds_readTileB_c (st : TlaState) (mem : TlaMem)
    (bti : Nat → Word) (b : TlaBlock2d) (base c : Nat) (p : TlaState × TlaMem)
    (h : tlaBlock2dLoadW? st mem bti ⟨base, c⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8) (hc : n + k / 8 < c)
    (ha : b.exec.elementActive (bLane n k) = true) :
    readTileB (flat p.1.regs) base 0 k n =
      mem.loadTile (a.effAddr st bti) (bLane n k) := by
  let f : Nat → Word := fun l => mem.loadTile (a.effAddr st bti) l
  have hstep : tlaBlock2dLoadW? st mem bti ⟨base, c⟩ b =
      some ({ st with regs := writeWindow st.regs ⟨base, c⟩ b.exec f }, mem) := by
    simp [tlaBlock2dLoadW?, hp, f]
  rw [hstep] at h
  cases h
  exact readTileB_window_c st.regs b.exec f base c k n hn hk hc ha

set_option maxHeartbeats 4000000 in
/-- A count-generic load feeds the BF16 B read on the lanes it covers. -/
theorem loadWindow_feeds_bf16ReadB_c (st : TlaState) (mem : TlaMem)
    (bti : Nat → Word) (b : TlaBlock2d) (base c : Nat) (p : TlaState × TlaMem)
    (h : tlaBlock2dLoadW? st mem bti ⟨base, c⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8) (hc : n + k / 8 < c)
    (ha : b.exec.elementActive (bLane n k) = true) :
    bf16ReadB (flat p.1.regs) base k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k))) := by
  unfold bf16ReadB
  rw [loadWindow_feeds_readTileB_c st mem bti b base c p h a hp k n hk hn hc ha]

/-- The `r10:8` QK^T B reload at PC 1024. -/
def qkLoad1024 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d32t.a64", ⟨64, 0, true⟩, "r10:8", "[r18:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseQkLoad1024 :
    (fmhaParsedAt 1024).bind parseTlaBlock2dPlain = some qkLoad1024 := by
  decide

theorem qkLoad1024_active (n k : Nat) (hn : n < 8) (hk : k < 16)
    (hc : n + k / 8 < 8) :
    qkLoad1024.exec.elementActive (bLane n k) = true := by
  unfold qkLoad1024 bLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

set_option maxHeartbeats 4000000 in
/-- PC 1024 feeds the `r10` BF16 B tile on the lanes it covers. -/
theorem qkLoad1024_feeds_bf16B (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨10, 8⟩ qkLoad1024 = some p)
    (a : TlaAddr) (hp : parseTlaAddr qkLoad1024.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8) (hc : n + k / 8 < 8)
    (ha : qkLoad1024.exec.elementActive (bLane n k) = true) :
    bf16ReadB (flat p.1.regs) 10 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k))) :=
  loadWindow_feeds_bf16ReadB_c st mem bti qkLoad1024 10 8 p h a hp k n hk hn hc ha

/-- The `r22:4` QK^T A reload at PC 1010. -/
def qkLoad1010 : TlaBlock2d :=
  ⟨"(W) load.ugm.d32x64t.a32", ⟨32, 0, true⟩, "r22:4", "ss[a0.2][r2:1-0xFD00]"⟩

set_option maxRecDepth 1000000 in
theorem parseQkLoad1010 :
    (fmhaParsedAt 1010).bind parseTlaBlock2dInstr = some qkLoad1010 := by
  decide

theorem qkLoad1010_active (m k : Nat) (hm : m < 8) (hk : k < 4) :
    qkLoad1010.exec.elementActive (aLane m k) = true := by
  unfold qkLoad1010 aLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

set_option maxHeartbeats 4000000 in
/-- PC 1010 feeds the `r22` A tile on the four registers it covers. -/
theorem qkLoad1010_feeds_readTileA (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨22, 4⟩ qkLoad1010 = some p)
    (a : TlaAddr) (hp : parseTlaAddr qkLoad1010.addr = some a)
    (m k : Nat) (hm : m < 8) (hk : k < 4)
    (ha : qkLoad1010.exec.elementActive (aLane m k) = true) :
    readTileA p.1.regs 22 m k = mem.loadTile (a.effAddr st bti) (aLane m k) :=
  loadWindow_feeds_readTileA_c st mem bti qkLoad1010 22 4 p h a hp m k hm hk ha

end IntelGpu
