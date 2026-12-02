-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaLoad

@[expose] public section

/-!
# The remaining V-tile reloads

The PV schedule reloads the V windows with six `load_block2d` loads.
`Intel/TlaFmhaLoad.lean` bridges PC 1543 to the `r46` BF16 B tile. This
module does the same for the other five loads: PCs 1545, 1606 and 1636
feed the `r30` tile, and PCs 1609 and 1624 feed the `r46` tile.
-/

namespace IntelGpu

def load1545 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16v.a64", ⟨128, 0, true⟩, "r30:16", "[r11:1]"⟩

def load1606 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16v.a64", ⟨128, 0, true⟩, "r30:16", "[r8:1]"⟩

def load1609 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16v.a64", ⟨128, 0, true⟩, "r46:16", "[r10:1]"⟩

def load1624 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16v.a64", ⟨128, 0, true⟩, "r46:16", "[r254:1]"⟩

def load1636 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16v.a64", ⟨128, 0, true⟩, "r30:16", "[r253:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1545 :
    (fmhaParsedAt 1545).bind parseTlaBlock2dPlain = some load1545 := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLoad1606 :
    (fmhaParsedAt 1606).bind parseTlaBlock2dPlain = some load1606 := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLoad1609 :
    (fmhaParsedAt 1609).bind parseTlaBlock2dPlain = some load1609 := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLoad1624 :
    (fmhaParsedAt 1624).bind parseTlaBlock2dPlain = some load1624 := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLoad1636 :
    (fmhaParsedAt 1636).bind parseTlaBlock2dPlain = some load1636 := by
  decide

theorem load1545_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1545.exec.elementActive (n * 8 + k / 2) = true := by
  unfold load1545 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1606_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1606.exec.elementActive (n * 8 + k / 2) = true := by
  unfold load1606 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1609_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1609.exec.elementActive (n * 8 + k / 2) = true := by
  unfold load1609 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1624_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1624.exec.elementActive (n * 8 + k / 2) = true := by
  unfold load1624 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1636_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1636.exec.elementActive (n * 8 + k / 2) = true := by
  unfold load1636 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1545_bLane_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1545.exec.elementActive (bLane n k) = true := by
  unfold load1545 bLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1606_bLane_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1606.exec.elementActive (bLane n k) = true := by
  unfold load1606 bLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1609_bLane_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1609.exec.elementActive (bLane n k) = true := by
  unfold load1609 bLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1624_bLane_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1624.exec.elementActive (bLane n k) = true := by
  unfold load1624 bLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1636_bLane_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1636.exec.elementActive (bLane n k) = true := by
  unfold load1636 bLane Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1545_feeds_bf16B (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨30, 16⟩ load1545 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1545.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1545.exec.elementActive (bLane n k) = true) :
    bf16ReadB (flat p.1.regs) 30 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k))) :=
  loadWindow_feeds_bf16ReadB st mem bti load1545 30 p h a hp k n hk hn ha

theorem load1606_feeds_bf16B (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨30, 16⟩ load1606 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1606.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1606.exec.elementActive (bLane n k) = true) :
    bf16ReadB (flat p.1.regs) 30 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k))) :=
  loadWindow_feeds_bf16ReadB st mem bti load1606 30 p h a hp k n hk hn ha

theorem load1609_feeds_bf16B (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨46, 16⟩ load1609 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1609.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1609.exec.elementActive (bLane n k) = true) :
    bf16ReadB (flat p.1.regs) 46 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k))) :=
  loadWindow_feeds_bf16ReadB st mem bti load1609 46 p h a hp k n hk hn ha

theorem load1624_feeds_bf16B (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨46, 16⟩ load1624 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1624.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1624.exec.elementActive (bLane n k) = true) :
    bf16ReadB (flat p.1.regs) 46 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k))) :=
  loadWindow_feeds_bf16ReadB st mem bti load1624 46 p h a hp k n hk hn ha

theorem load1636_feeds_bf16B (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨30, 16⟩ load1636 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1636.addr = some a)
    (k n : Nat) (hk : k < 16) (hn : n < 8)
    (ha : load1636.exec.elementActive (bLane n k) = true) :
    bf16ReadB (flat p.1.regs) 30 k n =
      bf16Word (bf16Lo (mem.loadTile (a.effAddr st bti) (bLane n k))) :=
  loadWindow_feeds_bf16ReadB st mem bti load1636 30 p h a hp k n hk hn ha

end IntelGpu
