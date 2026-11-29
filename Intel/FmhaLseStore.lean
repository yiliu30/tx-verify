-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseLog
public import Intel.TlaPlain

@[expose] public section

/-!
# The final LSE store

PC 2683 is the last LSE output store: `store.ugm.d32.a64 [r4:2], r3:1`.
The single-register window writes the eight LSE values from `r3`.
-/

namespace IntelGpu

/-- PC 2683: `store.ugm.d32.a64 [r4:2], r3:1`. -/
def lseStore : TlaBlock2d :=
  ⟨"store.ugm.d32.a64", ⟨8, 0, true⟩, "r3:1", "[r4:2]"⟩

set_option maxRecDepth 1000000 in
theorem parseLseStore :
    (lseParsedAt 2683).bind parseTlaBlock2dPlainStore = some lseStore := by
  decide

theorem laneReg_3 (col : Nat) (hc : col < 8) :
    (⟨3, 1⟩ : TlaWindow).laneReg col = 3 := by
  unfold TlaWindow.laneReg
  rw [Nat.div_eq_of_lt hc, Nat.add_zero]

theorem laneElem_3 (col : Nat) (hc : col < 8) :
    (⟨3, 1⟩ : TlaWindow).laneElem col = col := by
  unfold TlaWindow.laneElem
  exact Nat.mod_eq_of_lt hc

/-- A store through `r3:1` writes `readTileC st.regs 3`. -/
theorem store3_readTileC (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem)
    (h : tlaBlock2dStoreW? st mem bti ⟨3, 1⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (col : Nat) (hc : col < 8)
    (ha : b.exec.elementActive col = true) :
    p.2.loadTile (a.effAddr st bti) col = readTileC st.regs 3 0 col := by
  have hw := tlaBlock2dStoreW?_lane st mem bti ⟨3, 1⟩ b p h a hp col
  rw [laneReg_3 col hc, laneElem_3 col hc] at hw
  rw [hw, ite_eq_left ha]
  unfold readTileC
  rfl

end IntelGpu
