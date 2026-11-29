-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaOStoreValue

@[expose] public section

/-!
# The generic eight-register store window

Every epilogue output store uses an eight-register window `rBASE:8`. The
lane at `(row, col)` comes from register `BASE + row`, element `col`;
this module proves the generic store law used by all 16 windows.
-/

namespace IntelGpu

theorem laneReg_window (base row col : Nat) (hc : col < 8) :
    (⟨base, 8⟩ : TlaWindow).laneReg (row * 8 + col) = base + row := by
  unfold TlaWindow.laneReg
  rw [Nat.mul_comm row 8, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hc,
    Nat.add_zero]

theorem laneElem_window (base row col : Nat) (hc : col < 8) :
    (⟨base, 8⟩ : TlaWindow).laneElem (row * 8 + col) = col := by
  unfold TlaWindow.laneElem
  rw [Nat.mul_comm row 8, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- A store through `rBASE:8` writes `readTileC st.regs BASE`. -/
theorem storeWindow_readTileC (base : Nat) (st : TlaState) (mem : TlaMem)
    (bti : Nat → Word) (b : TlaBlock2d) (p : TlaState × TlaMem)
    (h : tlaBlock2dStoreW? st mem bti ⟨base, 8⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (_hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true) :
    p.2.loadTile (a.effAddr st bti) (row * 8 + col) =
      readTileC st.regs base row col := by
  have hw := tlaBlock2dStoreW?_lane st mem bti ⟨base, 8⟩ b p h a hp (row * 8 + col)
  rw [laneReg_window base row col hc, laneElem_window base row col hc] at hw
  rw [hw, ite_eq_left ha]
  unfold readTileC
  rfl

/-- The normalized value written by any of the 16 output windows, given the
per-register normalization relation. -/
theorem storeWindow_norm_value (base : Nat) (st : TlaState) (mem : TlaMem)
    (bti : Nat → Word) (b : TlaBlock2d) (p : TlaState × TlaMem)
    (h : tlaBlock2dStoreW? st mem bti ⟨base, 8⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hn : st.regs (base + row) col = st.regs (74 + row) col) :
    p.2.loadTile (a.effAddr st bti) (row * 8 + col) =
      st.regs (74 + row) col := by
  rw [storeWindow_readTileC base st mem bti b p h a hp row col hr hc ha]
  unfold readTileC
  exact hn

end IntelGpu
