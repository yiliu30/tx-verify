-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueNorm
public import Intel.TlaAcc1Store

@[expose] public section

/-!
# The epilogue O stores

PC 1787 is the first plain `store_block2d` of the normalized output:
`[r1:1], r218:8`. The store writes the register window `r218`-`r225` into
memory; 16 such stores carry the epilogue output.
-/

namespace IntelGpu

theorem laneReg_218 (row col : Nat) (hc : col < 8) :
    (⟨218, 8⟩ : TlaWindow).laneReg (row * 8 + col) = 218 + row := by
  unfold TlaWindow.laneReg
  rw [Nat.mul_comm row 8, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hc, Nat.add_zero]

theorem laneElem_218 (row col : Nat) (hc : col < 8) :
    (⟨218, 8⟩ : TlaWindow).laneElem (row * 8 + col) = col := by
  unfold TlaWindow.laneElem
  rw [Nat.mul_comm row 8, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- A store through `r218:8` writes `readTileC st.regs 218`. -/
theorem store218_readTileC (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem)
    (h : tlaBlock2dStoreW? st mem bti ⟨218, 8⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (_hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true) :
    p.2.loadTile (a.effAddr st bti) (row * 8 + col) =
      readTileC st.regs 218 row col := by
  have hw := tlaBlock2dStoreW?_lane st mem bti ⟨218, 8⟩ b p h a hp (row * 8 + col)
  rw [laneReg_218 row col hc, laneElem_218 row col hc] at hw
  rw [hw, ite_eq_left ha]
  unfold readTileC
  rfl

/-- PC 1787: `store_block2d.ugm.d32.a64 [r1:1], r218:8`. -/
def store1787 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r218:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1787 :
    (fmhaParsedAt 1787).bind parseTlaBlock2dPlainStore = some store1787 := by
  decide

/-- The epilogue's output-store windows in PC 1787-1965. -/
def fmhaOStoreRegs : List String :=
  (fmhaPrefillPc.filter (fun p => 1787 ≤ p.1 ∧ p.1 ≤ 1965)).filterMap
    (fun p => (parseTlaBlock2dPlainStore p.2).map (fun b => b.reg))

set_option maxRecDepth 1000000 in
/-- 16 plain block stores carry the epilogue output. -/
theorem fmhaOStore_count : fmhaOStoreRegs.length = 16 := by
  decide

set_option maxRecDepth 1000000 in
/-- Their register windows. -/
theorem fmhaOStore_regs :
    fmhaOStoreRegs =
      ["r218:8", "r210:8", "r202:8", "r7:8", "r15:8", "r23:8", "r31:8",
       "r39:8", "r47:8", "r55:8", "r63:8", "r71:8", "r79:8", "r87:8",
       "r95:8", "r103:8"] := by
  decide

end IntelGpu
