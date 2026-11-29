-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseInv
public import Intel.TlaPlain

@[expose] public section

/-!
# The LSE combination and first store

PC 1975 combines the log result with the running max:
`mad r2.1 = r7.0 * r2.4 + r1.2`. PC 1977 moves it to `r5`, and PC 1979
stores `r5:1`. The stored lane is the combined LSE value.
The `mad` value law is the word-level algebraic model; the hardware `:f`
multiply-add's FP32 rounding is not modeled here.
-/

namespace IntelGpu

/-- PC 1975: `mad r2.1 = r7.0 * r2.4 + r1.2`. -/
def lseMad : TlaAlu :=
  ⟨.mad, ⟨1, 0, true⟩, .r ⟨2, 0, 1, 1, 1, 1⟩,
    .reg ⟨7, 0, 0, 0, 1, 0⟩, .reg ⟨2, 0, 4, 0, 1, 0⟩,
    some (.reg ⟨1, 0, 2, 0, 1, 0⟩)⟩

/-- PC 1977: `mov r5.0 = r2.1`. -/
def lseMov : TlaMov :=
  ⟨⟨16, 0, true⟩, .reg ⟨5, 0, 0, 1, 1, 1⟩, .reg ⟨2, 0, 1, 0, 1, 0⟩⟩

/-- PC 1979: `store.ugm.d32.a64 [r10:2], r5:1`. -/
def lseStore5 : TlaBlock2d :=
  ⟨"store.ugm.d32.a64", ⟨8, 0, true⟩, "r5:1", "[r10:2]"⟩

set_option maxRecDepth 1000000 in
theorem parseLseMad :
    (lseParsedAt 1975).bind parseTlaAluInstr = some lseMad := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLseMov :
    (lseParsedAt 1977).bind parseTlaMovPlain = some lseMov := by
  decide

set_option maxRecDepth 1000000 in
theorem parseLseStore5 :
    (lseParsedAt 1979).bind parseTlaBlock2dPlainStore = some lseStore5 := by
  decide

theorem lseMad_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st lseMad = some st' ∧
      st'.regs 2 1 = st.regs 7 0 * st.regs 2 4 + st.regs 1 2 := by
  refine ⟨_, rfl, ?_⟩
  simp [lseMad, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem lseMov_value (rf : RegFile) (col : Nat) (hc : col < 16) :
    tlaMovStep rf lseMov 5 col = rf 2 1 := by
  unfold tlaMovStep
  simp [lseMov, readTlaSrc, srcIndex, writeTlaMasked, Exec.laneActive,
    Nat.not_le_of_lt hc]

theorem laneReg_5 (col : Nat) (hc : col < 8) :
    (⟨5, 1⟩ : TlaWindow).laneReg col = 5 := by
  unfold TlaWindow.laneReg
  rw [Nat.div_eq_of_lt hc, Nat.add_zero]

theorem laneElem_5 (col : Nat) (hc : col < 8) :
    (⟨5, 1⟩ : TlaWindow).laneElem col = col := by
  unfold TlaWindow.laneElem
  exact Nat.mod_eq_of_lt hc

/-- PC 1979 writes the combined LSE value. -/
theorem lseStore5_value (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem)
    (h : tlaBlock2dStoreW? st mem bti ⟨5, 1⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (col : Nat) (hc : col < 8)
    (ha : b.exec.elementActive col = true)
    (hv : st.regs 5 col = st.regs 2 1) :
    p.2.loadTile (a.effAddr st bti) col = st.regs 2 1 := by
  have hw := tlaBlock2dStoreW?_lane st mem bti ⟨5, 1⟩ b p h a hp col
  rw [laneReg_5 col hc, laneElem_5 col hc] at hw
  rw [hw, ite_eq_left ha]
  exact hv

end IntelGpu
