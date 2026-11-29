-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaOStore

@[expose] public section

/-!
# The normalized value written by the first O store

The first eight epilogue muls write `r218+k = r74+k * r4+k`. Composing the
`r218:8` window store with that relation shows the stored lane is the
normalized accumulator element.
-/

namespace IntelGpu

/-- `mul r(dst).0 = r(src).0 * r(rec).0` with a per-lane first source. -/
def fmhaNormMulAt (dst src rec : Nat) : TlaAlu :=
  ⟨.mul, ⟨16, 0, true⟩, .r ⟨dst, 0, 0, 1, 1, 1⟩,
    .reg ⟨src, 0, 0, 1, 1, 0⟩, .reg ⟨rec, 0, 0, 0, 1, 0⟩, none⟩

theorem fmhaNormMulAt_value (st : TlaState) (dst src rec k : Nat) (hk : k < 16) :
    ∃ st', tlaAluStateStep? st (fmhaNormMulAt dst src rec) = some st' ∧
      st'.regs dst k = st.regs src k * st.regs rec 0 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaNormMulAt, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive, hk]

/-- The store's value after the eight normalization muls. -/
theorem store1787_norm_value (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem)
    (h : tlaBlock2dStoreW? st mem bti ⟨218, 8⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hn : st.regs (218 + row) col = st.regs (74 + row) col * st.regs (4 + row) 0) :
    p.2.loadTile (a.effAddr st bti) (row * 8 + col) =
      st.regs (74 + row) col * st.regs (4 + row) 0 := by
  rw [store218_readTileC st mem bti b p h a hp row col hr hc ha]
  unfold readTileC
  exact hn

end IntelGpu
