-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaOStoreAll
public import Intel.Fp32AluConcreteBase

@[expose] public section

/-!
# FP32 value bound for any epilogue O-store window

`FmhaOStoreAll` proves the generic `rBASE:8` window store law. This module
specializes the stored register value to `fp32Mul` of a source and a
reciprocal register, and bounds the stored tile by half an ulp.
-/

namespace IntelGpu

theorem storeWindow_fp32_value (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (b : TlaBlock2d) (p : TlaState × TlaMem) (base : Nat)
    (srcOf recOf : Nat → Nat)
    (h : tlaBlock2dStoreW? st mem bti ⟨base, 8⟩ b = some p)
    (a : TlaAddr) (hp : parseTlaAddr b.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : b.exec.elementActive (row * 8 + col) = true)
    (hn : st.regs (base + row) col =
      fp32Mul (st.regs (srcOf row) col) (st.regs (recOf row) 0))
    (hok : f32MulOk (st.regs (srcOf row) col) (st.regs (recOf row) 0)) :
    (f32SignedValue (p.2.loadTile (a.effAddr st bti) (row * 8 + col)) -
      f32SignedValue (st.regs (srcOf row) col) *
        f32SignedValue (st.regs (recOf row) 0)).abs ≤
      f32HalfUlp (fp32Mul (st.regs (srcOf row) col) (st.regs (recOf row) 0)) := by
  rw [storeWindow_readTileC base st mem bti b p h a hp row col hr hc ha]
  unfold readTileC
  rw [hn]
  exact f32SignedValue_fp32Mul_halfUlp _ _ hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2

end IntelGpu
