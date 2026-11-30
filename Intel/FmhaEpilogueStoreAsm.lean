-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueStoreWindow
public import Intel.FmhaOStorePcs

@[expose] public section

/-!
# The epilogue window stores at their actual instructions

Each window store theorem is instantiated at the parsed
`store_block2d.ugm.d32.a64 [r1:1]` instruction found at its PC, with
the store hypothesis stated through `TlaBlock2d.loadStoreStep`, the
machine semantics used by the runner.
-/

namespace IntelGpu

theorem loadStoreStep_store (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (w : TlaWindow) (b : TlaBlock2d) (p : TlaState × TlaMem)
    (hw : b.window? = some w) (hl : b.isLoadAny = false)
    (h : TlaBlock2d.loadStoreStep st mem bti b = some p) :
    tlaBlock2dStoreW? st mem bti w b = some p := by
  unfold TlaBlock2d.loadStoreStep at h
  rw [hw] at h
  simp only [hl] at h
  exact h

theorem firstWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st firstNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1787 = some p)
    (hp : parseTlaAddr store1787.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1787.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (74 + row) col)
      (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (74 + row) col) *
        f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (74 + row) col)
        (st.regs 4 (0 + row))) := by
  have hw : store1787.window? = some ⟨218, 8⟩ := by decide
  have hl : store1787.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1787 p hw hl hstep
  exact firstWindowStore st st1 mem bti store1787 p a hrun hstore hp row col hr hc ha hok

theorem secondWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st secondNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1798 = some p)
    (hp : parseTlaAddr store1798.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1798.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (82 + row) col)
      (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (82 + row) col) *
        f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (82 + row) col)
        (st.regs 4 (8 + row))) := by
  have hw : store1798.window? = some ⟨210, 8⟩ := by decide
  have hl : store1798.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1798 p hw hl hstep
  exact secondWindowStore st st1 mem bti store1798 p a hrun hstore hp row col hr hc ha hok

theorem thirdWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st thirdNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1809 = some p)
    (hp : parseTlaAddr store1809.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1809.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (90 + row) col)
      (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (90 + row) col) *
        f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (90 + row) col)
        (st.regs 4 (0 + row))) := by
  have hw : store1809.window? = some ⟨202, 8⟩ := by decide
  have hl : store1809.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1809 p hw hl hstep
  exact thirdWindowStore st st1 mem bti store1809 p a hrun hstore hp row col hr hc ha hok

theorem fourthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st fourthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1821 = some p)
    (hp : parseTlaAddr store1821.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1821.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (98 + row) col)
      (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (98 + row) col) *
        f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (98 + row) col)
        (st.regs 4 (8 + row))) := by
  have hw : store1821.window? = some ⟨7, 8⟩ := by decide
  have hl : store1821.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1821 p hw hl hstep
  exact fourthWindowStore st st1 mem bti store1821 p a hrun hstore hp row col hr hc ha hok

theorem fifthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st fifthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1832 = some p)
    (hp : parseTlaAddr store1832.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1832.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (106 + row) col)
      (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (106 + row) col) *
        f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (106 + row) col)
        (st.regs 4 (0 + row))) := by
  have hw : store1832.window? = some ⟨15, 8⟩ := by decide
  have hl : store1832.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1832 p hw hl hstep
  exact fifthWindowStore st st1 mem bti store1832 p a hrun hstore hp row col hr hc ha hok

theorem sixthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st sixthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1844 = some p)
    (hp : parseTlaAddr store1844.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1844.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (114 + row) col)
      (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (114 + row) col) *
        f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (114 + row) col)
        (st.regs 4 (8 + row))) := by
  have hw : store1844.window? = some ⟨23, 8⟩ := by decide
  have hl : store1844.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1844 p hw hl hstep
  exact sixthWindowStore st st1 mem bti store1844 p a hrun hstore hp row col hr hc ha hok

theorem seventhWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st seventhNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1855 = some p)
    (hp : parseTlaAddr store1855.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1855.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (122 + row) col)
      (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (122 + row) col) *
        f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (122 + row) col)
        (st.regs 4 (0 + row))) := by
  have hw : store1855.window? = some ⟨31, 8⟩ := by decide
  have hl : store1855.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1855 p hw hl hstep
  exact seventhWindowStore st st1 mem bti store1855 p a hrun hstore hp row col hr hc ha hok

theorem eighthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st eighthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1867 = some p)
    (hp : parseTlaAddr store1867.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1867.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (130 + row) col)
      (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (130 + row) col) *
        f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (130 + row) col)
        (st.regs 4 (8 + row))) := by
  have hw : store1867.window? = some ⟨39, 8⟩ := by decide
  have hl : store1867.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1867 p hw hl hstep
  exact eighthWindowStore st st1 mem bti store1867 p a hrun hstore hp row col hr hc ha hok

theorem ninthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st ninthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1878 = some p)
    (hp : parseTlaAddr store1878.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1878.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (138 + row) col)
      (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (138 + row) col) *
        f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (138 + row) col)
        (st.regs 4 (0 + row))) := by
  have hw : store1878.window? = some ⟨47, 8⟩ := by decide
  have hl : store1878.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1878 p hw hl hstep
  exact ninthWindowStore st st1 mem bti store1878 p a hrun hstore hp row col hr hc ha hok

theorem tenthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st tenthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1890 = some p)
    (hp : parseTlaAddr store1890.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1890.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (146 + row) col)
      (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (146 + row) col) *
        f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (146 + row) col)
        (st.regs 4 (8 + row))) := by
  have hw : store1890.window? = some ⟨55, 8⟩ := by decide
  have hl : store1890.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1890 p hw hl hstep
  exact tenthWindowStore st st1 mem bti store1890 p a hrun hstore hp row col hr hc ha hok

theorem eleventhWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st eleventhNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1901 = some p)
    (hp : parseTlaAddr store1901.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1901.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (154 + row) col)
      (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (154 + row) col) *
        f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (154 + row) col)
        (st.regs 4 (0 + row))) := by
  have hw : store1901.window? = some ⟨63, 8⟩ := by decide
  have hl : store1901.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1901 p hw hl hstep
  exact eleventhWindowStore st st1 mem bti store1901 p a hrun hstore hp row col hr hc ha hok

theorem twelfthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st twelfthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1913 = some p)
    (hp : parseTlaAddr store1913.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1913.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (162 + row) col)
      (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (162 + row) col) *
        f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (162 + row) col)
        (st.regs 4 (8 + row))) := by
  have hw : store1913.window? = some ⟨71, 8⟩ := by decide
  have hl : store1913.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1913 p hw hl hstep
  exact twelfthWindowStore st st1 mem bti store1913 p a hrun hstore hp row col hr hc ha hok

theorem thirteenthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st thirteenthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1924 = some p)
    (hp : parseTlaAddr store1924.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1924.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (170 + row) col)
      (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (170 + row) col) *
        f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (170 + row) col)
        (st.regs 4 (0 + row))) := by
  have hw : store1924.window? = some ⟨79, 8⟩ := by decide
  have hl : store1924.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1924 p hw hl hstep
  exact thirteenthWindowStore st st1 mem bti store1924 p a hrun hstore hp row col hr hc ha hok

theorem fourteenthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st fourteenthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1936 = some p)
    (hp : parseTlaAddr store1936.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1936.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (178 + row) col)
      (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (178 + row) col) *
        f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (178 + row) col)
        (st.regs 4 (8 + row))) := by
  have hw : store1936.window? = some ⟨87, 8⟩ := by decide
  have hl : store1936.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1936 p hw hl hstep
  exact fourteenthWindowStore st st1 mem bti store1936 p a hrun hstore hp row col hr hc ha hok

theorem fifteenthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st fifteenthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1947 = some p)
    (hp : parseTlaAddr store1947.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1947.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (186 + row) col)
      (st.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (186 + row) col) *
        f32SignedValue (st.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (186 + row) col)
        (st.regs 4 (0 + row))) := by
  have hw : store1947.window? = some ⟨95, 8⟩ := by decide
  have hl : store1947.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1947 p hw hl hstep
  exact fifteenthWindowStore st st1 mem bti store1947 p a hrun hstore hp row col hr hc ha hok

theorem sixteenthWindowStoreAsm (st st1 : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hrun : runLseOps st sixteenthNormOps = some st1)
    (hstep : TlaBlock2d.loadStoreStep st1 mem bti store1956 = some p)
    (hp : parseTlaAddr store1956.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1956.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (st.regs (194 + row) col)
      (st.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr st1 bti) (row * 8 + col)) -
      f32SignedValue (st.regs (194 + row) col) *
        f32SignedValue (st.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (st.regs (194 + row) col)
        (st.regs 4 (8 + row))) := by
  have hw : store1956.window? = some ⟨103, 8⟩ := by decide
  have hl : store1956.isLoadAny = false := by decide
  have hstore := loadStoreStep_store st1 mem bti _ store1956 p hw hl hstep
  exact sixteenthWindowStore st st1 mem bti store1956 p a hrun hstore hp row col hr hc ha hok

end IntelGpu
