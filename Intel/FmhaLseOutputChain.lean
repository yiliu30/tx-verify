-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseChain
public import Intel.FmhaLseFloat

@[expose] public section

/-!
# The LSE output chain

Compose PC 1975 (`mad`), PC 1977 (move) and PC 1979 (store):

* `lseOutputChain` proves the stored tile is the concrete `fmaResultWord` of
  `st4.regs 2 4` and the two LSE registers;
* `lseOutputChain_ofAlu` specializes `st4.regs 2 4` to `lseAluWord st3`;
* `lseOutputChain_error` bounds the stored tile by half an ulp of the fused
  result.

The final store is exact; the only rounding in this segment is PC 1975.
-/

namespace IntelGpu

theorem lseOutputChain (st4 st5 st6 : TlaState) (mem : TlaMem)
    (bti : Nat → Word)
    (hok : f32FmaOk (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2))
    (hmad : tlaAluFloatStateStep? fp32AluModel st4 lseMad = some st5)
    (hmov : st6 = { st5 with regs := tlaMovStep st5.regs lseMov })
    (a : TlaAddr) (hp : parseTlaAddr lseStore5.addr = some a)
    (p : TlaState × TlaMem)
    (hstore : tlaBlock2dStoreW? st6 mem bti ⟨5, 1⟩ lseStore5 = some p)
    (col : Nat) (hc : col < 8) (ha : lseStore5.exec.elementActive col = true) :
    p.2.loadTile (a.effAddr st6 bti) col =
      fmaResultWord (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2) :=
  lseMad_mov_store5_concrete st4 mem bti hok st5 hmad st6 hmov a hp p
    hstore col hc ha

theorem lseOutputChain_ofAlu (st3 st4 st5 st6 : TlaState) (mem : TlaMem)
    (bti : Nat → Word) (halu : runLseOps st3 lseAluOps = some st4)
    (hok : f32FmaOk (st4.regs 7 0) (lseAluWord st3) (st4.regs 1 2))
    (hmad : tlaAluFloatStateStep? fp32AluModel st4 lseMad = some st5)
    (hmov : st6 = { st5 with regs := tlaMovStep st5.regs lseMov })
    (a : TlaAddr) (hp : parseTlaAddr lseStore5.addr = some a)
    (p : TlaState × TlaMem)
    (hstore : tlaBlock2dStoreW? st6 mem bti ⟨5, 1⟩ lseStore5 = some p)
    (col : Nat) (hc : col < 8) (ha : lseStore5.exec.elementActive col = true) :
    p.2.loadTile (a.effAddr st6 bti) col =
      fmaResultWord (st4.regs 7 0) (lseAluWord st3) (st4.regs 1 2) := by
  obtain ⟨st4', halu', hval⟩ := lseAluChain st3
  have hst4 : st4' = st4 := Option.some.inj (halu'.symm.trans halu)
  rw [hst4] at hval
  have hok' : f32FmaOk (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2) := by
    rw [hval]
    exact hok
  have h := lseOutputChain st4 st5 st6 mem bti hok' hmad hmov a hp p hstore col hc ha
  simpa [hval] using h

theorem lseOutputChain_error (st4 st5 st6 : TlaState) (mem : TlaMem)
    (bti : Nat → Word)
    (hok : f32FmaOk (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2))
    (hmad : tlaAluFloatStateStep? fp32AluModel st4 lseMad = some st5)
    (hmov : st6 = { st5 with regs := tlaMovStep st5.regs lseMov })
    (a : TlaAddr) (hp : parseTlaAddr lseStore5.addr = some a)
    (p : TlaState × TlaMem)
    (hstore : tlaBlock2dStoreW? st6 mem bti ⟨5, 1⟩ lseStore5 = some p)
    (col : Nat) (hc : col < 8) (ha : lseStore5.exec.elementActive col = true) :
    (f32SignedValue (p.2.loadTile (a.effAddr st6 bti) col) -
      (f32SignedValue (st4.regs 7 0) * f32SignedValue (st4.regs 2 4) +
        f32SignedValue (st4.regs 1 2))).abs ≤
      f32HalfUlp (fmaResultWord (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2)) := by
  have hword := lseOutputChain st4 st5 st6 mem bti hok hmad hmov a hp p
    hstore col hc ha
  obtain ⟨s5, hs5, hbound⟩ := lseMad_float_value fp32AluModel st4 hok
  have hst5 : s5 = st5 := Option.some.inj (hs5.symm.trans hmad)
  rw [hst5] at hbound
  obtain ⟨s5w, hs5w, hword5⟩ := lseMad_float_word fp32AluModel st4
  have hst5w : s5w = st5 := Option.some.inj (hs5w.symm.trans hmad)
  rw [hst5w] at hword5
  have hmadw : st5.regs 2 1 =
      fmaResultWord (st4.regs 7 0) (st4.regs 2 4) (st4.regs 1 2) := by
    simpa [fp32AluModel] using hword5
  rw [hmadw] at hbound
  rw [hword]
  exact hbound

end IntelGpu
