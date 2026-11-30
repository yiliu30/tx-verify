-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseOutputChain
public import Intel.FmhaLseInv

@[expose] public section

/-!
# The full LSE chain, PC 1940-1979

For a positive finite software-log2 input, one theorem composes:

* PC 1940 `inv` with its `MufuModel.Spec` error budget;
* PCs 1941-1944, proving the `_0_136` jump is taken;
* PCs 1950-1953, exposing the selected exponent and mantissa;
* PCs 1954-1972, the state-threaded `lseAluWord` result;
* PCs 1975-1979, the concrete `mad`, move and store.

The remaining hypotheses are the step equalities for the intermediate
states, the normal-range `f32FmaOk` for the final `mad`, and the store
address/tile data.
-/

namespace IntelGpu

theorem lseFullChain (M : MufuModel) (hm : M.Spec)
    (st0 st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 : TlaState)
    (mem : TlaMem) (bti : Nat → Word)
    (hx : M.toRat (st0.regs 4 0) ≠ 0)
    (h1 : st1 = { st0 with regs := TlaMath.step M st0.regs lseInv })
    (hpos : 0#32 < st1.regs 2 2)
    (hfin : (st1.regs 2 2 &&& 0x7FFFFFFF) < (0x7F800000 : Word))
    (h2 : TlaCmp.step st1 lsePosCmp = st2)
    (h3 : tlaAluStateStep? st2 lseAbsMask = some st3)
    (h4 : TlaCmp.step st3 lseFiniteCmp = st4)
    (h5 : st5 = { st4 with regs := tlaMovStep st4.regs lseLogNeg23 })
    (h6 : st6 = TlaSel.step st5 lseLogSel7)
    (h7 : st7 = TlaSel.step st6 lseLogSel1)
    (h8 : runLseOps st7 lseAluOps = some st8)
    (hok : f32FmaOk (st8.regs 7 0) (lseAluWord st7) (st8.regs 1 2))
    (h9 : tlaAluFloatStateStep? fp32AluModel st8 lseMad = some st9)
    (h10 : st10 = { st9 with regs := tlaMovStep st9.regs lseMov })
    (a : TlaAddr) (hp : parseTlaAddr lseStore5.addr = some a)
    (p : TlaState × TlaMem)
    (hstore : tlaBlock2dStoreW? st10 mem bti ⟨5, 1⟩ lseStore5 = some p)
    (col : Nat) (hc : col < 8) (ha : lseStore5.exec.elementActive col = true) :
    (M.toRat (st1.regs 2 2) - M.invRef (M.toRat (st0.regs 4 0))).abs ≤ M.invErr ∧
      (parseTlaCond lseFiniteJmp.predicate).taken st4 = true ∧
      st6.regs 2 7 =
        (if st4.flags 3 1 = 0 then (0#32 : Word)
          else BitVec.ofInt 32 (0xC1B80000 : Int)) ∧
      st7.regs 2 1 =
        (if st4.flags 3 1 = 0 then st4.regs 2 2 else st4.regs 2 3) ∧
      st8.regs 2 4 = lseAluWord st7 ∧
      p.2.loadTile (a.effAddr st10 bti) col =
        fmaResultWord (st8.regs 7 0) (lseAluWord st7) (st8.regs 1 2) := by
  have hinv_val : st1.regs 2 2 = M.invFun (st0.regs 4 0) := by
    rw [h1]
    exact lseInv_value M st0.regs
  have hinv : (M.toRat (st1.regs 2 2) -
      M.invRef (M.toRat (st0.regs 4 0))).abs ≤ M.invErr := by
    rw [hinv_val]
    exact MufuModel.inv_bound M hm (st0.regs 4 0) hx
  have hbranch := lseSoftwarePath st1 st2 st3 st4 hpos hfin h2 h3 h4
  have hsel := lseLogSelectChain st4 st5 st6 st7 h5 h6 h7
  obtain ⟨s8, hs8, hval8⟩ := lseAluChain st7
  have hst8 : s8 = st8 := Option.some.inj (hs8.symm.trans h8)
  rw [hst8] at hval8
  have hout := lseOutputChain_ofAlu st7 st8 st9 st10 mem bti h8 hok h9 h10
    a hp p hstore col hc ha
  exact ⟨hinv, hbranch, hsel.1, hsel.2, hval8, hout⟩

end IntelGpu
