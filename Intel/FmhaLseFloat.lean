-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluConcreteBase
public import Intel.FmhaLseMad
public import Intel.FmhaLseInv
public import Intel.FmhaLseLogPoly

@[expose] public section

/-!
# The LSE combination under the FP32 ALU model

PC 1975 is `mad r2.1 = r7.0 * r2.4 + r1.2`. This module executes it through
`tlaAluFloatStateStep?`; `lseMad_float_value` bounds the signed destination
error by `M.madErr` under `M.madOk`, so a later concrete FMA model can
discharge the contract without restating the dataflow.
-/

namespace IntelGpu

/-- PC 1975 under the modeled FP32 fused multiply-add. -/
theorem lseMad_float_value (M : Fp32AluModel) (st : TlaState)
    (hok : M.madOk (st.regs 7 0) (st.regs 2 4) (st.regs 1 2)) :
    ∃ st', tlaAluFloatStateStep? M st lseMad = some st' ∧
      (f32SignedValue (st'.regs 2 1) -
        (f32SignedValue (st.regs 7 0) * f32SignedValue (st.regs 2 4) +
          f32SignedValue (st.regs 1 2))).abs ≤
        M.madErr (st.regs 7 0) (st.regs 2 4) (st.regs 1 2) := by
  refine ⟨_, rfl, ?_⟩
  simp [lseMad, readTlaSrcState, srcIndex,
    writeTlaMasked, Exec.laneActive]
  exact M.mad_value _ _ _ hok

/-- The float `mad` writes the model's fused word into `r2.1`. -/
theorem lseMad_float_word (M : Fp32AluModel) (st : TlaState) :
    ∃ st', tlaAluFloatStateStep? M st lseMad = some st' ∧
      st'.regs 2 1 = M.mad (st.regs 7 0) (st.regs 2 4) (st.regs 1 2) := by
  refine ⟨_, rfl, ?_⟩
  simp [lseMad, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

/-- PC 1940 discharges the MUFU `inv` budget for the LSE reciprocal. -/
theorem lseInv_spec (m : MufuModel) (hm : m.Spec) (rf : RegFile)
    (hx : m.toRat (rf 4 0) ≠ 0) :
    (m.toRat (TlaMath.step m rf lseInv 2 2) -
      m.invRef (m.toRat (rf 4 0))).abs ≤ m.invErr := by
  rw [lseInv_value m rf]
  exact MufuModel.inv_bound m hm (rf 4 0) hx

/-- PC 1946 discharges the MUFU `log` budget for the LSE log. -/
theorem lseLog_spec (m : MufuModel) (hm : m.Spec) (rf : RegFile)
    (hx : 0 < m.toRat (rf 2 2)) :
    (m.toRat (TlaMath.step m rf lseLog 2 4) -
      m.logRef (m.toRat (rf 2 2))).abs ≤ m.logErr := by
  rw [lseLog_value m rf]
  exact MufuModel.log_bound m hm (rf 2 2) hx

/-- PC 1955 extracts the mantissa under the float step (integer `and`). -/
theorem lseLogMant_float_value (st : TlaState) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogMant = some st' ∧
      st'.regs 2 1 = st.regs 2 2 &&& 8388607 := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogMant, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

/-- PC 1957 extracts the exponent under the float step (integer `asr`). -/
theorem lseLogExp_float_value (st : TlaState) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogExp = some st' ∧
      st'.regs 2 1 = (st.regs 2 2).sshiftRight 23 := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogExp, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

/-- PC 1972 evaluates the final log2 `mad` under the concrete FMA model. -/
theorem lseLogFinal_float_value (st : TlaState)
    (hok : f32FmaOk (st.regs 2 1) (st.regs 1 3) (st.regs 2 3)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogFinal = some st' ∧
      st'.regs 2 4 = fmaResultWord (st.regs 2 1) (st.regs 1 3) (st.regs 2 3) ∧
      (f32SignedValue (st'.regs 2 4) -
        (f32SignedValue (st.regs 2 1) * f32SignedValue (st.regs 1 3) +
          f32SignedValue (st.regs 2 3))).abs ≤
        f32HalfUlp (fmaResultWord (st.regs 2 1) (st.regs 1 3) (st.regs 2 3)) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [lseLogFinal, fp32AluModel, readTlaSrcState, srcIndex, writeTlaMasked,
      Exec.laneActive]
  · simpa [lseLogFinal, fp32AluModel, readTlaSrcState, srcIndex, writeTlaMasked,
      Exec.laneActive]
      using fp32Fma_value _ _ _ hok

/-- PC 1975-1979: the concrete `mad`, the move and the store compose. -/
theorem lseMad_mov_store5_concrete (st : TlaState) (mem : TlaMem)
    (bti : Nat → Word) (hok : f32FmaOk (st.regs 7 0) (st.regs 2 4) (st.regs 1 2))
    (st1 : TlaState) (h1 : tlaAluFloatStateStep? fp32AluModel st lseMad = some st1)
    (st2 : TlaState) (h2 : st2 = { st1 with regs := tlaMovStep st1.regs lseMov })
    (a : TlaAddr) (hp : parseTlaAddr lseStore5.addr = some a)
    (p : TlaState × TlaMem)
    (h3 : tlaBlock2dStoreW? st2 mem bti ⟨5, 1⟩ lseStore5 = some p)
    (col : Nat) (hc : col < 8) (ha : lseStore5.exec.elementActive col = true) :
    p.2.loadTile (a.effAddr st2 bti) col =
      fmaResultWord (st.regs 7 0) (st.regs 2 4) (st.regs 1 2) := by
  obtain ⟨s1, hs1, hv1⟩ := lseMad_float_word fp32AluModel st
  have hv1' : s1.regs 2 1 =
      fmaResultWord (st.regs 7 0) (st.regs 2 4) (st.regs 1 2) := by
    simpa [fp32AluModel] using hv1
  have hs : s1 = st1 := Option.some.inj (hs1.symm.trans h1)
  rw [hs] at hv1'
  have hmov : st2.regs 5 col = st1.regs 2 1 := by
    rw [h2]
    simp [lseMov_value st1.regs col (by omega)]
  have hframe : st2.regs 2 1 = st1.regs 2 1 := by
    rw [h2]
    exact tlaMovStep_frame st1.regs ⟨16, 0, true⟩ ⟨5, 0, 0, 1, 1, 1⟩
      (.reg ⟨2, 0, 1, 0, 1, 0⟩) 2 1 (by decide)
  have hv : st2.regs 5 col = st2.regs 2 1 := by
    rw [hmov, hframe]
  have hstored := lseStore5_value st2 mem bti lseStore5 p h3 a hp col hc ha hv
  rw [hstored, hframe, hv1']

end IntelGpu
