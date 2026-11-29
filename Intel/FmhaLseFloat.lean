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

end IntelGpu
