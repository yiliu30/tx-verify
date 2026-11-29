-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluConcrete
public import Intel.FmhaSumInv

@[expose] public section

/-!
# The softmax denominator add under the concrete FP32 model

PC 1773 is `add r4 = r7 + r4`. This module executes it through
`tlaAluFloatStateStep? fp32AluModel`; `fmhaSumFinal_float_value` bounds the
signed destination error by the concrete `f32AddNormal` half-ulp budget.
-/

namespace IntelGpu

/-- PC 1773 under the concrete FP32 add model. -/
theorem fmhaSumFinal_float_value (st : TlaState) (k : Nat) (hk : k < 16)
    (hok : f32AddOk (st.regs 7 k) (st.regs 4 k)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st fmhaSumFinal = some st' ∧
      (f32SignedValue (st'.regs 4 k) -
        (f32SignedValue (st.regs 7 k) + f32SignedValue (st.regs 4 k))).abs ≤
        f32HalfUlp (f32AddNormal (st.regs 7 k) (st.regs 4 k)) := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaSumFinal, readTlaSrcState, srcIndex,
    writeTlaMasked, Exec.laneActive, hk]
  exact fp32Add_value _ _ hok

end IntelGpu
