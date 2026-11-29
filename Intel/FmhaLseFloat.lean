-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluModel
public import Intel.FmhaLseMad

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

end IntelGpu
