-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluModel
public import Intel.FmhaEpilogueNorm

@[expose] public section

/-!
# The epilogue multiply under the FP32 ALU model

`Intel/FmhaEpilogueNorm.lean` proves the word-level register targeting of
PC 1777. This module executes the same instruction through
`tlaAluFloatStateStep?` and carries the model's error budget:

`fmhaNormMul_float_value` states that the signed destination value differs
from the exact signed product by at most `M.mulErr` under `M.mulOk`.

The theorem is parameterized by `Fp32AluModel`, so the later concrete
multiply/add/FMA models can be substituted without restating the dataflow.
-/

namespace IntelGpu

/-- PC 1777 under the modeled FP32 multiply, with its error budget. -/
theorem fmhaNormMul_float_value (M : Fp32AluModel) (st : TlaState)
    (k : Nat) (hk : k < 16) (hok : M.mulOk (st.regs 74 k) (st.regs 4 0)) :
    ∃ st', tlaAluFloatStateStep? M st fmhaNormMul = some st' ∧
      (f32SignedValue (st'.regs 218 k) -
        f32SignedValue (st.regs 74 k) * f32SignedValue (st.regs 4 0)).abs ≤
        M.mulErr (st.regs 74 k) (st.regs 4 0) := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaNormMul, tlaAluFloatStateStep?, readTlaSrcState,
    srcIndex, writeTlaMasked, Exec.laneActive, hk]
  exact M.mul_value _ _ hok

end IntelGpu
