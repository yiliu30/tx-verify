-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluConcreteBase
public import Intel.FmhaEpilogueFloat
public import Intel.FmhaLseFloat

@[expose] public section

/-!
# The concrete FP32 scalar ALU model

The stage-413 contract is instantiated with the proved multiply, add and
fused multiply-add models:

* `mul = fp32Mul` with the signed half-ulp budget;
* `add = f32AddNormal` with the finite-normal half-ulp budget;
* `mad = fmaResultWord` with the finite-normal half-ulp budget.

`fp32AluModel` is the resulting concrete `Fp32AluModel`.
`fmhaNormMul_value_concrete` and `lseMad_value_concrete` are the PC 1777 and
PC 1975 value laws with the concrete budgets instead of abstract ones.
-/

namespace IntelGpu

/-- PC 1777 with the concrete `fp32Mul` half-ulp budget. -/
theorem fmhaNormMul_value_concrete (st : TlaState) (k : Nat) (hk : k < 16)
    (hok : f32MulOk (st.regs 74 k) (st.regs 4 0)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st fmhaNormMul = some st' ∧
      (f32SignedValue (st'.regs 218 k) -
        f32SignedValue (st.regs 74 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 74 k) (st.regs 4 0)) :=
  fmhaNormMul_float_value fp32AluModel st k hk hok

/-- PC 1975 with the concrete FMA half-ulp budget. -/
theorem lseMad_value_concrete (st : TlaState)
    (hok : f32FmaOk (st.regs 7 0) (st.regs 2 4) (st.regs 1 2)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseMad = some st' ∧
      (f32SignedValue (st'.regs 2 1) -
        (f32SignedValue (st.regs 7 0) * f32SignedValue (st.regs 2 4) +
          f32SignedValue (st.regs 1 2))).abs ≤
        f32HalfUlp (fmaResultWord (st.regs 7 0) (st.regs 2 4) (st.regs 1 2)) :=
  lseMad_float_value fp32AluModel st hok

end IntelGpu
