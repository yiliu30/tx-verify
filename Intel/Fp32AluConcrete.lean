-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluModel
public import Intel.Fp32Add
public import Intel.Fp32Fma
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

/-- The finite-normal class used by the FMA contract. -/
def f32FmaOk (a b c : Word) : Prop :=
  FmaNormalInputs a b c ∧ 2 ^ 174 ≤ (fmaScaledInt a b c).natAbs ∧
    fmaRoundedFine (fmaScaledInt a b c).natAbs < 2 ^ 428

/-- The FP32 fused multiply-add contract, in the `Fp32AluModel` shape. -/
theorem fp32Fma_value (a b c : Word) (h : f32FmaOk a b c) :
    (f32SignedValue (fmaResultWord a b c) -
        (f32SignedValue a * f32SignedValue b + f32SignedValue c)).abs ≤
      f32HalfUlp (fmaResultWord a b c) :=
  fmaResult_halfUlp a b c h.1 h.2.1 h.2.2

/-- The concrete FP32 scalar ALU model. -/
def fp32AluModel : Fp32AluModel where
  mul := fp32Mul
  mulErr := fun a b => f32HalfUlp (fp32Mul a b)
  mulOk := f32MulOk
  mul_value := by
    intro a b h
    exact f32SignedValue_fp32Mul_halfUlp a b h.2.2.1 h.2.2.2.1 h.2.2.2.2
  add := f32AddNormal
  addErr := fun a b => f32HalfUlp (f32AddNormal a b)
  addOk := f32AddOk
  add_value := fp32Add_value
  mad := fmaResultWord
  madErr := fun a b c => f32HalfUlp (fmaResultWord a b c)
  madOk := f32FmaOk
  mad_value := fp32Fma_value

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
