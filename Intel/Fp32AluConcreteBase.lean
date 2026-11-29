-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluModel
public import Intel.Fp32Add
public import Intel.Fp32Fma

@[expose] public section

/-!
# The concrete FP32 scalar ALU model (base)

Instantiate the stage-413 contract with the proved multiply, add and fused
multiply-add models:

* `mul = fp32Mul` with the signed half-ulp budget;
* `add = f32AddNormal` with the finite-normal half-ulp budget;
* `mad = fmaResultWord` with the finite-normal half-ulp budget.

This module stays below the FMHA site modules so they can consume
`fp32AluModel` without a dependency cycle.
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

end IntelGpu
