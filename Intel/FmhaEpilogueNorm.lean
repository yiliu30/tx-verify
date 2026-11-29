-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaSumInv

@[expose] public section

/-!
# The epilogue normalization

PC 1777 starts the epilogue: `r218.0 = r74.0 * r4.0`. The first source is
per-lane and the reciprocal is a scalar sub-register; the remaining
normalization muls use `r4.1` through `r4.15`.
The `mul` value law is the word-level algebraic model (`TlaAlu` multiplies
the 32-bit words); FP32 rounding of the hardware `:f` multiply is not modeled
here. The stage verifies the dataflow/register targeting under that model.
-/

namespace IntelGpu

/-- PC 1777: `mul r218.0 = r74.0 * r4.0`. -/
def fmhaNormMul : TlaAlu :=
  ⟨.mul, ⟨16, 0, true⟩, .r ⟨218, 0, 0, 1, 1, 1⟩,
    .reg ⟨74, 0, 0, 1, 1, 0⟩, .reg ⟨4, 0, 0, 0, 1, 0⟩, none⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaNormMul :
    (fmhaParsedAt 1777).bind parseTlaAluPlain = some fmhaNormMul := by
  decide

/-- The first normalization mul writes `r218.k = r74.k * r4.0`. -/
theorem fmhaNormMul_value (st : TlaState) (k : Nat) (hk : k < 16) :
    ∃ st', tlaAluStateStep? st fmhaNormMul = some st' ∧
      st'.regs 218 k = st.regs 74 k * st.regs 4 0 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaNormMul, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive, hk]

/-- The destination register of a normalization mul, if the statement is one. -/
def fmhaNormMulDst (i : TlaInstr) : Option Nat :=
  match parseTlaAluPlain i with
  | some a =>
      match a.op, a.dst, a.src1, a.src2 with
      | .mul, .r g, .reg _, .reg g2 =>
          if g2.num = 4 ∧ g2.vstride = 0 then some g.num else none
      | _, _, _, _ => none
  | none => none

/-- The normalization destinations in PC 1777-1880. -/
def fmhaNormDsts : List Nat :=
  (List.range 226).filter (fun r =>
    ((fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1880)).filterMap
      (fun p => fmhaNormMulDst p.2)).contains r)

set_option maxRecDepth 1000000 in
/-- The epilogue has 76 normalization muls in this window. -/
theorem fmhaNorm_count :
    ((fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1880)).filterMap
      (fun p => fmhaNormMulDst p.2)).length = 76 := by
  decide

set_option maxRecDepth 1000000 in
/-- They target `r7`-`r58` and the `r202`-`r225` output fragments. -/
theorem fmhaNorm_dsts :
    fmhaNormDsts = (List.range 52).map (fun i => 7 + i) ++
      (List.range 24).map (fun i => 202 + i) := by
  decide

end IntelGpu
