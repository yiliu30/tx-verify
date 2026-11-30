-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueNormAll

@[expose] public section

/-!
# FP32 value law for the complete normalization table

Every one of the 128 normalization muls in PCs 1777-1965 parses to
`fmhaNormMulEntryAlu`, and each one writes `fp32Mul` of its source and
reciprocal with the stage-412 half-ulp bound. This is the per-entry layer
for the end-to-end epilogue output composition.
-/

namespace IntelGpu

def fmhaNormMulEntryAlu (e : FmhaNormMulEntry) : TlaAlu :=
  ⟨.mul, ⟨16, 0, true⟩, .r ⟨e.dstReg, 0, 0, 1, 1, 1⟩,
    .reg ⟨e.src1Reg, 0, e.src1Sub, 1, 1, 0⟩,
    .reg ⟨4, 0, e.src2Sub, 0, 1, 0⟩, none⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem fmhaNormMulEntriesAll_alu :
    fmhaNormMulEntriesAll.all (fun e =>
      decide ((fmhaParsedAt e.pc).bind parseTlaAluPlain =
        some (fmhaNormMulEntryAlu e))) = true := by decide

set_option maxRecDepth 1000000 in
theorem fmhaNormMulEntryAlu_float_value (e : FmhaNormMulEntry) (st : TlaState)
    (k : Nat) (hk : k < 16)
    (hok : f32MulOk (st.regs e.src1Reg (e.src1Sub + k)) (st.regs 4 e.src2Sub)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st (fmhaNormMulEntryAlu e) = some st' ∧
      st'.regs e.dstReg k = fp32Mul (st.regs e.src1Reg (e.src1Sub + k)) (st.regs 4 e.src2Sub) ∧
      (f32SignedValue (st'.regs e.dstReg k) -
        f32SignedValue (st.regs e.src1Reg (e.src1Sub + k)) *
          f32SignedValue (st.regs 4 e.src2Sub)).abs ≤
        f32HalfUlp (fp32Mul (st.regs e.src1Reg (e.src1Sub + k)) (st.regs 4 e.src2Sub)) := by
  let st' : TlaState :=
    { st with regs := (writeTlaMasked st.regs ⟨e.dstReg, 0, 0, 1, 1, 1⟩
        ⟨16, 0, true⟩
        (fun i => fp32Mul (st.regs e.src1Reg (e.src1Sub + i)) (st.regs 4 e.src2Sub))) }
  have hstep : tlaAluFloatStateStep? fp32AluModel st (fmhaNormMulEntryAlu e) =
      some st' := by
    simp [st', fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?,
      tlaAluFloatFun, tlaAluFun, readTlaSrcState, srcIndex]
  have hword : st'.regs e.dstReg k =
      fp32Mul (st.regs e.src1Reg (e.src1Sub + k)) (st.regs 4 e.src2Sub) := by
    simp [st', writeTlaMasked, Exec.laneActive, hk]
  refine ⟨st', hstep, hword, ?_⟩
  rw [hword]
  exact f32SignedValue_fp32Mul_halfUlp _ _ hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2

theorem fmhaNormMulEntriesAll_alu_spec (e : FmhaNormMulEntry)
    (he : e ∈ fmhaNormMulEntriesAll) :
    (fmhaParsedAt e.pc).bind parseTlaAluPlain = some (fmhaNormMulEntryAlu e) := by
  have hall := List.all_eq_true.mp fmhaNormMulEntriesAll_alu
  exact of_decide_eq_true (hall e he)

end IntelGpu
