-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluConcreteBase
public import Intel.FmhaLseLogPoly

@[expose] public section

/-!
# The software-log2 float path

PCs 1951-1961 scale and renormalize the log2 input, and PCs 1969-1971 close
the polynomial. This module models the seven float arithmetic sites
(`mul`/`add`/`mad`) and proves their concrete `fp32AluModel` word and
half-ulp laws:

* 1951 `mul r2.3 = r2.2 * 2^23`;
* 1958 `add r2.2 = r2.6 - 1`;
* 1960 `add r2.3 = r2.7 + r2.1`;
* 1961 initial `mad`;
* 1969 `mul`, 1970 `mad`, 1971 final `mad`.

The integer bit-manipulation sites (1954/1956/1959) and selects stay at the
word level; their arithmetic-free laws are separate.
-/

namespace IntelGpu

def lseLogScale : TlaAlu :=
  ⟨.mul, ⟨1, 0, true⟩, .r ⟨2, 0, 3, 1, 1, 1⟩,
    .reg ⟨2, 0, 2, 0, 1, 0⟩, .imm (0x4B000000 : Int) .d32, none⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogScale :
    (lseParsedAt 1951).bind parseTlaAluInstr = some lseLogScale := by
  decide

def lseLogOneSub : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨2, 0, 2, 1, 1, 1⟩,
    .reg ⟨2, 0, 6, 0, 1, 0⟩, .imm (0xBF800000 : Int) .d32, none⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogOneSub :
    (lseParsedAt 1958).bind parseTlaAluInstr = some lseLogOneSub := by
  decide

def lseLogExpAdd : TlaAlu :=
  ⟨.add, ⟨1, 0, true⟩, .r ⟨2, 0, 3, 1, 1, 1⟩,
    .reg ⟨2, 0, 7, 0, 1, 0⟩, .reg ⟨2, 0, 1, 0, 1, 0⟩, none⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogExpAdd :
    (lseParsedAt 1960).bind parseTlaAluInstr = some lseLogExpAdd := by
  decide

def lseLogInitMad : TlaAlu :=
  ⟨.mad, ⟨1, 0, true⟩, .r ⟨2, 0, 1, 1, 1, 1⟩,
    .reg ⟨1, 0, 14, 0, 1, 0⟩, .reg ⟨1, 0, 15, 0, 1, 0⟩,
    some (.reg ⟨2, 0, 2, 0, 1, 0⟩)⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogInitMad :
    (lseParsedAt 1961).bind parseTlaAluInstr = some lseLogInitMad := by
  decide

def lseLogSquare : TlaAlu :=
  ⟨.mul, ⟨1, 0, true⟩, .r ⟨2, 0, 1, 1, 1, 1⟩,
    .reg ⟨2, 0, 2, 0, 1, 0⟩, .reg ⟨2, 0, 1, 0, 1, 0⟩, none⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogSquare :
    (lseParsedAt 1969).bind parseTlaAluInstr = some lseLogSquare := by
  decide

def lseLogSquareMad : TlaAlu :=
  ⟨.mad, ⟨1, 0, true⟩, .r ⟨2, 0, 1, 1, 1, 1⟩,
    .reg ⟨2, 0, 2, 0, 1, 0⟩, .reg ⟨2, 0, 2, 0, 1, 0⟩,
    some (.reg ⟨2, 0, 1, 0, 1, 0⟩)⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogSquareMad :
    (lseParsedAt 1970).bind parseTlaAluInstr = some lseLogSquareMad := by
  decide

def lseLogFinalMad : TlaAlu :=
  ⟨.mad, ⟨1, 0, true⟩, .r ⟨2, 0, 1, 1, 1, 1⟩,
    .reg ⟨2, 0, 1, 0, 1, 0⟩, .reg ⟨1, 0, 4, 0, 1, 0⟩,
    some (.reg ⟨2, 0, 3, 0, 1, 0⟩)⟩

set_option maxRecDepth 1000000 in
theorem parseLseLogFinalMad :
    (lseParsedAt 1971).bind parseTlaAluInstr = some lseLogFinalMad := by
  decide

def lseTwoPow23 : Word := BitVec.ofInt 32 (0x4B000000 : Int)

def lseNegOneWord : Word := BitVec.ofInt 32 (0xBF800000 : Int)

theorem lseLogScale_float_value (st : TlaState)
    (hok : f32MulOk (st.regs 2 2) lseTwoPow23) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogScale = some st' ∧
      st'.regs 2 3 = fp32Mul (st.regs 2 2) lseTwoPow23 ∧
      (f32SignedValue (st'.regs 2 3) -
        f32SignedValue (st.regs 2 2) * f32SignedValue lseTwoPow23).abs ≤
        f32HalfUlp (fp32Mul (st.regs 2 2) lseTwoPow23) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [lseLogScale, lseTwoPow23, fp32AluModel, readTlaSrcState, srcIndex,
      writeTlaMasked, Exec.laneActive]
  · exact f32SignedValue_fp32Mul_halfUlp _ _ hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2

theorem lseLogOneSub_float_value (st : TlaState)
    (hok : f32AddOk (st.regs 2 6) lseNegOneWord) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogOneSub = some st' ∧
      st'.regs 2 2 = f32AddNormal (st.regs 2 6) lseNegOneWord ∧
      (f32SignedValue (st'.regs 2 2) -
        (f32SignedValue (st.regs 2 6) + f32SignedValue lseNegOneWord)).abs ≤
        f32HalfUlp (f32AddNormal (st.regs 2 6) lseNegOneWord) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [lseLogOneSub, lseNegOneWord, fp32AluModel, readTlaSrcState, srcIndex,
      writeTlaMasked, Exec.laneActive]
  · exact fp32Add_value _ _ hok

theorem lseLogExpAdd_float_value (st : TlaState)
    (hok : f32AddOk (st.regs 2 7) (st.regs 2 1)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogExpAdd = some st' ∧
      st'.regs 2 3 = f32AddNormal (st.regs 2 7) (st.regs 2 1) ∧
      (f32SignedValue (st'.regs 2 3) -
        (f32SignedValue (st.regs 2 7) + f32SignedValue (st.regs 2 1))).abs ≤
        f32HalfUlp (f32AddNormal (st.regs 2 7) (st.regs 2 1)) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [lseLogExpAdd, fp32AluModel, readTlaSrcState, srcIndex, writeTlaMasked,
      Exec.laneActive]
  · exact fp32Add_value _ _ hok

theorem lseLogInitMad_float_value (st : TlaState)
    (hok : f32FmaOk (st.regs 1 14) (st.regs 1 15) (st.regs 2 2)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogInitMad = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 1 14) (st.regs 1 15) (st.regs 2 2) ∧
      (f32SignedValue (st'.regs 2 1) -
        (f32SignedValue (st.regs 1 14) * f32SignedValue (st.regs 1 15) +
          f32SignedValue (st.regs 2 2))).abs ≤
        f32HalfUlp (fmaResultWord (st.regs 1 14) (st.regs 1 15) (st.regs 2 2)) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [lseLogInitMad, fp32AluModel, readTlaSrcState, srcIndex, writeTlaMasked,
      Exec.laneActive]
  · exact fp32Fma_value _ _ _ hok

theorem lseLogSquare_float_value (st : TlaState)
    (hok : f32MulOk (st.regs 2 2) (st.regs 2 1)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogSquare = some st' ∧
      st'.regs 2 1 = fp32Mul (st.regs 2 2) (st.regs 2 1) ∧
      (f32SignedValue (st'.regs 2 1) -
        f32SignedValue (st.regs 2 2) * f32SignedValue (st.regs 2 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 2 2) (st.regs 2 1)) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [lseLogSquare, fp32AluModel, readTlaSrcState, srcIndex, writeTlaMasked,
      Exec.laneActive]
  · exact f32SignedValue_fp32Mul_halfUlp _ _ hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2

theorem lseLogSquareMad_float_value (st : TlaState)
    (hok : f32FmaOk (st.regs 2 2) (st.regs 2 2) (st.regs 2 1)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogSquareMad = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 2 2) (st.regs 2 2) (st.regs 2 1) ∧
      (f32SignedValue (st'.regs 2 1) -
        (f32SignedValue (st.regs 2 2) * f32SignedValue (st.regs 2 2) +
          f32SignedValue (st.regs 2 1))).abs ≤
        f32HalfUlp (fmaResultWord (st.regs 2 2) (st.regs 2 2) (st.regs 2 1)) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [lseLogSquareMad, fp32AluModel, readTlaSrcState, srcIndex,
      writeTlaMasked, Exec.laneActive]
  · exact fp32Fma_value _ _ _ hok

theorem lseLogFinalMad_float_value (st : TlaState)
    (hok : f32FmaOk (st.regs 2 1) (st.regs 1 4) (st.regs 2 3)) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogFinalMad = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 2 1) (st.regs 1 4) (st.regs 2 3) ∧
      (f32SignedValue (st'.regs 2 1) -
        (f32SignedValue (st.regs 2 1) * f32SignedValue (st.regs 1 4) +
          f32SignedValue (st.regs 2 3))).abs ≤
        f32HalfUlp (fmaResultWord (st.regs 2 1) (st.regs 1 4) (st.regs 2 3)) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [lseLogFinalMad, fp32AluModel, readTlaSrcState, srcIndex,
      writeTlaMasked, Exec.laneActive]
  · exact fp32Fma_value _ _ _ hok

theorem lseLogSquare_word (st : TlaState) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogSquare = some st' ∧
      st'.regs 2 1 = fp32Mul (st.regs 2 2) (st.regs 2 1) := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogSquare, fp32AluModel, readTlaSrcState, srcIndex, writeTlaMasked,
    Exec.laneActive]

theorem lseLogSquareMad_word (st : TlaState) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogSquareMad = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 2 2) (st.regs 2 2) (st.regs 2 1) := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogSquareMad, fp32AluModel, readTlaSrcState, srcIndex,
    writeTlaMasked, Exec.laneActive]

theorem lseLogFinalMad_word (st : TlaState) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st lseLogFinalMad = some st' ∧
      st'.regs 2 1 = fmaResultWord (st.regs 2 1) (st.regs 1 4) (st.regs 2 3) := by
  refine ⟨_, rfl, ?_⟩
  simp [lseLogFinalMad, fp32AluModel, readTlaSrcState, srcIndex,
    writeTlaMasked, Exec.laneActive]

end IntelGpu
