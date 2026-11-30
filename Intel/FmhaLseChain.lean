-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseSelectChain
public import Intel.FmhaLseLogPoly
public import Intel.FmhaLseHorner

@[expose] public section

/-!
# The LSE software-log2 chain

`LseOp`/`runLseOps` give a uniform state-threaded runner for ALU, integer
ALU, select and move instructions. `lseAluOps` covers PCs 1954-1972 and
`lseAluChain` proves the final `r2.4` is `lseAluWord`.

`lseSoftwareChain` prepends the 1950-1953 select chain, so the full software
log2 data path from PC 1950 through PC 1972 is one state-threaded theorem.
The integer bias adds (1954/1956) use `.aluInt`; treating them as FP32 adds
would be wrong.
-/

namespace IntelGpu

inductive LseOp where
  | alu (a : TlaAlu)
  | aluInt (a : TlaAlu)
  | sel (s : TlaSel)
  | mov (m : TlaMov)
  | cmp (c : TlaCmp)

def lseOpStep (st : TlaState) : LseOp → Option TlaState
  | .alu a => tlaAluFloatStateStep? fp32AluModel st a
  | .aluInt a => tlaAluStateStep? st a
  | .sel s => some (TlaSel.step st s)
  | .mov m => some { st with regs := tlaMovStep st.regs m }
  | .cmp c => some (TlaCmp.step st c)

def runLseOps (st : TlaState) : List LseOp → Option TlaState
  | [] => some st
  | op :: ops => (lseOpStep st op).bind (runLseOps · ops)

def lseCloseOps : List LseOp :=
  [.alu lseLogSquare, .alu lseLogSquareMad, .alu lseLogFinalMad, .alu lseLogFinal]

theorem lseCloseOps_value (st : TlaState) :
    ∃ st', runLseOps st lseCloseOps = some st' ∧
      st'.regs 2 4 =
        fmaResultWord
          (fmaResultWord
            (fmaResultWord (st.regs 2 2) (st.regs 2 2)
              (fp32Mul (st.regs 2 2) (st.regs 2 1)))
            (st.regs 1 4) (st.regs 2 3))
          (st.regs 1 3) (st.regs 2 3) := by
  simp [runLseOps, lseCloseOps, lseOpStep, tlaAluFloatStateStep?, tlaAluFloatFun,
    lseLogSquare, lseLogSquareMad, lseLogFinalMad, lseLogFinal, fp32AluModel,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

def lseAluOps : List LseOp :=
  [ .aluInt lseLogBiasSub,
    .alu lseLogMant,
    .aluInt lseLogBiasAdd,
    .alu lseLogExp,
    .alu lseLogOneSub,
    .alu lseLogExpAdd,
    .alu lseLogInitMad,
    .alu (fmhaHornerStep 12),
    .alu (fmhaHornerStep 13),
    .alu (fmhaHornerStep 11),
    .alu (fmhaHornerStep 10),
    .alu (fmhaHornerStep 7),
    .alu (fmhaHornerStep 6),
    .alu (fmhaHornerStep 5),
    .alu lseLogSquare,
    .alu lseLogSquareMad,
    .alu lseLogFinalMad,
    .alu lseLogFinal ]

def lseAluWord (st : TlaState) : Word :=
  let r22a := st.regs 2 1 + (3235206485 : Word)
  let r21c := r22a &&& 0x7FFFFF
  let r26 := r21c + (1059760811 : Word)
  let r21d := r22a.sshiftRight 23
  let r22b := f32AddNormal r26 lseNegOneWord
  let r23b := f32AddNormal (st.regs 2 7) r21d
  let x := r22b
  let c0 := fmaResultWord (st.regs 1 14) (st.regs 1 15) r22b
  let c1 := fmaResultWord (st.regs 1 12) x c0
  let c2 := fmaResultWord (st.regs 1 13) x c1
  let c3 := fmaResultWord (st.regs 1 11) x c2
  let c4 := fmaResultWord (st.regs 1 10) x c3
  let c5 := fmaResultWord (st.regs 1 7) x c4
  let c6 := fmaResultWord (st.regs 1 6) x c5
  let c7 := fmaResultWord (st.regs 1 5) x c6
  let s1 := fp32Mul x c7
  let s2 := fmaResultWord x x s1
  let s3 := fmaResultWord s2 (st.regs 1 4) r23b
  fmaResultWord s3 (st.regs 1 3) r23b

set_option maxRecDepth 10000000 in
theorem lseAluChain (st : TlaState) :
    ∃ st', runLseOps st lseAluOps = some st' ∧
      st'.regs 2 4 = lseAluWord st := by
  simp [runLseOps, lseAluOps, lseOpStep, tlaAluFloatStateStep?, tlaAluStateStep?,
    tlaAluFloatFun,
    tlaAluFun, lseAluWord, lseLogBiasSub, lseLogMant, lseLogBiasAdd, lseLogExp,
    lseLogOneSub, lseLogExpAdd, lseLogInitMad, fmhaHornerStep, lseLogSquare,
    lseLogSquareMad, lseLogFinalMad, lseLogFinal, lseNegOneWord, fp32AluModel,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem lseSoftwareChain (st st1 st2 st3 : TlaState)
    (h1 : st1 = { st with regs := tlaMovStep st.regs lseLogNeg23 })
    (h2 : st2 = TlaSel.step st1 lseLogSel7)
    (h3 : st3 = TlaSel.step st2 lseLogSel1) :
    ∃ st', runLseOps st3 lseAluOps = some st' ∧
      st'.regs 2 4 = lseAluWord st3 ∧
      st3.regs 2 1 =
        (if st.flags 3 1 = 0 then st.regs 2 2 else st.regs 2 3) ∧
      st3.regs 2 7 =
        (if st.flags 3 1 = 0 then (0#32 : Word)
          else BitVec.ofInt 32 (0xC1B80000 : Int)) := by
  have hsel := lseLogSelectChain st st1 st2 st3 h1 h2 h3
  have h27 : st3.regs 2 7 = st2.regs 2 7 := by
    rw [h3]
    simp [TlaSel.step, lseLogSel1, writeTlaMasked, Exec.laneActive]
  obtain ⟨st', hrun, hval⟩ := lseAluChain st3
  exact ⟨st', hrun, hval, hsel.2, by rw [h27]; exact hsel.1⟩

end IntelGpu
