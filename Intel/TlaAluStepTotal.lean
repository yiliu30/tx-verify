-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaAluTotal

@[expose] public section

/-!
# Totality of the state-threaded ALU steps

Both `tlaAluStateStep?` and `tlaAluFloatStateStep?` succeed on every
instruction and every state: the opcode tables are total, and every
destination bank has a defined write. This is the step-level totality used
by the epilogue range.
-/

namespace IntelGpu

theorem tlaAluStateStep?_total (m : TlaFullMachine) (a : TlaAlu) :
    ∃ st, tlaAluStateStep? m.state a = some st := by
  dsimp only [tlaAluStateStep?]
  split
  · rename_i hnone
    obtain ⟨r, hr⟩ := tlaAluFun_some a.op _ _ _
    rw [hnone] at hr
    cases hr
  · rename_i r hsome
    cases a.dst <;> exact ⟨_, rfl⟩

theorem tlaAluFloatStateStep?_total (m : TlaFullMachine) (a : TlaAlu) :
    ∃ st, tlaAluFloatStateStep? fp32AluModel m.state a = some st := by
  dsimp only [tlaAluFloatStateStep?]
  split
  · rename_i hnone
    obtain ⟨r, hr⟩ := tlaAluFloatFun_some fp32AluModel a.op _ _ _
    rw [hnone] at hr
    cases hr
  · rename_i r hsome
    cases a.dst <;> exact ⟨_, rfl⟩

end IntelGpu
