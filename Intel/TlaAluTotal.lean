-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluModel

@[expose] public section

/-!
# Totality of the ALU opcode tables

Every integer ALU opcode and every float ALU opcode has a defined result:
`tlaAluFun` and `tlaAluFloatFun` return `some` for all operands. These are
the base facts for step totality over the epilogue range.
-/

namespace IntelGpu

theorem tlaAluFun_some (op : TlaAluOp) (f g h : Nat → Word) :
    ∃ r, tlaAluFun op f g h = some r := by
  cases op <;> exact ⟨_, rfl⟩

theorem tlaAluFloatFun_some (M : Fp32AluModel) (op : TlaAluOp)
    (f g h : Nat → Word) : ∃ r, tlaAluFloatFun M op f g h = some r := by
  cases op <;> exact ⟨_, rfl⟩

end IntelGpu
