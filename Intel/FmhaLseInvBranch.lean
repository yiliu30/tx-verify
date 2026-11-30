-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseFullChain

@[expose] public section

/-!
# The LSE inv branch prefix, PC 1940-1944

`LseOpM`/`runLseOpsM` extend the `LseOp` runner with `math` instructions.
`lseBranchOps` runs PC 1940 `inv`, the 1941/1943 comparisons and the 1942
sign mask. `lseInvBranchPrefix` proves the `inv` MUFU budget and that the
positive-finite branch to `_0_136` is taken.
-/

namespace IntelGpu

inductive LseOpM where
  | op (o : LseOp)
  | math (m : TlaMath)

def lseOpMStep (M : MufuModel) (st : TlaState) : LseOpM → Option TlaState
  | .op o => lseOpStep st o
  | .math m => some { st with regs := TlaMath.step M st.regs m }

def runLseOpsM (M : MufuModel) (st : TlaState) : List LseOpM → Option TlaState
  | [] => some st
  | op :: ops => (lseOpMStep M st op).bind (runLseOpsM M · ops)

def lseBranchOps : List LseOpM :=
  [.math lseInv, .op (.cmp lsePosCmp), .op (.aluInt lseAbsMask), .op (.cmp lseFiniteCmp)]

theorem lseAbsMask_frame22 (st st' : TlaState)
    (h : tlaAluStateStep? st lseAbsMask = some st') :
    st'.regs 2 2 = st.regs 2 2 := by
  unfold tlaAluStateStep? at h
  simp [lseAbsMask, tlaAluFun] at h
  cases h
  rfl

set_option maxRecDepth 1000000 in
theorem lseInvBranchPrefix (M : MufuModel) (hm : M.Spec) (st0 : TlaState)
    (hx : M.toRat (st0.regs 4 0) ≠ 0)
    (hpos : 0#32 < (TlaMath.step M st0.regs lseInv) 2 2)
    (hfin : (((TlaMath.step M st0.regs lseInv) 2 2) &&& 0x7FFFFFFF) <
      (0x7F800000 : Word)) :
    ∃ st4, runLseOpsM M st0 lseBranchOps = some st4 ∧
      (M.toRat (st4.regs 2 2) - M.invRef (M.toRat (st0.regs 4 0))).abs ≤ M.invErr ∧
      (parseTlaCond lseFiniteJmp.predicate).taken st4 = true := by
  let st1 : TlaState := { st0 with regs := TlaMath.step M st0.regs lseInv }
  let st2 : TlaState := TlaCmp.step st1 lsePosCmp
  obtain ⟨st3, h3, _hv3⟩ := lseAbsMask_value st2
  let st4 : TlaState := TlaCmp.step st3 lseFiniteCmp
  have hpos' : 0#32 < st1.regs 2 2 := hpos
  have hfin' : (st1.regs 2 2 &&& 0x7FFFFFFF) < (0x7F800000 : Word) := hfin
  have hbranch := lseSoftwarePath st1 st2 st3 st4 hpos' hfin' rfl h3 rfl
  have hinv_val : st1.regs 2 2 = M.invFun (st0.regs 4 0) := by
    dsimp [st1]
    exact lseInv_value M st0.regs
  have h22 : st4.regs 2 2 = st1.regs 2 2 := by
    have h43 : st4.regs 2 2 = st3.regs 2 2 := by
      dsimp [st4]
      exact TlaCmp.step_regs st3 lseFiniteCmp 2 2
    have h32 : st3.regs 2 2 = st2.regs 2 2 := lseAbsMask_frame22 st2 st3 h3
    have h21 : st2.regs 2 2 = st1.regs 2 2 := by
      dsimp [st2]
      exact TlaCmp.step_regs st1 lsePosCmp 2 2
    rw [h43, h32, h21]
  have hinv : (M.toRat (st4.regs 2 2) -
      M.invRef (M.toRat (st0.regs 4 0))).abs ≤ M.invErr := by
    rw [h22, hinv_val]
    exact MufuModel.inv_bound M hm (st0.regs 4 0) hx
  refine ⟨st4, ?_, hinv, hbranch⟩
  simp [runLseOpsM, lseBranchOps, lseOpMStep, lseOpStep, st1, st2, st4, h3]

end IntelGpu
