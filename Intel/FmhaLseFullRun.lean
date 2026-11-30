-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseRunCompose

@[expose] public section

/-!
# Full LSE runner composition

`lseFullRunCompose` composes the branch, select prefix and an abstract tail;
`lseTailCompose` composes the ALU segment with an abstract tail. Keeping the
tail abstract avoids kernel reductions over the full instruction list.
-/

namespace IntelGpu

theorem lseFullRunCompose (M : MufuModel) (st0 st4 st7 stF : TlaState)
    (tail : List LseOpM)
    (hBranch : runLseOpsM M st0 lseBranchOps = some st4)
    (hPrefix : runLseOpsM M st4 lsePrefixOps = some st7)
    (hTail : runLseOpsM M st7 tail = some stF) :
    runLseOpsM M st0 (lseBranchOps ++ (lsePrefixOps ++ tail)) = some stF := by
  rw [runLseOpsM_append, hBranch]
  simp only [Option.bind]
  rw [runLseOpsM_append, hPrefix]
  simp only [Option.bind]
  exact hTail

theorem lseTailCompose (M : MufuModel) (st7 st8 stF : TlaState)
    (tail : List LseOpM)
    (hAlu : runLseOpsM M st7 (lseAluOps.map .op) = some st8)
    (hOut : runLseOpsM M st8 tail = some stF) :
    runLseOpsM M st7 (lseAluOps.map .op ++ tail) = some stF := by
  rw [runLseOpsM_append, hAlu]
  simp only [Option.bind]
  exact hOut

end IntelGpu
