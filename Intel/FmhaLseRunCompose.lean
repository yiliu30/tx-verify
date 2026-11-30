-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseInvBranch

@[expose] public section

/-!
# Model-aware LSE runner composition

`runLseOpsM` combines the model-free `LseOp` runner with `math`
instructions. This module provides the reusable composition laws:

* `runLseOpsM_op` embeds a model-free op list;
* `runLseOpsM_append` splits a run at a list boundary;
* `lsePrefixRun` runs the 1950-1953 select prefix;
* `lsePrefixRun_append` appends any tail to that prefix.

Keeping the tail abstract avoids kernel reductions over the full ALU list.
-/

namespace IntelGpu

theorem runLseOpsM_op (M : MufuModel) (st : TlaState) (ops : List LseOp) :
    runLseOpsM M st (ops.map .op) = runLseOps st ops := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih =>
      simp [runLseOpsM, runLseOps, lseOpMStep, ih]

theorem runLseOpsM_append (M : MufuModel) (st : TlaState)
    (a b : List LseOpM) :
    runLseOpsM M st (a ++ b) =
      (runLseOpsM M st a).bind (runLseOpsM M · b) := by
  induction a generalizing st with
  | nil => rfl
  | cons op ops ih =>
      simp [runLseOpsM, ih, Option.bind_assoc]

def lsePrefixOps : List LseOpM :=
  [.op (.mov lseLogNeg23), .op (.sel lseLogSel7), .op (.sel lseLogSel1)]

theorem lsePrefixRun (M : MufuModel) (st4 st5 st6 st7 : TlaState)
    (h5 : st5 = { st4 with regs := tlaMovStep st4.regs lseLogNeg23 })
    (h6 : st6 = TlaSel.step st5 lseLogSel7)
    (h7 : st7 = TlaSel.step st6 lseLogSel1) :
    runLseOpsM M st4 lsePrefixOps = some st7 := by
  subst st5
  subst st6
  subst st7
  simp [lsePrefixOps, runLseOpsM, lseOpMStep, lseOpStep]

theorem lsePrefixRun_append (M : MufuModel) (st4 st7 stF : TlaState)
    (tail : List LseOpM)
    (hprefix : runLseOpsM M st4 lsePrefixOps = some st7)
    (htail : runLseOpsM M st7 tail = some stF) :
    runLseOpsM M st4 (lsePrefixOps ++ tail) = some stF := by
  rw [runLseOpsM_append, hprefix]
  simp only [Option.bind]
  exact htail

end IntelGpu
