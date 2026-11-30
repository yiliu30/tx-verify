-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseFullRun

@[expose] public section

/-!
# The single-run LSE chain

`lseFullRunChain` packages the branch, select prefix, ALU segment and output
ops into one runner result. The op list is kept abstract with an equality to
the segment composition, which avoids kernel reductions over the full list.
-/

namespace IntelGpu

def lseOutputOps : List LseOpM :=
  [.op (.alu lseMad), .op (.mov lseMov)]

theorem lseFullRunChain (M : MufuModel) (st0 st4 st7 st8 stF : TlaState)
    (ops : List LseOpM)
    (hops : ops =
      lseBranchOps ++ (lsePrefixOps ++ (lseAluOps.map .op ++ lseOutputOps)))
    (hBranch : runLseOpsM M st0 lseBranchOps = some st4)
    (hPrefix : runLseOpsM M st4 lsePrefixOps = some st7)
    (hAlu : runLseOpsM M st7 (lseAluOps.map .op) = some st8)
    (hOut : runLseOpsM M st8 lseOutputOps = some stF) :
    runLseOpsM M st0 ops = some stF := by
  have hTail : runLseOpsM M st7 (lseAluOps.map .op ++ lseOutputOps) = some stF :=
    lseTailCompose M st7 st8 stF lseOutputOps hAlu hOut
  have hcomp := lseFullRunCompose M st0 st4 st7 stF
    (lseAluOps.map .op ++ lseOutputOps) hBranch hPrefix hTail
  rwa [← hops] at hcomp

end IntelGpu
