-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPFrags
public import Intel.TlaPExpChainCensus
public import Intel.TlaPRepackProvChain

@[expose] public section

/-!
# Closure census of the A window

The 272 A-window words are accounted for: 246 have a value theorem (the 64
simple exp/mad chains plus the 182 words of stages 330-340), 8 are the
PC 1367 spill reloads (depth 0), and the remaining 18 are `addHigh` words
whose add source is one of the recorded exps (1308, 1327, 1332, 1375) but
whose move chain has more than one move.

This module records the sets, proves the counts, and proves the closure
statement: every one of the 272 words falls into one of the three classes.
-/

namespace IntelGpu

set_option maxRecDepth 1000000

/-- The A-window indices covered by the value theorems of stages 330-340. -/
def stageRows : List Nat :=
  (List.range 16).map (fun l => 5*16+l)                     -- stage 330, r19
  ++ (List.range 8).map (fun l => 9*16+8+l)                 -- stage 333, r23 8-15
  ++ (List.range 8).map (fun l => 12*16+l)                  -- stage 333, r26 0-7
  ++ (List.range 8).map (fun l => 14*16+l)                  -- stage 333, r28 0-7
  ++ (List.range 8).map (fun l => 2*16+8+l)                 -- stage 334, r16 8-15
  ++ [15*16+2, 15*16+3]                                     -- stage 335, r29 2-3
  ++ (List.range 8).map (fun l => 9*16+l)                   -- stage 336, r23 0-7
  ++ (List.range 8).map (fun l => 12*16+8+l)                -- stage 336, r26 8-15
  ++ (List.range 8).map (fun l => 14*16+8+l)                -- stage 336, r28 8-15
  ++ (List.range 8).map (fun l => 15*16+8+l)                -- stage 336, r29 8-15
  ++ (List.range 16).map (fun l => 7*16+l)                  -- stage 337, r21
  ++ (List.range 16).map (fun l => 13*16+l)                 -- stage 337, r27
  ++ (List.range 8).map (fun l => 8+l)                      -- stage 337, r14 8-15
  ++ (List.range 8).map (fun l => 16+l)                     -- stage 337, r15 0-7
  ++ (List.range 8).map (fun l => 24+l)                     -- stage 337, r15 8-15
  ++ (List.range 16).map (fun l => 4*16+l)                  -- stage 338, r18
  ++ (List.range 16).map (fun l => 6*16+l)                  -- stage 338, r20
  ++ (List.range 16).map (fun l => 8*16+l)                  -- stage 338, r22
  ++ (List.range 16).map (fun l => 10*16+l)                 -- stage 338, r24
  ++ (List.range 4).map (fun l => 11*16+l)                  -- stage 339, r25 0-3
  ++ (List.range 8).map (fun l => 16*16+l)                  -- stage 339, r30 0-7
  ++ (List.range 4)                                         -- stage 340, r14 0-3
  ++ (List.range 4).map (fun l => 2*16+4+l)                 -- stage 340, r16 4-7

/-- A word has a value theorem. -/
def valueCovered (i : Nat) : Bool :=
  (simpleExpChainParams i).isSome || simpleMadChain? i || stageRows.contains i

/-- The add source of the word is a recorded exp output. -/
def expSourced (i : Nat) : Bool :=
  match aWordSourceProv i with
  | some (.other _) => true
  | _ => false

set_option maxRecDepth 1000000 in
/-- 246 words have a value theorem. -/
theorem valueCovered_count :
    ((List.range 272).filter valueCovered).length = 246 := by
  decide

set_option maxRecDepth 1000000 in
/-- The closure statement: every A-window word is value-covered, a load
(depth 0), or exp-sourced. -/
theorem awindow_classified :
    (List.range 272).all (fun i =>
      valueCovered i || decide (addDepth i == 0) || expSourced i) = true := by
  decide

/-- The residual: not value-covered and not a load. -/
def awindowResidual : List Nat :=
  (List.range 272).filter (fun i => !valueCovered i && !(decide (addDepth i == 0)))

set_option maxRecDepth 1000000 in
/-- Exactly 18 words remain. -/
theorem awindowResidual_length : awindowResidual.length = 18 := by
  decide

set_option maxRecDepth 1000000 in
/-- Every residual word is sourced from one of the four exps. -/
theorem awindowResidual_exp :
    awindowResidual.all (fun i =>
      match aWordSourceProv i with
      | some (.other pc) => [1308, 1327, 1332, 1375].contains pc
      | _ => false) = true := by
  decide

end IntelGpu
