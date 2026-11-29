-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaZeroFill
public import Intel.TlaFmhaWindow

@[expose] public section

/-!
# Running the accumulator zero-fill

The straight-line prologue PC 773-959 has no jumps. Running it through the
FMHA dispatcher from the canonical machine succeeds and leaves all 128
accumulator registers `r74`-`r201` at zero in every lane.
-/

namespace IntelGpu

/-- The straight-line mainloop prologue PC 773-959. -/
def fmhaPrologueSlice : List TlaInstr :=
  (fmhaPrefillPc.filter (fun p => 773 ≤ p.1 ∧ p.1 ≤ 959)).map (fun p => p.2)

/-- Run an instruction list, failing if any step is unclassified. -/
def runFmha? (m : TlaFullMachine) : List TlaInstr → Option TlaFullMachine
  | [] => some m
  | i :: is => (tlaStepFmha? m i).bind (fun p => runFmha? p.1 is)

/-- The machine after the prologue. -/
def fmhaPrologueAfter : Option TlaFullMachine :=
  runFmha? canonMachine fmhaPrologueSlice

/-- The number of jumps in the straight-line prologue. -/
def fmhaPrologueJumpCount : Nat :=
  (fmhaPrologueSlice.filter (fun i =>
    match i with
    | .predicated op _ => isJmpiOp op || isGotoOp op
    | _ => false)).length

/-- The all-zero lane check for `r74`-`r201`. -/
def fmhaPrologueZeroLanes : Bool :=
  (List.range 128).all (fun i => (List.range 16).all (fun e =>
    match fmhaPrologueAfter with
    | some m => m.state.regs (74 + i) e == 0
    | none => false))

set_option maxRecDepth 1000000 in
/-- The prologue is straight-line: no jumps. -/
theorem fmhaPrologueSlice_noJumps :
    (fmhaPrologueSlice.filter (fun i =>
      match i with
      | .predicated op _ => isJmpiOp op || isGotoOp op
      | _ => false)).length = 0 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- Every prologue instruction executes. -/
theorem fmhaPrologueAfter_some : fmhaPrologueAfter.isSome = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- After the prologue every accumulator register is zero. -/
theorem fmhaZeroFill_run : fmhaPrologueZeroLanes = true := by
  decide

end IntelGpu
