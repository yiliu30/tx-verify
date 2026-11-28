-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPrefillCoverage
public import Intel.TlaFmhaPhys

@[expose] public section

/-!
# Register-window persistence

The V tile lives in `r30..r61` from the loads at PCs 1401/1402 to the first
PV DPAS at PC 1456. This module records the static fact that no instruction
in `1403..1455` writes a register in that window, the prerequisite for the
semantic frame theorem over the same run.
-/

namespace IntelGpu

/-- The GRF ranges an instruction may write. -/
def instrRegRanges : TlaInstr → List (Nat × Nat)
  | i =>
    match classifyFmha i with
    | .mov mv =>
        match mv.dst with
        | .reg g => [(g.num, 8)]
        | _ => []
    | .alu a =>
        match a.dst with
        | .r g => [(g.num, 8)]
        | _ => []
    | .math t => [(t.dst.num, 8)]
    | .sel s =>
        match s.dst with
        | .r g => [(g.num, 8)]
        | _ => []
    | .bfn b =>
        match b.dst with
        | .reg g => [(g.num, 8)]
        | _ => []
    | .b2d b =>
        match b.window? with
        | some w => [(w.base, w.count)]
        | none => []
    | .fmhaDpas d => [(d.acc0, 8)]
    | .dpas d => [(d.acc0, 8), (d.acc1, 8)]
    | _ => []

/-- Does the instruction avoid the register window `[lo, hi)`? -/
def framesWindow (i : TlaInstr) (lo hi : Nat) : Bool :=
  (instrRegRanges i).all (fun p => p.2 + p.1 ≤ lo || hi ≤ p.1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- No instruction between the V loads and the first PV DPAS writes `r30..r61`. -/
theorem pv_vwindow_untouched :
    (fmhaPrefillPc.filter (fun p => 1403 ≤ p.1 ∧ p.1 ≤ 1455)).all
      (fun p => framesWindow p.2 30 62) = true := by
  decide

/-- The instructions between the V loads and the first PV DPAS. -/
def pvSlice : List TlaInstr :=
  (fmhaPrefillPc.filter (fun p => 1403 ≤ p.1 ∧ p.1 ≤ 1455)).map (fun p => p.2)

/-- Run a straight-line instruction list through the FMHA dispatcher. -/
def runFmha (m : TlaFullMachine) (is : List TlaInstr) : TlaFullMachine :=
  is.foldl (fun m i => (tlaStepFmha? m i).map Prod.fst |>.getD m) m

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- The semantic check: the dispatcher run over `1403..1455` leaves every
register in `r30..r61` unchanged. -/
theorem pv_vwindow_persists :
    (List.range 32).all (fun i => (List.range 8).all (fun e =>
      (runFmha canonMachine pvSlice).state.regs (30 + i) e ==
        canonMachine.state.regs (30 + i) e)) = true := by
  decide

end IntelGpu
