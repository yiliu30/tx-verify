-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPlain
public import Intel.TlaBlock2d
public import Intel.TlaMovDecode
public import Intel.TlaMath
public import Intel.TlaWordMove
public import Intel.FmhaPrefillCoverage
public import Intel.TlaFmhaDpas

@[expose] public section

/-!
# The PV phase's interleaved schedule

The 32 PV DPAS atoms run interleaved with in-place accumulator rescales,
LSE stores, spill reloads and V-tile reloads. Between consecutive atoms the
only writes into the operand windows are six `load_block2d` V-tile loads
(`r30:16` and `r46:16`, three each): the repacked P window `r14..r29` is
stable across the whole PV phase, and every V refresh is one of the
recorded loads. All other interleaved writes land below `r14` (scalar
address arithmetic) or at or above `r106` (accumulator rescales).
-/

namespace IntelGpu

/-- The accumulator register number of a DPAS header, e.g. `r98:f`. -/
def dpasAccNum (s : String) : Option Nat :=
  match numRuns (operandCore s) with
  | [n] => some n
  | [n, _] => some n
  | [n, _, _, _, _] => some n
  | _ => none

/-- Program counters of the PV DPAS atoms: DPAS with accumulator block at
or above `r74`. -/
def pvInterleavePcs : List Nat :=
  fmhaPrefillPc.filterMap fun q =>
    match parseFmhaDpas q.2 with
    | some d => if 74 ≤ d.acc0 then some q.1 else none
    | none => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem pvInterleavePcs_length : pvInterleavePcs.length = 32 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The 32 PV atom program counters. -/
theorem pvInterleavePcs_eq :
    pvInterleavePcs =
      [1456, 1457, 1459, 1460, 1468, 1469, 1470, 1471, 1579, 1580, 1581,
       1582, 1585, 1586, 1587, 1588, 1619, 1620, 1621, 1622, 1629, 1630,
       1631, 1632, 1646, 1647, 1648, 1649, 1651, 1652, 1653, 1654] := by
  decide

/-- The instructions strictly between two consecutive PV atoms. -/
def pvInterleaveGap : List (Nat × TlaInstr) :=
  fmhaPrefillPc.filter fun q =>
    (pvInterleavePcs.any (fun a => a < q.1)) &&
      (pvInterleavePcs.any (fun a => q.1 < a)) && !(pvInterleavePcs.contains q.1)

/-- The destination window of an ALU form. -/
def aluWindow (a : TlaAlu) : Option (Nat × Nat) :=
  match a.dst with
  | .r g => some (g.num, (a.exec.size + 7) / 8)
  | _ => none

/-- The destination window of a move form. -/
def movWindow (m : TlaMov) : Option (Nat × Nat) :=
  match m.dst with
  | .reg g => some (g.num, (m.exec.size + 7) / 8)
  | _ => none

/-- The destination window of a `sel` form. A parenthesised predicate
operand is followed by the destination; otherwise the destination is the
first operand. -/
def selWindow (e : String) (rest : List String) : Option (Nat × Nat) :=
  let span := match parseTlaExec e with
    | some ex => (ex.size + 7) / 8
    | none => 1
  match rest with
  | a :: b :: _ =>
      if listHasPrefix "(".toList a.toList then
        match parseTlaDst b with
        | some (.reg g) => some (g.num, span)
        | _ => none
      else
        match parseTlaDst a with
        | some (.reg g) => some (g.num, span)
        | _ => none
  | [a] =>
      match parseTlaDst a with
      | some (.reg g) => some (g.num, span)
      | _ => none
  | [] => none

/-- The select forms of the transition block. -/
def selWindow? : TlaInstr → Option (Nat × Nat)
  | .plain "sel" (e :: rest) => selWindow e rest
  | .predicated op (e :: rest) =>
      if listHasPrefix "les".toList op.toList.reverse then
        selWindow e rest
      else none
  | _ => none

/-- The register window written by one of the decoded forms. Stores and
synchronisation write no register. -/
def TlaInstr.writeWindow? : TlaInstr → Option (Nat × Nat)
  | .dpas _ acc0 _ _ _ _ => (dpasAccNum acc0).map fun n => (n, 8)
  | ins =>
      match parseTlaAluPlain ins with
      | some a => aluWindow a
      | none =>
          match parseTlaAluInstr ins with
          | some a => aluWindow a
          | none =>
              match parsePWordMove ins with
              | some m => some (m.dst, 2)
              | none =>
                  match parseTlaMovPlain ins with
                  | some m => movWindow m
                  | none =>
                      match parseTlaMovInstr ins with
                      | some m => movWindow m
                      | none =>
                          match parseTlaMath ins with
                          | some m =>
                              some (m.dst.num, (m.exec.size + 7) / 8)
                          | none =>
                              match parseTlaBlock2dPlain ins with
                              | some b =>
                                  if isPlainB2dOp b.opcode then b.regWindow?
                                  else none
                              | none =>
                                  match parseTlaBlock2dInstr ins with
                                  | some b =>
                                      if b.isLoad then b.regWindow? else none
                                  | none => selWindow? ins

/-- Does the instruction write any register in `[lo, hi)`? -/
def TlaInstr.hitsWindow (ins : TlaInstr) (lo hi : Nat) : Bool :=
  match ins.writeWindow? with
  | some (b, n) => b < hi && lo < b + n
  | none => false

/-- Every interleaved write touching `r14..r105`, as `(pc, base, width)`. -/
def pvInterleaveWrites : List (Nat × Nat × Nat) :=
  pvInterleaveGap.filterMap fun q =>
    match q.2.writeWindow? with
    | some (b, n) => if b < 106 && 14 < b + n then some (q.1, b, n) else none
    | none => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Between PV atoms, the only writes into `r14..r105` are the six V-tile
loads: `r46:16` at 1543, `r30:16` at 1545, `r30:16` at 1606, `r46:16` at
1609, `r46:16` at 1624 and `r30:16` at 1636. -/
theorem pvInterleaveWrites_eq :
    pvInterleaveWrites =
      [(1543, 46, 16), (1545, 30, 16), (1606, 30, 16), (1609, 46, 16),
       (1624, 46, 16), (1636, 30, 16)] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The repacked P window `r14..r29` is never written between PV atoms. -/
theorem pvInterleave_pWindow_stable :
    (pvInterleaveGap.all (fun q => !q.2.hitsWindow 14 30)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The V window `r30..r61` is refreshed only at the recorded load PCs. -/
theorem pvInterleave_vWindow_writes :
    (pvInterleaveGap.filter (fun q => q.2.hitsWindow 30 62)).map
        (fun q => q.1) =
      [1543, 1545, 1606, 1609, 1624, 1636] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The registers `r62..r105` are untouched between PV atoms. -/
theorem pvInterleave_mid_stable :
    (pvInterleaveGap.all (fun q => !q.2.hitsWindow 62 106)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every interleaved instruction is one of the decoded forms. -/
theorem pvInterleave_forms :
    (pvInterleaveGap.all (fun q =>
      (parseTlaAluPlain q.2).isSome || (parseTlaMovPlain q.2).isSome ||
        (parseTlaBlock2dPlain q.2).isSome ||
        (parseTlaBlock2dInstr q.2).isSome ||
        (match q.2 with
         | .plain op _ => listHasPrefix "sync".toList op.toList
         | _ => false) ||
        (match q.2 with
         | .predicated op (_ :: dst :: _) =>
             (op = "(W) mov" || op = "(W) add") && (parseTlaDst dst).isSome
         | _ => false))) = true := by
  decide

end IntelGpu
