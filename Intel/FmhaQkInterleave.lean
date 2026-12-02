-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPvInterleave

@[expose] public section

/-!
# The QK phase's interleaved schedule

The 32 QK DPAS atoms run interleaved with Q/K tile reloads, spill traffic
and scalar address arithmetic. Between consecutive atoms the writes into
the Q/K data window `r14..r37` are exactly the recorded loads and element
writes, the accumulators `r42..r66` (and `r38..r73` generally) are written
only by the DPAS atoms themselves, and the high operand windows
`r202..r249` are never touched. This is the QK counterpart of the PV
interleaving census and the reason the QK phase sum lifts to the raw
stream unchanged.
-/

namespace IntelGpu

/-- Program counters of the QK DPAS atoms: DPAS with accumulator block
below `r74`. -/
def qkInterleavePcs : List Nat :=
  fmhaPrefillPc.filterMap fun q =>
    match parseFmhaDpas q.2 with
    | some d => if d.acc0 < 74 then some q.1 else none
    | none => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem qkInterleavePcs_length : qkInterleavePcs.length = 32 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The 32 QK atom program counters. -/
theorem qkInterleavePcs_eq :
    qkInterleavePcs =
      [995, 1006, 1007, 1008, 1014, 1015, 1020, 1021, 1056, 1057, 1062,
       1063, 1067, 1068, 1075, 1076, 1104, 1105, 1110, 1111, 1115, 1116,
       1123, 1124, 1148, 1149, 1156, 1157, 1158, 1159, 1161, 1162] := by
  decide

/-- The instructions strictly between two consecutive QK atoms. -/
def qkInterleaveGap : List (Nat × TlaInstr) :=
  fmhaPrefillPc.filter fun q =>
    (qkInterleavePcs.any (fun a => a < q.1)) &&
      (qkInterleavePcs.any (fun a => q.1 < a)) &&
        !(qkInterleavePcs.contains q.1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem qkInterleaveGap_length : qkInterleaveGap.length = 136 := by
  decide

/-- Every interleaved write overlapping the Q/K data window `r14..r37`,
as `(pc, base, width)`. -/
def qkInterleaveWrites : List (Nat × Nat × Nat) :=
  qkInterleaveGap.filterMap fun q =>
    match q.2.writeWindow? with
    | some (b, n) => if b < 38 && 14 < b + n then some (q.1, b, n) else none
    | none => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The recorded Q/K data-window writes between QK atoms. -/
theorem qkInterleaveWrites_eq :
    qkInterleaveWrites =
      [(1010, 22, 4), (1012, 14, 4), (1018, 14, 4), (1023, 18, 4),
       (1024, 10, 8), (1026, 30, 8), (1027, 22, 8), (1029, 18, 1),
       (1034, 10, 8), (1036, 18, 4), (1042, 14, 4), (1060, 14, 4),
       (1065, 30, 8), (1070, 10, 8), (1072, 18, 1), (1078, 22, 8),
       (1082, 10, 8), (1084, 18, 4), (1090, 14, 4), (1108, 14, 4),
       (1113, 30, 8), (1118, 10, 8), (1120, 18, 1), (1126, 22, 8),
       (1130, 10, 8), (1136, 14, 4), (1152, 14, 4)] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The QK accumulators are DPAS-only: no interleaved write touches
`r38..r73`. -/
theorem qkInterleave_noAccWrites :
    (qkInterleaveGap.all (fun q => !q.2.hitsWindow 38 74)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The high operand windows `r202..r249` are stable between QK atoms. -/
theorem qkInterleave_hiStable :
    (qkInterleaveGap.all (fun q => !q.2.hitsWindow 200 250)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every interleaved instruction is one of the decoded forms. -/
theorem qkInterleave_forms :
    (qkInterleaveGap.all (fun q =>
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
