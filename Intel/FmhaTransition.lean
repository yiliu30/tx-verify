-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaQkInterleave
public import Intel.TlaPRepack

@[expose] public section

/-!
# The QK-to-PV transition

The 293 instructions between the last QK atom and the first PV atom build
the P window: the masked-score selects, exponent offsets, the
exponentials, the half-up adds and the sixteen repack word moves. The write census pins every write into
`r14..r29`, the final value of every P register is the result of a
recorded repack move, and no instruction from the first PV atom through
the last PV atom writes the window at all. Together with the PV
interleaving census this fixes the PV A operands for the whole phase.
-/

namespace IntelGpu

/-- The last QK atom's program counter. -/
def transitionStart : Nat := qkInterleavePcs.getLast?.getD 0

/-- The first PV atom's program counter. -/
def transitionEnd : Nat := pvInterleavePcs.head?.getD 0

/-- The last PV atom's program counter. -/
def pvLastPc : Nat := pvInterleavePcs.getLast?.getD 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem transitionStart_eq : transitionStart = 1162 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem transitionEnd_eq : transitionEnd = 1456 := by
  decide

/-- The instructions strictly between the last QK atom and the first PV
atom. -/
def transitionGap : List (Nat × TlaInstr) :=
  fmhaPrefillPc.filter fun q => transitionStart < q.1 && q.1 < transitionEnd

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem transitionGap_length : transitionGap.length = 293 := by
  decide

/-- Every transition write overlapping the P window `r14..r29`, as
`(pc, base, width)`. -/
def transitionWrites : List (Nat × Nat × Nat) :=
  transitionGap.filterMap fun q =>
    match q.2.writeWindow? with
    | some (b, n) => if b < 30 && 14 < b + n then some (q.1, b, n) else none
    | none => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The recorded P-window writes of the transition. -/
theorem transitionWrites_eq :
    transitionWrites =
      [(1204, 26, 2), (1205, 27, 2), (1206, 28, 2), (1207, 29, 2),
       (1227, 13, 2), (1232, 14, 2), (1237, 15, 2), (1242, 16, 2),
       (1245, 17, 2), (1248, 18, 2), (1251, 19, 2), (1254, 20, 2),
       (1257, 21, 2), (1260, 22, 2), (1263, 23, 2), (1269, 22, 2),
       (1276, 14, 2), (1277, 17, 2), (1278, 22, 2), (1279, 28, 2),
       (1281, 26, 2), (1282, 18, 2), (1283, 29, 2), (1284, 24, 2),
       (1287, 20, 2), (1288, 16, 2), (1293, 13, 2), (1299, 21, 2),
       (1300, 27, 2), (1301, 19, 2), (1309, 14, 2), (1310, 17, 2),
       (1311, 25, 2), (1312, 16, 2), (1315, 23, 2), (1316, 18, 2),
       (1317, 15, 2), (1318, 29, 2), (1320, 21, 2), (1325, 26, 2),
       (1329, 28, 2), (1330, 13, 2), (1332, 27, 2), (1336, 25, 2),
       (1338, 24, 2), (1346, 20, 2), (1348, 19, 2), (1350, 21, 2),
       (1355, 15, 2), (1356, 16, 2), (1359, 17, 2), (1360, 13, 2),
       (1361, 28, 2), (1364, 24, 2), (1365, 20, 2), (1366, 16, 2),
       (1373, 23, 2), (1374, 22, 2), (1376, 14, 2), (1379, 18, 2),
       (1381, 17, 2), (1389, 21, 2), (1390, 25, 2), (1391, 29, 2),
       (1392, 26, 2), (1393, 27, 2), (1394, 14, 2), (1395, 18, 2),
       (1396, 19, 2), (1397, 22, 2), (1398, 23, 2), (1399, 15, 2)] := by
  decide

/-- The last transition write touching register `r`, if any. -/
def lastWriteOf (r : Nat) : Option Nat :=
  ((transitionWrites.filter (fun t => t.2.1 ≤ r && r < t.2.1 + t.2.2)).getLast?).map
    (fun t => t.1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The final write of every P register. -/
theorem pWindow_lastWrites :
    (List.range 16).map (fun i => lastWriteOf (14 + i)) =
      [some 1394, some 1399, some 1399, some 1381, some 1395, some 1396,
       some 1396, some 1389, some 1397, some 1398, some 1398, some 1390,
       some 1392, some 1393, some 1393, some 1391] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every P register's final transition write is a recorded repack move. -/
theorem pWindow_lastWrites_moves :
    (List.range 16).all (fun i =>
      match lastWriteOf (14 + i) with
      | some pc => prefillPWordMovePcs.contains pc
      | none => false) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- No instruction from the first PV atom through the last PV atom writes
the P window. -/
theorem pvPhase_pWindow_stable :
    (fmhaPrefillPc.filter (fun q => transitionEnd ≤ q.1 && q.1 ≤ pvLastPc)).all
        (fun q => !q.2.hitsWindow 14 30) = true := by
  decide

/-- The decoded forms that can appear between the phases. -/
def transitionFormOk (ins : TlaInstr) : Bool :=
  (parseTlaAluPlain ins).isSome || (parseTlaAluInstr ins).isSome ||
    (parsePWordMove ins).isSome || (parseTlaMovPlain ins).isSome ||
    (parseTlaMovInstr ins).isSome || (parseTlaMath ins).isSome ||
    (parseTlaBlock2dPlain ins).isSome || (parseTlaBlock2dInstr ins).isSome ||
    (selWindow? ins).isSome ||
    (match ins with
     | .label _ => true
     | .plain op _ =>
         listHasPrefix "sync".toList op.toList || op = "cmp" ||
           listHasPrefix "jmpi".toList op.toList
     | .predicated op _ =>
         listHasPrefix "ipmj".toList op.toList.reverse
     | _ => false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every transition instruction is one of the decoded forms. -/
theorem transitionGap_forms :
    (transitionGap.all (fun q => transitionFormOk q.2)) = true := by
  decide

end IntelGpu
