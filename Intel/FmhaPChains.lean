-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPChain
public import Intel.TlaPRepack

@[expose] public section

/-!
# The recorded P chains

Every one of the sixteen repack word moves is fed by a recorded
`exp -> add 0x8000` chain. This module pins the move table and the
sixteen `(expPc, addPc, movePc, moveDst)` chains, proves their program
order and shows that the chain move destinations are exactly the P window
`r14..r29`.
-/

namespace IntelGpu

/-- The sixteen repack word moves as `(pc, dst, src)`. -/
def moveForms : List (Nat × Nat × Nat) :=
  (prefillPWordMoveList.zip prefillPWordMovePcs).map fun (m, pc) =>
    (pc, m.dst, m.src)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem moveForms_length : moveForms.length = 16 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The exact move table. -/
theorem moveForms_eq :
    moveForms =
      [(1361, 28, 24), (1364, 24, 20), (1365, 20, 16), (1366, 16, 10),
       (1381, 17, 7), (1389, 21, 14), (1390, 25, 18), (1391, 29, 22),
       (1392, 26, 42), (1393, 27, 40), (1394, 14, 30), (1395, 18, 34),
       (1396, 19, 32), (1397, 22, 38), (1398, 23, 36), (1399, 15, 12)] := by
  decide

/-- The recorded `exp -> add -> move` chains as
`(expPc, addPc, movePc, moveDst)`. -/
def pChains : List (Nat × Nat × Nat × Nat) :=
  expForms.flatMap fun e =>
    (halfUpForms.filter (fun a => a.2.2 = e.2.1 && e.1 < a.1)).flatMap fun a =>
      (moveForms.filter (fun m => m.2.2 = a.2.1 && a.1 < m.1)).map fun m =>
        (e.1, a.1, m.1, m.2.1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem pChains_length : pChains.length = 16 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The exact chain table. -/
theorem pChains_eq :
    pChains =
      [(1278, 1374, 1391, 29), (1280, 1383, 1392, 26), (1292, 1349, 1395, 18),
       (1296, 1346, 1364, 24), (1302, 1338, 1361, 28), (1305, 1384, 1396, 19),
       (1307, 1387, 1393, 27), (1308, 1379, 1390, 25), (1312, 1356, 1365, 20),
       (1314, 1341, 1397, 22), (1318, 1388, 1394, 14), (1323, 1376, 1389, 21),
       (1327, 1386, 1398, 23), (1329, 1358, 1399, 15), (1332, 1363, 1366, 16),
       (1375, 1378, 1381, 17)] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every chain runs exp, then add, then move in program order. -/
theorem pChains_ordered :
    (pChains.all fun c => c.1 < c.2.1 && c.2.1 < c.2.2.1) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The chain move destinations cover the P window `r14..r29`. -/
theorem pChains_cover :
    (List.range 16).all (fun i =>
      (pChains.map (fun c => c.2.2.2)).contains (14 + i)) = true := by
  decide

end IntelGpu
