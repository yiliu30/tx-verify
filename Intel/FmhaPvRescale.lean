-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaTransition

@[expose] public section

/-!
# The PV rescale table

Between PV atoms the kernel scales the accumulator registers `r106..r201`
in place, once each, by a broadcast scalar from `r7`: register `r` is
multiplied by `r7.((r + 6) % 16)`. The 96 rescale muls form the exact
table of the interleaved PV schedule and are the input to a
scaled-accumulation law.
-/

namespace IntelGpu

/-- The plain multiply forms of the PV phase. -/
def pvMulForms : List (Nat × TlaAlu) :=
  (fmhaPrefillPc.filter fun q => transitionEnd ≤ q.1 && q.1 ≤ pvLastPc).filterMap
    fun q =>
      match parseTlaAluPlain q.2 with
      | some a => if a.op = .mul then some (q.1, a) else none
      | none => none

/-- The in-place `r7` rescale muls as `(pc, dst, scale element)`. -/
def pvRescaleMuls : List (Nat × Nat × Nat) :=
  pvMulForms.filterMap fun t =>
    match t.2.dst with
    | .r g =>
        match t.2.src1, t.2.src2 with
        | .reg g1, .reg g2 =>
            if g1.num = g.num && g2.num = 7 then some (t.1, g.num, g2.col)
            else none
        | _, _ => none
    | _ => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem pvMulForms_length : pvMulForms.length = 96 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem pvRescaleMuls_length : pvRescaleMuls.length = 96 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The exact rescale table. -/
theorem pvRescaleMuls_eq :
    pvRescaleMuls =
      [       (1461, 137, 15), (1462, 136, 14), (1463, 135, 13), (1464, 134, 12),
       (1465, 133, 11), (1466, 132, 10), (1472, 131, 9), (1473, 130, 8),
       (1474, 129, 7), (1475, 128, 6), (1476, 127, 5), (1477, 126, 4),
       (1478, 125, 3), (1479, 124, 2), (1480, 123, 1), (1481, 122, 0),
       (1482, 121, 15), (1484, 120, 14), (1485, 119, 13), (1487, 118, 12),
       (1488, 117, 11), (1492, 116, 10), (1493, 115, 9), (1494, 114, 8),
       (1495, 113, 7), (1496, 112, 6), (1497, 111, 5), (1498, 110, 4),
       (1499, 109, 3), (1500, 108, 2), (1501, 107, 1), (1502, 106, 0),
       (1503, 169, 15), (1504, 168, 14), (1505, 167, 13), (1506, 166, 12),
       (1507, 165, 11), (1508, 164, 10), (1509, 163, 9), (1510, 162, 8),
       (1511, 161, 7), (1512, 160, 6), (1513, 159, 5), (1514, 158, 4),
       (1515, 157, 3), (1516, 156, 2), (1517, 155, 1), (1518, 154, 0),
       (1519, 153, 15), (1520, 152, 14), (1521, 151, 13), (1522, 150, 12),
       (1523, 149, 11), (1524, 148, 10), (1525, 147, 9), (1526, 146, 8),
       (1527, 145, 7), (1528, 144, 6), (1529, 143, 5), (1530, 142, 4),
       (1531, 141, 3), (1532, 140, 2), (1533, 139, 1), (1534, 138, 0),
       (1535, 201, 15), (1536, 200, 14), (1537, 199, 13), (1538, 198, 12),
       (1539, 197, 11), (1540, 196, 10), (1541, 195, 9), (1546, 194, 8),
       (1550, 193, 7), (1551, 192, 6), (1554, 191, 5), (1555, 190, 4),
       (1559, 189, 3), (1560, 188, 2), (1561, 187, 1), (1562, 186, 0),
       (1563, 185, 15), (1564, 184, 14), (1565, 183, 13), (1566, 182, 12),
       (1567, 181, 11), (1568, 180, 10), (1569, 179, 9), (1570, 178, 8),
       (1571, 177, 7), (1572, 176, 6), (1573, 175, 5), (1574, 174, 4),
       (1575, 173, 3), (1576, 172, 2), (1577, 171, 1), (1578, 170, 0)] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every rescale targets `r106..r201`. -/
theorem pvRescaleMuls_range :
    (pvRescaleMuls.all fun t => 106 ≤ t.2.1 && t.2.1 ≤ 201) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Each register is rescaled exactly once. -/
theorem pvRescaleMuls_nodup :
    (pvRescaleMuls.map fun t => t.2.1).Nodup = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Register `r` is scaled by `r7.((r + 6) % 16)`. -/
theorem pvRescaleMuls_elem :
    (pvRescaleMuls.all fun t => t.2.2 = (t.2.1 + 6) % 16) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every PV multiply is one of the rescales. -/
theorem pvRescale_all : pvMulForms.length = pvRescaleMuls.length := by
  decide

end IntelGpu
