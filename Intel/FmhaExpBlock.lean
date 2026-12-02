-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaTransition
public import Intel.TlaPExpChain

@[expose] public section

/-!
# The exp block's operand index

The transition contains all 33 exponentials of the kernel. This module
pins their `(pc, dst, src)` table, identifies the eleven that write the P
window `r13..r29`, and instantiates the exp value law at the parsed
entries.
-/

namespace IntelGpu

/-- The register number of a source, when it is a plain register. -/
def expSrcNum (s : TlaSrc) : Option Nat :=
  match s with
  | .reg g => some g.num
  | _ => none

/-- The parsed exp instructions as `(pc, dst, src)`. -/
def expForms : List (Nat × Nat × Nat) :=
  transitionGap.filterMap fun q =>
    match parseTlaMath q.2 with
    | some m =>
        if m.op = .exp then
          match expSrcNum m.src with
          | some s => some (q.1, m.dst.num, s)
          | none => none
        else none
    | none => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem expForms_length : expForms.length = 33 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The exact exp table. -/
theorem expForms_eq :
    expForms =
      [(1272, 39, 22), (1278, 22, 35), (1280, 42, 33), (1285, 40, 30),
       (1290, 35, 34), (1292, 33, 32), (1294, 38, 14), (1296, 46, 17),
       (1298, 30, 28), (1302, 47, 18), (1303, 34, 29), (1305, 32, 24),
       (1307, 48, 26), (1308, 45, 10), (1309, 14, 12), (1310, 17, 20),
       (1312, 16, 16), (1314, 37, 31), (1316, 18, 13), (1318, 29, 41),
       (1320, 21, 21), (1321, 10, 19), (1322, 12, 27), (1323, 44, 8),
       (1325, 26, 43), (1326, 31, 58), (1327, 36, 25), (1329, 28, 23),
       (1330, 13, 49), (1332, 27, 15), (1334, 8, 11), (1375, 7, 7),
       (1412, 7, 7)] := by
  decide

/-- The exp entries that write the P window `r13..r29`. -/
def expPWindow : List (Nat × Nat × Nat) :=
  expForms.filter fun t => 13 ≤ t.2.1 && t.2.1 < 30

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem expPWindow_eq :
    expPWindow =
      [(1278, 22, 35), (1309, 14, 12), (1310, 17, 20), (1312, 16, 16),
       (1316, 18, 13), (1318, 29, 41), (1320, 21, 21), (1325, 26, 43),
       (1329, 28, 23), (1330, 13, 49), (1332, 27, 15)] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem expPWindow_length : expPWindow.length = 11 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The exp destinations, with the repeated late `r7` entry. -/
theorem expForms_dsts :
    expForms.map (fun t => t.2.1) =
      [39, 22, 42, 40, 35, 33, 38, 46, 30, 47, 34, 32, 48, 45, 14, 17, 16,
       37, 18, 29, 21, 10, 12, 44, 26, 31, 36, 28, 13, 27, 8, 7, 7] := by
  decide

/-- The exp value law at a parsed entry. -/
theorem expForms_value (model : MufuModel) (rf : RegFile)
    (e : Nat × Nat × Nat) (_he : e ∈ expForms) (l : Nat) (hl : l < 16) :
    pExpStep model rf e.2.1 e.2.2 (e.2.1 + l / 8) (l % 8) =
      model.expFun (rf (e.2.2 + l / 8) (l % 8)) :=
  pExpStep_value model rf e.2.1 e.2.2 l hl

end IntelGpu
