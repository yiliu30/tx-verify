-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaTransition
public import Intel.FmhaHalfUpAdd

@[expose] public section

/-!
# The half-up add block

The transition contains 32 `rD = rS + 0x8000` half-up adds. This module
pins their `(pc, dst, src)` table, shows the destinations are distinct,
records the dataflow edges among the adds (including the in-place ones),
and carries the machine step law, the lane value and the half-up rounding
law at every parsed entry.
-/

namespace IntelGpu

/-- The destination and source of a half-up add, if the form matches. -/
def halfUpAdd? (ins : TlaInstr) : Option (Nat × Nat) :=
  match parseTlaAluInstr ins with
  | some a =>
      match a.op, a.dst, a.src1, a.src2 with
      | .add, .r g, .reg g1, .imm v .w16 =>
          if v = (0x8000 : Int) && a.exec.size = 16 then some (g.num, g1.num)
          else none
      | _, _, _, _ => none
  | none => none

/-- The half-up adds of the transition as `(pc, dst, src)`. -/
def halfUpForms : List (Nat × Nat × Nat) :=
  transitionGap.filterMap fun q =>
    match halfUpAdd? q.2 with
    | some (d, s) => some (q.1, d, s)
    | none => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem halfUpForms_length : halfUpForms.length = 32 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The exact half-up add table. -/
theorem halfUpForms_eq :
    halfUpForms =
      [(1336, 25, 38), (1338, 24, 47), (1339, 41, 39), (1341, 38, 37),
       (1344, 39, 34), (1345, 37, 21), (1346, 20, 46), (1348, 19, 31),
       (1349, 34, 33), (1350, 21, 18), (1352, 31, 12), (1353, 33, 17),
       (1355, 15, 13), (1356, 16, 16), (1358, 12, 28), (1359, 17, 14),
       (1360, 13, 10), (1362, 11, 8), (1363, 10, 27), (1370, 8, 26),
       (1373, 23, 35), (1374, 22, 22), (1376, 14, 44), (1378, 7, 7),
       (1379, 18, 45), (1380, 43, 40), (1382, 35, 30), (1383, 42, 42),
       (1384, 32, 32), (1386, 36, 36), (1387, 40, 48), (1388, 30, 29)] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The half-up destinations are distinct. -/
theorem halfUpForms_nodup :
    (halfUpForms.map (fun t => t.2.1)).Nodup = true := by
  decide

/-- The dataflow edges among the half-up adds: `(reader, writer)` pairs. -/
def halfUpEdges : List (Nat × Nat) :=
  halfUpForms.flatMap fun e =>
    (halfUpForms.filter (fun e' => e'.2.1 = e.2.2)).map (fun e' => (e.1, e'.1))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The exact add-to-add dataflow edges. -/
theorem halfUpEdges_eq :
    halfUpEdges =
      [(1336, 1341), (1339, 1344), (1341, 1345), (1344, 1349),
       (1345, 1350), (1348, 1352), (1349, 1353), (1350, 1379),
       (1352, 1358), (1353, 1359), (1355, 1360), (1356, 1356),
       (1359, 1376), (1360, 1363), (1362, 1370), (1373, 1382),
       (1374, 1374), (1378, 1378), (1380, 1387), (1382, 1388),
       (1383, 1383), (1384, 1384), (1386, 1386)] := by
  decide

/-- Every active lane of a parsed half-up add is `src + 0x8000`. -/
theorem halfUpForms_value (st : TlaState) (e : Nat × Nat × Nat)
    (_he : e ∈ halfUpForms) (lane : Nat) (hl : lane < 16) :
    (tlaAluStateStep? st (add8000Instr e.2.1 e.2.2)).map
        (fun s' => s'.regs e.2.1 lane) =
      some (st.regs e.2.2 lane + 0x8000) :=
  add8000_step_value st e.2.1 e.2.2 lane hl

/-- The high half of a parsed half-up add is the half-up BF16 rounding. -/
theorem halfUpForms_high (st : TlaState) (e : Nat × Nat × Nat)
    (_he : e ∈ halfUpForms) (lane : Nat) (hl : lane < 16) :
    (tlaAluStateStep? st (add8000Instr e.2.1 e.2.2)).map
        (fun s' => (((s'.regs e.2.1 lane : Word) >>> 16)).truncate 16) =
      some (bf16RoundHalfUp (st.regs e.2.2 lane)) :=
  add8000_high_eq st e.2.1 e.2.2 lane hl

end IntelGpu
