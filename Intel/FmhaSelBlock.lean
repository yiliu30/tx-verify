-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaTransition
public import Intel.TlaSel

@[expose] public section

/-!
# The masked-score select block

The transition opens with 63 `sel` instructions that mask the QK^T scores
before the exponent offsets. This module pins their `(pc, dst)` table,
identifies the fifteen that write the P window `r13..r29`, and carries the
per-select value law.
-/

namespace IntelGpu

/-- The parsed select instructions as `(pc, sel)`. -/
def selInstrs : List (Nat × TlaSel) :=
  transitionGap.filterMap fun q =>
    match parseTlaSelInstr q.2 with
    | some s => some (q.1, s)
    | none => none

/-- The select destinations as `(pc, dst)`. -/
def selForms : List (Nat × Nat) :=
  selInstrs.filterMap fun p =>
    match p.2.dst with
    | .r g => some (p.1, g.num)
    | _ => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem selForms_length : selForms.length = 63 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The exact select table. -/
theorem selForms_eq :
    selForms =
      [(1171, 66), (1172, 67), (1173, 68), (1174, 69), (1175, 70),
       (1176, 71), (1177, 72), (1178, 73), (1179, 58), (1180, 59),
       (1181, 60), (1182, 61), (1183, 62), (1184, 63), (1185, 64),
       (1186, 65), (1187, 42), (1188, 43), (1189, 44), (1190, 45),
       (1191, 46), (1192, 47), (1193, 48), (1194, 49), (1195, 50),
       (1196, 51), (1197, 52), (1198, 53), (1199, 54), (1200, 55),
       (1201, 56), (1202, 57), (1204, 26), (1205, 27), (1206, 28),
       (1207, 29), (1210, 30), (1211, 31), (1212, 10), (1215, 32),
       (1216, 33), (1217, 11), (1220, 34), (1221, 35), (1222, 12),
       (1225, 36), (1226, 37), (1227, 13), (1230, 38), (1231, 39),
       (1232, 14), (1235, 40), (1236, 41), (1237, 15), (1242, 16),
       (1245, 17), (1248, 18), (1251, 19), (1254, 20), (1257, 21),
       (1260, 22), (1263, 23), (1268, 4)] := by
  decide

/-- The select entries that write the P window `r13..r29`. -/
def selPWindow : List (Nat × Nat) :=
  selForms.filter fun p => 13 ≤ p.2 && p.2 < 30

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem selPWindow_eq :
    selPWindow =
      [(1204, 26), (1205, 27), (1206, 28), (1207, 29), (1227, 13),
       (1232, 14), (1237, 15), (1242, 16), (1245, 17), (1248, 18),
       (1251, 19), (1254, 20), (1257, 21), (1260, 22), (1263, 23)] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem selPWindow_length : selPWindow.length = 15 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every parsed select is a full `(16|M0)` execution. -/
theorem selInstrs_exec :
    (selInstrs.all fun p => p.2.exec = ⟨16, 0, true⟩) = true := by
  decide

/-- A select to register `d` writes its value on the active lanes. -/
theorem selStep_value (st : TlaState) (s : TlaSel) (d : Nat)
    (hd : s.dst = .r ⟨d, 0, 0, 1, 1, 1⟩) (k : Nat)
    (hnoMask : s.exec.noMask = true) (hsize : k < s.exec.size) :
    (TlaSel.step st s).regs d k = s.value st k := by
  unfold TlaSel.step
  rw [hd]
  simp [writeTlaMasked, Exec.laneActive, hnoMask, hsize]

/-- The value law at a parsed select entry. -/
theorem selForms_value (st : TlaState) (e : Nat × TlaSel) (he : e ∈ selInstrs)
    (d : Nat) (hd : e.2.dst = .r ⟨d, 0, 0, 1, 1, 1⟩) (k : Nat) (hk : k < 16) :
    (TlaSel.step st e.2).regs d k = e.2.value st k := by
  have h16 : e.2.exec = ⟨16, 0, true⟩ :=
    of_decide_eq_true ((List.all_eq_true.mp selInstrs_exec) e he)
  refine selStep_value st e.2 d hd k ?_ ?_
  · rw [h16]
  · rw [h16]; exact hk

end IntelGpu
