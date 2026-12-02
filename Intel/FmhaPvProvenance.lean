-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaTransition

@[expose] public section

/-!
# The P window's source provenance

The 272 words of `prefillPvATrace` come from 26 source registers. Every one
of them is written inside the QK-to-PV transition, and the last such write
is recorded: the exponent block, the offset mads, the address moves, the
repack moves and the `r30:16` scratch tile load. No P input word is stale.
-/

namespace IntelGpu

/-- The repack source registers. -/
def pvSourceRegs : List Nat :=
  (List.range 45).filter fun r => prefillPvATrace.any (fun g => g / 16 = r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem pvSourceRegs_eq :
    pvSourceRegs =
      [7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 23, 31, 32, 33, 34, 35,
       36, 37, 38, 39, 40, 41, 42, 43] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem pvSourceRegs_length : pvSourceRegs.length = 26 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every trace word's register is one of the source registers. -/
theorem pvSourceRegs_trace :
    prefillPvATrace.all (fun g => pvSourceRegs.contains (g / 16)) = true := by
  decide

/-- Does any transition write touch register `r`? -/
def transitionCovers (r : Nat) : Bool :=
  transitionGap.any fun q =>
    match q.2.writeWindow? with
    | some (b, n) => b ≤ r && r < b + n
    | none => false

/-- The last transition write touching register `r`, if any. -/
def lastTransitionWriteOf (r : Nat) : Option Nat :=
  ((transitionGap.filter fun q =>
      match q.2.writeWindow? with
      | some (b, n) => b ≤ r && r < b + n
      | none => false).getLast?).map (fun q => q.1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every P source register is written inside the transition. -/
theorem pvSource_covered : pvSourceRegs.all transitionCovers = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The last transition writer of every P source register. -/
theorem pvSource_lastWriters :
    pvSourceRegs.map lastTransitionWriteOf =
      [some 1412, some 1422, some 1422, some 1426, some 1427, some 1427,
       some 1417, some 1394, some 1399, some 1396, some 1396, some 1389,
       some 1398, some 1402, some 1402, some 1402, some 1402, some 1402,
       some 1402, some 1402, some 1402, some 1402, some 1402, some 1402,
       some 1402, some 1402] := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The high source registers `r31..r43` are last written by the `r30:16`
scratch tile load. -/
theorem pvSource_highTile :
    (pvSourceRegs.filter (fun r => 30 ≤ r)).all
        (fun r => lastTransitionWriteOf r = some 1402) = true := by
  decide

end IntelGpu
