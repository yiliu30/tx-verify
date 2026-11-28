-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackProv

@[expose] public section

/-!
# Coordinates of the non-half-up A words

Stage 303 leaves eight A-window words that come from the PC 1367 load. The
four PV A operands used by the schedule are the disjoint four-register
windows `14..17`, `18..21`, `22..25`, `26..29`. This module maps the eight
positions to `(base, row, dword, half)` coordinates:

* six positions lie inside those four-register windows
  (`prefillA_A4_nonHalfUp`);
* two positions (`r30` words 10/11) lie outside them, in row 4 of an
  eight-row base-26 view.

This is the exact remaining P-dataflow exception set.
-/

namespace IntelGpu

/-- Four-register A window coordinates of word `i` of `r14..r30`:
`(base, row, dword, half)`, if the register is in `r14..r29`. -/
def a4Coord (i : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let r := 14 + i / 16
  let w := i % 16
  if h : r < 30 then
    some (14 + 4 * ((r - 14) / 4), (r - 14) % 4, w / 2, w % 2)
  else none

set_option maxRecDepth 1000000 in
/-- Six of the eight non-half-up positions are inside the A4 windows. -/
theorem prefillA_A4_nonHalfUp :
    ([5, 34, 180, 181, 182, 183].map a4Coord) =
      [some (14, 0, 2, 1), some (14, 2, 1, 0), some (22, 3, 2, 0),
       some (22, 3, 2, 1), some (22, 3, 3, 0), some (22, 3, 3, 1)] := by
  decide

set_option maxRecDepth 1000000 in
/-- The two `r30` positions are outside the A4 windows. -/
theorem prefillA_outside_A4 :
    ([266, 267].map a4Coord) = [none, none] := by
  decide

set_option maxRecDepth 1000000 in
/-- The A4 intersection of the non-half-up set is exactly the six positions. -/
theorem prefillA_A4_filter :
    prefillAOtherPositions.filter (fun i => (a4Coord i).isSome) =
      [5, 34, 180, 181, 182, 183] := by
  decide

end IntelGpu
