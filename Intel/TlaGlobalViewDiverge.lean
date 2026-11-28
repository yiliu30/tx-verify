-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaGlobalViewFlat

@[expose] public section

/-!
# The 16-lane views diverge

For windows of at most eight lanes the flat and global writers coincide
(stage 318). For sixteen lanes they cannot: writing lane 8 of a window at
base 0 places the value at flat address `(0, 8)` but at global address
`(1, 0)`. The explicit counterexample below is why the flat ALU/math model
needs a global rewrite rather than a post-processing bridge.
-/

namespace IntelGpu

/-- A 16-lane flat write is not the global write. -/
theorem flatWrite_ne_gWrite_16 :
    flatWrite (fun _ _ => 0) 0 16 (fun lane => if lane = 8 then 1 else 0) ≠
      gWrite (fun _ _ => 0) 0 16 (fun lane => if lane = 8 then 1 else 0) := by
  intro h
  have hh := congrFun (congrFun h 1) 0
  simp [flatWrite, gWrite] at hh

end IntelGpu
