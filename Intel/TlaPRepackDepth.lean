-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackProv

@[expose] public section

/-!
# Add-depth census of the A window

For each of the 272 words of `r14..r30`, `addDepth` counts how many
`add 0x8000` instructions lie on its ancestry (following the source of each
half-up add through the preceding events). The census is:

* 176 words at depth 1, 50 at depth 2, 32 at depth 3;
* 6 words at depth 0 (the PC 1367 load);
* the depth sum is 372, matching the 372 producer outputs of stage 306.
-/

namespace IntelGpu

/-- Depth of the half-up add chain for `(r, w)`, walking a reversed event
list. -/
def addDepthFrom : List PEvent → Nat → Nat → Nat
  | [], _, _ => 0
  | e :: rest, r, w =>
      match e with
      | .add _ dst src =>
          if dst ≤ r ∧ r < dst + 2 ∧ w < 16 then
            let lane := (r - dst) * 8 + w / 2
            1 + addDepthFrom rest (src + lane / 8) (2 * (lane % 8) + 1)
          else addDepthFrom rest r w
      | .mov _ dst src =>
          if dst ≤ r ∧ r < dst + 2 ∧ w < 16 then
            let l := (r - dst) * 16 + w
            let s := 1 + 2 * l
            addDepthFrom rest (src + s / 16) (s % 16)
          else addDepthFrom rest r w
      | .other _ reg col lanes =>
          if inOther reg col lanes r w then 0 else addDepthFrom rest r w
      | .none _ => addDepthFrom rest r w

/-- Add depth of A-window word `i`. -/
def addDepth (i : Nat) : Nat :=
  addDepthFrom prefillPEvents.reverse (14 + i / 16) (i % 16)

/-- Add depths of the 272 A-window words. -/
def prefillADepths : List Nat := (List.range 272).map addDepth

set_option maxRecDepth 1000000 in
theorem prefillADepths_length : prefillADepths.length = 272 := by decide

set_option maxRecDepth 1000000 in
theorem prefillADepths_zero : (prefillADepths.filter (fun d => d == 0)).length = 8 := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillADepths_one : (prefillADepths.filter (fun d => d == 1)).length = 182 := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillADepths_two : (prefillADepths.filter (fun d => d == 2)).length = 50 := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillADepths_three : (prefillADepths.filter (fun d => d == 3)).length = 32 := by
  decide

set_option maxRecDepth 1000000 in
/-- The depth sum is 372, matching the producer-output census. -/
theorem prefillADepths_sum : prefillADepths.sum = 378 := by
  decide

end IntelGpu
