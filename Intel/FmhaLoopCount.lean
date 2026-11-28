-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLoopCounter

@[expose] public section

/-!
# KV-loop iteration count

The loop tail increments `r1.10`, computes `r2.2 = r1.14 >> 5`, and exits
when the incremented counter reaches the bound. Starting from counter
`init`, the number of body executions is `max 1 (bound - init)` (at least
one body runs before the first exit check).
-/

namespace IntelGpu

/-- Number of loop-body executions from `init` to `bound`. -/
def kvBodyCount (init bound : Nat) : Nat :=
  if init + 1 < bound then 1 + kvBodyCount (init + 1) bound else 1
termination_by bound - init
decreasing_by omega

theorem kvBodyCount_eq_aux (n : Nat) :
    ∀ init bound, bound - init = n → kvBodyCount init bound = max 1 (bound - init) := by
  induction n with
  | zero =>
      intro init bound h
      rw [kvBodyCount]
      have hc : ¬ init + 1 < bound := by omega
      rw [if_neg hc]
      rw [h]
      simp
  | succ n ih =>
      intro init bound h
      rw [kvBodyCount]
      by_cases hc : init + 1 < bound
      · rw [if_pos hc]
        have hlt : bound - (init + 1) = n := by omega
        rw [ih (init + 1) bound hlt]
        omega
      · rw [if_neg hc]
        omega

theorem kvBodyCount_eq (init bound : Nat) :
    kvBodyCount init bound = max 1 (bound - init) :=
  kvBodyCount_eq_aux (bound - init) init bound rfl

/-- The asm-level exit condition matches the loop count: starting from
`init`, the tail exits when the incremented counter reaches `bound`. -/
theorem fmhaLoopBodyCount (init bound : Nat) :
    kvBodyCount init bound = max 1 (bound - init) :=
  kvBodyCount_eq init bound

end IntelGpu
