-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaGlobalView

@[expose] public section

/-!
# Flat vs global views on short windows

The flat model writes lane `i` of a window at `rf base i`; the global view
writes it at `(base + i / 8, i % 8)`. For windows of at most eight lanes the
two coincide. This module proves that agreement and the flat read/frame laws;
sixteen-lane windows are where the views diverge.
-/

namespace IntelGpu

/-- Flat 16-lane-style writer (`lanes ≤ 8` is the bridge case). -/
def flatWrite (rf : RegFile) (base lanes : Nat) (f : Nat → Word) : RegFile :=
  fun r e =>
    if r = base ∧ e < lanes then f e else rf r e

theorem flatWrite_read (rf : RegFile) (base lanes lane : Nat) (f : Nat → Word)
    (hl : lane < lanes) :
    flatWrite rf base lanes f base lane = f lane := by
  unfold flatWrite
  rw [if_pos ⟨rfl, hl⟩]

theorem flatWrite_frame (rf : RegFile) (base lanes r e : Nat) (f : Nat → Word)
    (h : r ≠ base ∨ lanes ≤ e) :
    flatWrite rf base lanes f r e = rf r e := by
  unfold flatWrite
  have hnot : ¬ (r = base ∧ e < lanes) := by omega
  simp [hnot]

/-- For at most eight lanes, the flat writer equals the global writer. -/
theorem flatWrite_eq_gWrite_of_le8 (rf : RegFile) (base lanes : Nat) (f : Nat → Word)
    (h : lanes ≤ 8) :
    flatWrite rf base lanes f = gWrite rf base lanes f := by
  funext r e
  unfold flatWrite gWrite
  by_cases hc : r = base ∧ e < lanes
  · have hg : base ≤ r ∧ e < 8 ∧ (r - base) * 8 + e < lanes := by
      rcases hc with ⟨rfl, he⟩
      simp [he]
      omega
    rw [if_pos hc, if_pos hg]
    congr 1
    omega
  · have hg : ¬ (base ≤ r ∧ e < 8 ∧ (r - base) * 8 + e < lanes) := by
      intro hh
      apply hc
      constructor
      · omega
      · have hlt : (r - base) * 8 + e < 8 := by omega
        have he : e < 8 := by omega
        omega
    rw [if_neg hc, if_neg hg]

/-- For the first eight lanes, the flat read equals the global read. -/
theorem flatRead_eq_gRead_of_lt8 (rf : RegFile) (base lane : Nat) (hl : lane < 8) :
    rf base lane = gRead rf base lane := by
  rw [gRead_first8 rf base lane hl]

end IntelGpu
