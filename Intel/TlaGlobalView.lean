-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpChain2

@[expose] public section

/-!
# A global register-file view

The repack and the global P-steps use `(base + lane / 8, lane % 8)` addresses.
This module provides the generic global reader and 16-lane writer, proves the
read/frame laws, and identifies `pExpStep`/`pAddStep` with the writer. It is
the foundation for eventually bridging the flat ALU/math window view.

* `gRead` reads lane `lane` of the window at `base`;
* `gWrite` writes lanes `0..lanes-1` with a lane function;
* `gWrite_read`/`gWrite_frame` are the access laws;
* `gRead_first8`/`gRead_cross` split a 16-lane window at the register boundary.
-/

namespace IntelGpu

/-- Read lane `lane` of the window at `base` in the global view. -/
def gRead (rf : RegFile) (base lane : Nat) : Word :=
  rf (base + lane / 8) (lane % 8)

/-- Write lanes `0..lanes-1` of the window at `base`. -/
def gWrite (rf : RegFile) (base lanes : Nat) (f : Nat → Word) : RegFile :=
  fun r e =>
    if base ≤ r ∧ e < 8 ∧ (r - base) * 8 + e < lanes then
      f ((r - base) * 8 + e)
    else rf r e

theorem gWrite_read (rf : RegFile) (base lanes lane : Nat) (f : Nat → Word)
    (hl : lane < lanes) (h16 : lane < 16) :
    gWrite rf base lanes f (base + lane / 8) (lane % 8) = f lane := by
  unfold gWrite
  have hcond : base ≤ base + lane / 8 ∧ lane % 8 < 8 ∧
      (base + lane / 8 - base) * 8 + lane % 8 < lanes := by
    have hlen : (base + lane / 8 - base) * 8 + lane % 8 = lane := by
      rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.div_add_mod]
    omega
  rw [if_pos hcond]
  congr 1
  rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.div_add_mod]

theorem gWrite_frame (rf : RegFile) (base lanes r e : Nat) (f : Nat → Word)
    (h : r < base ∨ 8 ≤ e ∨ lanes ≤ (r - base) * 8 + e) :
    gWrite rf base lanes f r e = rf r e := by
  unfold gWrite
  have hnot : ¬ (base ≤ r ∧ e < 8 ∧ (r - base) * 8 + e < lanes) := by omega
  simp [hnot]

theorem gRead_first8 (rf : RegFile) (base lane : Nat) (hl : lane < 8) :
    gRead rf base lane = rf base lane := by
  unfold gRead
  rw [show lane / 8 = 0 by omega, show lane % 8 = lane by omega]
  rfl

theorem gRead_cross (rf : RegFile) (base lane : Nat) (h8 : 8 ≤ lane) (h16 : lane < 16) :
    gRead rf base lane = rf (base + 1) (lane - 8) := by
  unfold gRead
  rw [show lane / 8 = 1 by omega, show lane % 8 = lane - 8 by omega]

theorem pExpStep_eq_gWrite (model : MufuModel) (rf : RegFile) (dst src : Nat) :
    pExpStep model rf dst src =
      gWrite rf dst 16 (fun lane => model.expFun (gRead rf src lane)) := by
  funext r e
  unfold pExpStep gWrite gRead
  by_cases h : dst ≤ r ∧ r < dst + 2 ∧ e < 8
  · have hc : dst ≤ r ∧ e < 8 ∧ (r - dst) * 8 + e < 16 := by omega
    rw [if_pos h, if_pos hc]
  · have hc : ¬ (dst ≤ r ∧ e < 8 ∧ (r - dst) * 8 + e < 16) := by omega
    rw [if_neg h, if_neg hc]

theorem pAddStep_eq_gWrite (rf : RegFile) (dst src : Nat) :
    pAddStep rf dst src =
      gWrite rf dst 16 (fun lane => gRead rf src lane + 0x8000) := by
  funext r e
  unfold pAddStep gWrite gRead
  by_cases h : dst ≤ r ∧ r < dst + 2 ∧ e < 8
  · have hc : dst ≤ r ∧ e < 8 ∧ (r - dst) * 8 + e < 16 := by omega
    rw [if_pos h, if_pos hc]
  · have hc : ¬ (dst ≤ r ∧ e < 8 ∧ (r - dst) * 8 + e < 16) := by omega
    rw [if_neg h, if_neg hc]

end IntelGpu
