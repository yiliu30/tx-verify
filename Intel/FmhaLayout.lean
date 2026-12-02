-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaTransition
public import Intel.TlaPExpChain

@[expose] public section

/-!
# Window views of the 16 lanes

The stack uses two encodings of a 16-lane vector. The split encoding of
`pExpStep`/`pAddStep` places lane `k` at register `d + k / 8`, element
`k % 8`; the flat encoding of the epilogue muls (`writeTlaMasked`) places
lane `k` in element `k` of register `d`. This module defines the window
view `flatLane` and proves the split step laws and frames through it, so
the relationship between the two encodings is explicit.

The encodings are not interchangeable by a register-file relabelling: a
flat 16-lane write to `d` leaves `d + 1` untouched, while a split write
touches both `d` and `d + 1`. Reconciling them for the P pipeline is
recorded as an open item (see the repository issue on layout).
-/

namespace IntelGpu

/-- The window view of lane `k` at base `d` in the split encoding. -/
def flatLane (rf : RegFile) (d k : Nat) : Word := rf (d + k / 8) (k % 8)

theorem pExpStep_flatLane (model : MufuModel) (rf : RegFile) (d s k : Nat)
    (hk : k < 16) :
    flatLane (pExpStep model rf d s) d k = model.expFun (flatLane rf s k) := by
  unfold flatLane pExpStep
  have hcond : d ≤ d + k / 8 ∧ d + k / 8 < d + 2 ∧ k % 8 < 8 := by omega
  rw [ite_eq_left hcond]
  simp only []
  have hlen : (d + k / 8 - d) * 8 + k % 8 = k := by
    rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.div_add_mod]
  rw [hlen]

theorem pAddStep_flatLane (rf : RegFile) (d s k : Nat) (hk : k < 16) :
    flatLane (pAddStep rf d s) d k = flatLane rf s k + 0x8000 := by
  unfold flatLane pAddStep
  have hcond : d ≤ d + k / 8 ∧ d + k / 8 < d + 2 ∧ k % 8 < 8 := by omega
  rw [ite_eq_left hcond]
  simp only []
  have hlen : (d + k / 8 - d) * 8 + k % 8 = k := by
    rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.div_add_mod]
  rw [hlen]

/-- The exp step writes only the two-register window `d..d+1`. -/
theorem pExpStep_frame (model : MufuModel) (rf : RegFile) (d s r e : Nat)
    (h : r < d ∨ d + 2 ≤ r) : pExpStep model rf d s r e = rf r e := by
  unfold pExpStep
  rw [ite_eq_right]
  intro hc
  omega

/-- The add step writes only the two-register window `d..d+1`. -/
theorem pAddStep_frame (rf : RegFile) (d s r e : Nat)
    (h : r < d ∨ d + 2 ≤ r) : pAddStep rf d s r e = rf r e := by
  unfold pAddStep
  rw [ite_eq_right]
  intro hc
  omega

end IntelGpu
