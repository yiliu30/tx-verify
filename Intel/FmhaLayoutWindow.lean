-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLayout
public import Intel.Fp32MulResult

@[expose] public section

/-!
# The split convention on the epilogue window

The epilogue normalization runs eight `(16|M0)` muls on consecutive
destinations `r218..r225` with sources `r74..r81` and per-row scales
`r7.0..r7.7`. In the hardware (split) convention each mul writes the two
registers `d` and `d + 1`, so the high half of each mul is overwritten by
the next one and the stored tile `r218:8` is exactly the low halves: GRF
`r(218+j)` is the source row `r(74+j)` times `r7.j` on elements `0..7`.

This module defines the split mul, proves the frame laws, and proves the
stored-tile law for the first window.
-/

namespace IntelGpu

/-- A split-convention 16-lane mul: lanes `0..7` in `d`, `8..15` in
`d + 1`, scaled by the broadcast `r7.j`. -/
def splitMul (rf : RegFile) (d s j : Nat) : RegFile :=
  fun r e =>
    if d ≤ r ∧ r < d + 2 ∧ e < 8 then
      fp32Mul (rf (s + (r - d)) e) (rf 7 j)
    else rf r e

theorem splitMul_low (rf : RegFile) (d s j e : Nat) (he : e < 8) :
    splitMul rf d s j d e = fp32Mul (rf s e) (rf 7 j) := by
  unfold splitMul
  rw [ite_eq_left]
  · simp
  · omega

theorem splitMul_high (rf : RegFile) (d s j e : Nat) (he : e < 8) :
    splitMul rf d s j (d + 1) e = fp32Mul (rf (s + 1) e) (rf 7 j) := by
  unfold splitMul
  rw [ite_eq_left]
  · simp
  · omega

theorem splitMul_frame (rf : RegFile) (d s j r e : Nat)
    (h : r < d ∨ d + 2 ≤ r) : splitMul rf d s j r e = rf r e := by
  unfold splitMul
  rw [ite_eq_right]
  intro hc
  omega

/-- Run a list of split muls in order. -/
def runSplitMuls (rf : RegFile) : List (Nat × Nat × Nat) → RegFile
  | [] => rf
  | m :: rest => runSplitMuls (splitMul rf m.1 m.2.1 m.2.2) rest

theorem runSplitMuls_frame (rf : RegFile) (ops : List (Nat × Nat × Nat))
    (r e : Nat) (h : ∀ t ∈ ops, r < t.1 ∨ t.1 + 2 ≤ r) :
    runSplitMuls rf ops r e = rf r e := by
  induction ops generalizing rf with
  | nil => rfl
  | cons m rest ih =>
      simp only [runSplitMuls]
      rw [ih]
      · exact splitMul_frame rf m.1 m.2.1 m.2.2 r e (h m (by simp))
      · intro t ht
        exact h t (List.mem_cons_of_mem m ht)

/-- The eight muls of the first window: rows `r218..r225` from
`r74..r81`, scaled by `r7.0..r7.7`. -/
def windowMulOps : List (Nat × Nat × Nat) :=
  [(218, 74, 0), (219, 75, 1), (220, 76, 2), (221, 77, 3),
   (222, 78, 4), (223, 79, 5), (224, 80, 6), (225, 81, 7)]

set_option maxHeartbeats 4000000 in
theorem window_0 (rf : RegFile) (e : Nat) (he : e < 8) :
    runSplitMuls rf windowMulOps 218 e = fp32Mul (rf 74 e) (rf 7 0) := by
  simp [runSplitMuls, windowMulOps, splitMul, he]

set_option maxHeartbeats 4000000 in
theorem window_1 (rf : RegFile) (e : Nat) (he : e < 8) :
    runSplitMuls rf windowMulOps 219 e = fp32Mul (rf 75 e) (rf 7 1) := by
  simp [runSplitMuls, windowMulOps, splitMul, he]

set_option maxHeartbeats 4000000 in
theorem window_2 (rf : RegFile) (e : Nat) (he : e < 8) :
    runSplitMuls rf windowMulOps 220 e = fp32Mul (rf 76 e) (rf 7 2) := by
  simp [runSplitMuls, windowMulOps, splitMul, he]

set_option maxHeartbeats 4000000 in
theorem window_3 (rf : RegFile) (e : Nat) (he : e < 8) :
    runSplitMuls rf windowMulOps 221 e = fp32Mul (rf 77 e) (rf 7 3) := by
  simp [runSplitMuls, windowMulOps, splitMul, he]

set_option maxHeartbeats 4000000 in
theorem window_4 (rf : RegFile) (e : Nat) (he : e < 8) :
    runSplitMuls rf windowMulOps 222 e = fp32Mul (rf 78 e) (rf 7 4) := by
  simp [runSplitMuls, windowMulOps, splitMul, he]

set_option maxHeartbeats 4000000 in
theorem window_5 (rf : RegFile) (e : Nat) (he : e < 8) :
    runSplitMuls rf windowMulOps 223 e = fp32Mul (rf 79 e) (rf 7 5) := by
  simp [runSplitMuls, windowMulOps, splitMul, he]

set_option maxHeartbeats 4000000 in
theorem window_6 (rf : RegFile) (e : Nat) (he : e < 8) :
    runSplitMuls rf windowMulOps 224 e = fp32Mul (rf 80 e) (rf 7 6) := by
  simp [runSplitMuls, windowMulOps, splitMul, he]

set_option maxHeartbeats 4000000 in
theorem window_7 (rf : RegFile) (e : Nat) (he : e < 8) :
    runSplitMuls rf windowMulOps 225 e = fp32Mul (rf 81 e) (rf 7 7) := by
  simp [runSplitMuls, windowMulOps, splitMul, he]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The stored tile of the first window: eight GRFs, each the scaled
source row on elements `0..7`. -/
theorem firstWindow_split (rf : RegFile) (e : Nat) (he : e < 8) :
    runSplitMuls rf windowMulOps 218 e = fp32Mul (rf 74 e) (rf 7 0) ∧
      runSplitMuls rf windowMulOps 219 e = fp32Mul (rf 75 e) (rf 7 1) ∧
      runSplitMuls rf windowMulOps 220 e = fp32Mul (rf 76 e) (rf 7 2) ∧
      runSplitMuls rf windowMulOps 221 e = fp32Mul (rf 77 e) (rf 7 3) ∧
      runSplitMuls rf windowMulOps 222 e = fp32Mul (rf 78 e) (rf 7 4) ∧
      runSplitMuls rf windowMulOps 223 e = fp32Mul (rf 79 e) (rf 7 5) ∧
      runSplitMuls rf windowMulOps 224 e = fp32Mul (rf 80 e) (rf 7 6) ∧
      runSplitMuls rf windowMulOps 225 e = fp32Mul (rf 81 e) (rf 7 7) :=
  ⟨window_0 rf e he, window_1 rf e he, window_2 rf e he, window_3 rf e he,
   window_4 rf e he, window_5 rf e he, window_6 rf e he, window_7 rf e he⟩

end IntelGpu
