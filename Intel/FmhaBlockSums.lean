-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaScaledPv

@[expose] public section

/-!
# Per-block slab structure

Every PV accumulator block is its initial value plus exactly two recorded
slabs; every QK^T block is its initial value plus exactly eight. This
module pins those counts and rewrites the PV phase sum as `init + s1 + s2`
for each block.
-/

namespace IntelGpu

/-- The four QK^T accumulator blocks. -/
def qkBlocks : List Nat := [42, 50, 58, 66]

set_option maxRecDepth 1000000 in
theorem pvBlocks_two_all :
    (pvBlocks.all fun x =>
      (pvDpas.filter (fun d => decide (d.acc0 = x))).length == 2) = true := by
  decide

theorem pvBlocks_two (a : Nat) (ha : a ∈ pvBlocks) :
    (pvDpas.filter (fun d => decide (d.acc0 = a))).length = 2 := by
  have h := (List.all_eq_true.mp pvBlocks_two_all) a ha
  simpa using h

set_option maxRecDepth 1000000 in
theorem qkBlocks_eight_all :
    (qkBlocks.all fun x =>
      (qkDpas.filter (fun d => decide (d.acc0 = x))).length == 8) = true := by
  decide

theorem qkBlocks_eight (a : Nat) (ha : a ∈ qkBlocks) :
    (qkDpas.filter (fun d => decide (d.acc0 = a))).length = 8 := by
  have h := (List.all_eq_true.mp qkBlocks_eight_all) a ha
  simpa using h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Each PV block is its initial value plus exactly two recorded slabs. -/
theorem pvPhase_two_slabs (rf : RegFile) (a : Nat) (ha : a ∈ pvBlocks)
    (m n : Nat) (hm : m < 8) (hn : n < 8) :
    ∃ s1 s2 : Word,
      readTileC (runFmhaDpas rf pvDpas) a m n =
        readTileC rf a m n + (s1 + s2) := by
  rw [pvPhase_sums rf a ha m n hm hn]
  have hlen : ((pvDpas.filter (fun d => decide (d.acc0 = a))).map
      (fun d => fmhaBf16Slab rf d m n)).length = 2 := by
    rw [List.length_map]
    exact pvBlocks_two a ha
  obtain ⟨s1, s2, hs⟩ : ∃ s1 s2,
      (pvDpas.filter (fun d => decide (d.acc0 = a))).map
        (fun d => fmhaBf16Slab rf d m n) = [s1, s2] := by
    generalize hmap : (pvDpas.filter (fun d => decide (d.acc0 = a))).map
      (fun d => fmhaBf16Slab rf d m n) = l at hlen ⊢
    cases l with
    | nil => simp at hlen
    | cons s1 rest =>
        cases rest with
        | nil => simp at hlen
        | cons s2 rest2 =>
            cases rest2 with
            | nil => exact ⟨s1, s2, rfl⟩
            | cons s3 rest3 =>
                exfalso
                simp only [List.length_cons] at hlen
                omega
  rw [hs]
  refine ⟨s1, s2, ?_⟩
  simp [List.sum, BitVec.add_zero]

end IntelGpu
