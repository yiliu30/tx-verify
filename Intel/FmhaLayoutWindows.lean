-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLayoutWindow

@[expose] public section

/-!
# The split convention on every epilogue window

Generalize the stage-532 stored-tile law: for any window with destination
base `d` and source base `s` whose spans are disjoint and below the
scalar register, running the eight split muls `(d+j, s+j, j)` leaves
GRF `d + k` as the source row `s + k` times `r7.k` on elements `0..7`.
The eight-window step list is `windowOps d s`.
-/

namespace IntelGpu

/-- The eight split muls of a window based at `d` with sources at `s`. -/
def windowOps (d s : Nat) : List (Nat × Nat × Nat) :=
  (List.range 8).map fun j => (d + j, s + j, j)

theorem windowMulOps_eq_windowOps : windowMulOps = windowOps 218 74 := by
  decide

theorem pairwise_map_triple (d s : Nat) :
    ∀ (l : List Nat), l.Pairwise (· < ·) →
      (l.map (fun j => (d + j, s + j, j))).Pairwise (fun a b => a.1 < b.1)
  | [], _ => by simp
  | j :: rest, h => by
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
      simp only [List.map_cons]
      refine List.pairwise_cons.mpr ⟨?_, pairwise_map_triple d s rest htail⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hji : j < i := hhead i hi
      show d + j < d + i
      omega

theorem windowOps_sorted (d s : Nat) :
    (windowOps d s).Pairwise (fun a b => a.1 < b.1) := by
  unfold windowOps
  exact pairwise_map_triple d s (List.range 8) (by decide)

theorem windowOps_src (d s : Nat) (hdisj : s + 8 ≤ d) :
    ∀ a ∈ windowOps d s, ∀ b ∈ windowOps d s,
      ¬ (b.1 ≤ a.2.1 ∧ a.2.1 < b.1 + 2) := by
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  simp only [List.mem_range] at hi hj
  show ¬ (d + j ≤ s + i ∧ s + i < d + j + 2)
  omega

theorem windowOps_scale (d s : Nat) (hd : 4 < d) :
    ∀ a ∈ windowOps d s, 4 < a.1 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  simp only [List.mem_range] at hi
  show 4 < d + i
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The ordered run law: a step's destination is its source row times its
broadcast scale, provided sources and scalar lie outside every window. -/
theorem runSplitMuls_ordered (rf : RegFile) (ops : List (Nat × Nat × Nat))
    (hsorted : ops.Pairwise (fun a b => a.1 < b.1))
    (hsrc : ∀ a ∈ ops, ∀ b ∈ ops, ¬ (b.1 ≤ a.2.1 ∧ a.2.1 < b.1 + 2))
    (h7 : ∀ a ∈ ops, 4 < a.1)
    (t : Nat × Nat × Nat) (ht : t ∈ ops) (e : Nat) (he : e < 8) :
    runSplitMuls rf ops t.1 e = fp32Mul (rf t.2.1 e) (rf 4 t.2.2) := by
  induction ops generalizing rf with
  | nil => cases ht
  | cons m rest ih =>
      obtain ⟨hhead, hsorted_tail⟩ := List.pairwise_cons.mp hsorted
      have hsrc_tail : ∀ a ∈ rest, ∀ b ∈ rest,
          ¬ (b.1 ≤ a.2.1 ∧ a.2.1 < b.1 + 2) :=
        fun a ha b hb => hsrc a (List.mem_cons_of_mem m ha) b (List.mem_cons_of_mem m hb)
      have h7_tail : ∀ a ∈ rest, 4 < a.1 :=
        fun a ha => h7 a (List.mem_cons_of_mem m ha)
      rcases List.mem_cons.mp ht with htm | ht_rest
      · subst t
        have hframe : ∀ u ∈ rest, m.1 < u.1 ∨ u.1 + 2 ≤ m.1 :=
          fun u hu => Or.inl (hhead u hu)
        show runSplitMuls (splitMul rf m.1 m.2.1 m.2.2) rest m.1 e =
          fp32Mul (rf m.2.1 e) (rf 4 m.2.2)
        rw [runSplitMuls_frame _ rest m.1 e hframe]
        have hstep := splitMul_low rf m.1 m.2.1 m.2.2 e he
        simpa using hstep
      · have hm_src : ¬ (m.1 ≤ t.2.1 ∧ t.2.1 < m.1 + 2) :=
          hsrc t ht m (by simp)
        have hm_frame : t.2.1 < m.1 ∨ m.1 + 2 ≤ t.2.1 := by omega
        have hm7 : 4 < m.1 := h7 m (by simp)
        have hread : splitMul rf m.1 m.2.1 m.2.2 t.2.1 e = rf t.2.1 e :=
          splitMul_frame rf m.1 m.2.1 m.2.2 t.2.1 e hm_frame
        have hscale : splitMul rf m.1 m.2.1 m.2.2 4 t.2.2 = rf 4 t.2.2 := by
          refine splitMul_frame rf m.1 m.2.1 m.2.2 4 t.2.2 ?_
          omega
        show runSplitMuls (splitMul rf m.1 m.2.1 m.2.2) rest t.1 e =
          fp32Mul (rf t.2.1 e) (rf 4 t.2.2)
        rw [ih (splitMul rf m.1 m.2.1 m.2.2) hsorted_tail hsrc_tail h7_tail
          ht_rest]
        rw [hread, hscale]

/-- The general stored-tile law for a window based at `d` with sources at
`s`: GRF `d + k` is the source row `s + k` times `r7.k` on elements
`0..7`. -/
theorem window_run (rf : RegFile) (d s : Nat) (hdisj : s + 8 ≤ d) (hd : 4 < d)
    (k e : Nat) (hk : k < 8) (he : e < 8) :
    runSplitMuls rf (windowOps d s) (d + k) e = fp32Mul (rf (s + k) e) (rf 4 k) := by
  have hmem : (d + k, s + k, k) ∈ windowOps d s :=
    List.mem_map.mpr ⟨k, by simp [hk], rfl⟩
  exact runSplitMuls_ordered rf (windowOps d s) (windowOps_sorted d s)
    (windowOps_src d s hdisj) (windowOps_scale d s hd) (d + k, s + k, k) hmem e he

/-- The stage-532 first-window law is the general law at `(218, 74)`. -/
theorem firstWindow_split_via_general (rf : RegFile) (e : Nat) (he : e < 8)
    (j : Nat) (hj : j < 8) :
    runSplitMuls rf windowMulOps (218 + j) e = fp32Mul (rf (74 + j) e) (rf 4 j) := by
  rw [windowMulOps_eq_windowOps]
  exact window_run rf 218 74 (by omega) (by omega) j e hj he

end IntelGpu
