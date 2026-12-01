-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32DpasSum
public import Intel.TlaFmhaQk

@[expose] public section

/-!
# Phase-interleaved DPAS sums

Run the whole QK^T phase in program order (all four accumulator blocks
interleaved) and recover each block as its initial value plus the ordered
slab sum of its own atoms. Sources are separated from every written block,
so the slabs are stable across the interleaving.
-/

namespace IntelGpu

/-- A slab is unchanged by a step writing a block it does not read. -/
theorem fmhaBf16Slab_step_gen (rf : RegFile) (d e : FmhaDpas)
    (hA : d.acc0 + 8 ≤ e.srcA ∨ e.srcA + 15 < d.acc0)
    (hB : d.acc0 + 8 ≤ e.srcB ∨ e.srcB + 7 < d.acc0)
    (m n : Nat) (hm : m < 8) (hn : n < 8) :
    fmhaBf16Slab (fmhaAtomStep rf d) e m n = fmhaBf16Slab rf e m n := by
  unfold fmhaBf16Slab fmhaAtomStep
  apply dpasSlab_congr_at 16 (m := m) (n := n)
  · intro k hk
    unfold bf16ReadA
    rcases hA with h | h
    · rw [readTileA_writeTileC_above _ _ e.srcA d.acc0 k m (by omega)]
    · rw [readTileA_writeTileC_below _ _ e.srcA d.acc0 k m (by omega)]
  · intro k hk
    unfold bf16ReadB
    rcases hB with h | h
    · rw [readTileB_writeTileC_above _ _ e.srcB 0 d.acc0 k n (by omega)]
    · rw [readTileB_writeTileC_below _ _ e.srcB 0 d.acc0 k n (by omega)]

set_option maxHeartbeats 4000000 in
/-- The interleaved phase chain: each block is its initial value plus the
ordered slabs of its own atoms. -/
theorem runFmhaDpas_multiBlock (rf : RegFile) (ds : List FmhaDpas) (a : Nat)
    (hdisj : ∀ d ∈ ds, d.acc0 ≠ a → a + 8 ≤ d.acc0 ∨ d.acc0 + 8 ≤ a)
    (hfree : ∀ e ∈ ds, ∀ w, w ∈ a :: ds.map (fun d => d.acc0) →
      (w + 8 ≤ e.srcA ∨ e.srcA + 15 < w) ∧
        (w + 8 ≤ e.srcB ∨ e.srcB + 7 < w)) :
    ∀ m n, m < 8 → n < 8 →
      readTileC (runFmhaDpas rf ds) a m n =
        readTileC rf a m n +
          ((ds.filter (fun d => d.acc0 = a)).map
            fun d => fmhaBf16Slab rf d m n).sum := by
  induction ds generalizing rf with
  | nil => intro m n _ _; simp [runFmhaDpas, List.filter]
  | cons d ds ih =>
    intro m n hm hn
    have ih' : ∀ rf' (m n : Nat), m < 8 → n < 8 →
        readTileC (runFmhaDpas rf' ds) a m n =
          readTileC rf' a m n +
            ((ds.filter (fun d => d.acc0 = a)).map
              fun d => fmhaBf16Slab rf' d m n).sum :=
      fun rf' => ih rf' (fun e he => hdisj e (List.mem_cons_of_mem d he))
        (fun e he w hw => hfree e (List.mem_cons_of_mem d he) w (by
          rcases List.mem_cons.mp hw with rfl | hw2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (List.mem_cons_of_mem d.acc0 hw2)))
    by_cases hda : d.acc0 = a
    · have hstep : readTileC (fmhaAtomStep rf d) a m n =
          readTileC rf a m n + fmhaBf16Slab rf d m n := by
        rw [← hda]
        exact fmhaAtomStep_acc0 rf d m n hm hn
      have hslab : ∀ e ∈ ds, fmhaBf16Slab (fmhaAtomStep rf d) e m n =
          fmhaBf16Slab rf e m n := by
        intro e he
        obtain ⟨hAe, hBe⟩ := hfree e (by simp [he]) d.acc0 (by
          simp only [List.mem_cons]
          exact Or.inr (List.mem_map_of_mem (by simp)))
        exact fmhaBf16Slab_step_gen rf d e hAe hBe m n hm hn
      have hmapF : (ds.filter (fun x => decide (x.acc0 = a))).map
            (fun e => fmhaBf16Slab (fmhaAtomStep rf d) e m n) =
          (ds.filter (fun x => decide (x.acc0 = a))).map
            (fun e => fmhaBf16Slab rf e m n) := by
        apply List.map_congr_left
        intro e he
        exact hslab e (List.mem_filter.mp he).1
      simp only [runFmhaDpas]
      rw [ih' (fmhaAtomStep rf d) m n hm hn]
      rw [hstep, hmapF]
      have hfilt : List.filter (fun x => decide (x.acc0 = a)) (d :: ds) =
          d :: List.filter (fun x => decide (x.acc0 = a)) ds := by
        simp [List.filter, hda]
      rw [hfilt]
      simp [List.sum_cons, BitVec.add_assoc]
    · have hframe : readTileC (fmhaAtomStep rf d) a m n = readTileC rf a m n := by
        have hnot : ¬ inTileC d.acc0 (a + m) n := by
          unfold inTileC
          intro hcon
          rcases hdisj d (by simp) hda with h | h <;> omega
        unfold readTileC
        exact fmhaAtomStep_frame rf d (a + m) n hnot
      have hslab : ∀ e ∈ ds, fmhaBf16Slab (fmhaAtomStep rf d) e m n =
          fmhaBf16Slab rf e m n := by
        intro e he
        obtain ⟨hAe, hBe⟩ := hfree e (by simp [he]) d.acc0 (by
          simp only [List.mem_cons]
          exact Or.inr (List.mem_map_of_mem (by simp)))
        exact fmhaBf16Slab_step_gen rf d e hAe hBe m n hm hn
      have hmapF : (ds.filter (fun x => decide (x.acc0 = a))).map
            (fun e => fmhaBf16Slab (fmhaAtomStep rf d) e m n) =
          (ds.filter (fun x => decide (x.acc0 = a))).map
            (fun e => fmhaBf16Slab rf e m n) := by
        apply List.map_congr_left
        intro e he
        exact hslab e (List.mem_filter.mp he).1
      simp only [runFmhaDpas]
      rw [ih' (fmhaAtomStep rf d) m n hm hn]
      rw [hframe, hmapF]
      have hfilt : List.filter (fun x => decide (x.acc0 = a)) (d :: ds) =
          List.filter (fun x => decide (x.acc0 = a)) ds := by
        simp [List.filter, hda]
      rw [hfilt]


set_option maxRecDepth 1000000 in
/-- Every QK^T atom pair is source-separated. -/
theorem qkDpas_pair_sep :
    (qkDpas.all (fun e => qkDpas.all (fun w =>
      (w.acc0 + 8 ≤ e.srcA || e.srcA + 15 < w.acc0) &&
      (w.acc0 + 8 ≤ e.srcB || e.srcB + 7 < w.acc0)))) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Every QK^T block is source-separated from every atom. -/
theorem qkDpas_block_sep :
    (([42, 50, 58, 66] : List Nat).all (fun a => qkDpas.all (fun e =>
      (a + 8 ≤ e.srcA || e.srcA + 15 < a) &&
      (a + 8 ≤ e.srcB || e.srcB + 7 < a)))) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- The four QK^T accumulator blocks are pairwise disjoint. -/
theorem qkDpas_blocks_disjoint :
    (([42, 50, 58, 66] : List Nat).all (fun a =>
      qkDpas.all (fun d => decide (d.acc0 = a) ||
        decide (a + 8 ≤ d.acc0) || decide (d.acc0 + 8 ≤ a)))) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Every QK^T atom writes one of the four blocks. -/
theorem qkDpas_accs :
    qkDpas.all (fun d => decide (d.acc0 = 42) || decide (d.acc0 = 50) ||
      decide (d.acc0 = 58) || decide (d.acc0 = 66)) = true := by
  decide


set_option maxRecDepth 1000000 in
theorem qk42_sep : (qkDpas.all (fun e =>
    (42 + 8 ≤ e.srcA || e.srcA + 15 < 42) &&
    (42 + 8 ≤ e.srcB || e.srcB + 7 < 42))) = true := by decide

set_option maxRecDepth 1000000 in
theorem qk50_sep : (qkDpas.all (fun e =>
    (50 + 8 ≤ e.srcA || e.srcA + 15 < 50) &&
    (50 + 8 ≤ e.srcB || e.srcB + 7 < 50))) = true := by decide

set_option maxRecDepth 1000000 in
theorem qk58_sep : (qkDpas.all (fun e =>
    (58 + 8 ≤ e.srcA || e.srcA + 15 < 58) &&
    (58 + 8 ≤ e.srcB || e.srcB + 7 < 58))) = true := by decide

set_option maxRecDepth 1000000 in
theorem qk66_sep : (qkDpas.all (fun e =>
    (66 + 8 ≤ e.srcA || e.srcA + 15 < 66) &&
    (66 + 8 ≤ e.srcB || e.srcB + 7 < 66))) = true := by decide

set_option maxRecDepth 1000000 in
theorem qk42_disj : (qkDpas.all (fun d => decide (d.acc0 = 42) ||
    decide (42 + 8 ≤ d.acc0) || decide (d.acc0 + 8 ≤ 42))) = true := by decide

set_option maxRecDepth 1000000 in
theorem qk50_disj : (qkDpas.all (fun d => decide (d.acc0 = 50) ||
    decide (50 + 8 ≤ d.acc0) || decide (d.acc0 + 8 ≤ 50))) = true := by decide

set_option maxRecDepth 1000000 in
theorem qk58_disj : (qkDpas.all (fun d => decide (d.acc0 = 58) ||
    decide (58 + 8 ≤ d.acc0) || decide (d.acc0 + 8 ≤ 58))) = true := by decide

set_option maxRecDepth 1000000 in
theorem qk66_disj : (qkDpas.all (fun d => decide (d.acc0 = 66) ||
    decide (66 + 8 ≤ d.acc0) || decide (d.acc0 + 8 ≤ 66))) = true := by decide

/-- The whole QK^T phase, in program order: each block is its initial
value plus the ordered slabs of its own atoms. -/
theorem qkPhase_sums (rf : RegFile) (a : Nat)
    (ha : a ∈ ([42, 50, 58, 66] : List Nat))
    (m n : Nat) (hm : m < 8) (hn : n < 8) :
    readTileC (runFmhaDpas rf qkDpas) a m n =
      readTileC rf a m n +
        ((qkDpas.filter (fun d => decide (d.acc0 = a))).map
          fun d => fmhaBf16Slab rf d m n).sum := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · refine runFmhaDpas_multiBlock rf qkDpas 42 ?_ ?_ m n hm hn
    · intro d hd hne
      have hd' := (List.all_eq_true.mp qk42_disj) d hd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hd'
      omega
    · intro e he w hw
      rcases List.mem_cons.mp hw with hwa | hw'
      · subst hwa
        have h := (List.all_eq_true.mp qk42_sep) e he
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h
      · obtain ⟨d, hd, hdw⟩ := List.mem_map.mp hw'
        subst hdw
        have h := (List.all_eq_true.mp qkDpas_pair_sep) e he
        have hd' := (List.all_eq_true.mp h) d hd
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hd'
  · refine runFmhaDpas_multiBlock rf qkDpas 50 ?_ ?_ m n hm hn
    · intro d hd hne
      have hd' := (List.all_eq_true.mp qk50_disj) d hd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hd'
      omega
    · intro e he w hw
      rcases List.mem_cons.mp hw with hwa | hw'
      · subst hwa
        have h := (List.all_eq_true.mp qk50_sep) e he
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h
      · obtain ⟨d, hd, hdw⟩ := List.mem_map.mp hw'
        subst hdw
        have h := (List.all_eq_true.mp qkDpas_pair_sep) e he
        have hd' := (List.all_eq_true.mp h) d hd
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hd'
  · refine runFmhaDpas_multiBlock rf qkDpas 58 ?_ ?_ m n hm hn
    · intro d hd hne
      have hd' := (List.all_eq_true.mp qk58_disj) d hd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hd'
      omega
    · intro e he w hw
      rcases List.mem_cons.mp hw with hwa | hw'
      · subst hwa
        have h := (List.all_eq_true.mp qk58_sep) e he
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h
      · obtain ⟨d, hd, hdw⟩ := List.mem_map.mp hw'
        subst hdw
        have h := (List.all_eq_true.mp qkDpas_pair_sep) e he
        have hd' := (List.all_eq_true.mp h) d hd
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hd'
  · refine runFmhaDpas_multiBlock rf qkDpas 66 ?_ ?_ m n hm hn
    · intro d hd hne
      have hd' := (List.all_eq_true.mp qk66_disj) d hd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hd'
      omega
    · intro e he w hw
      rcases List.mem_cons.mp hw with hwa | hw'
      · subst hwa
        have h := (List.all_eq_true.mp qk66_sep) e he
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h
      · obtain ⟨d, hd, hdw⟩ := List.mem_map.mp hw'
        subst hdw
        have h := (List.all_eq_true.mp qkDpas_pair_sep) e he
        have hd' := (List.all_eq_true.mp h) d hd
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hd'

/-- The sixteen PV accumulator blocks, in program order of first use. -/
def pvBlocks : List Nat :=
  [74, 82, 90, 98, 106, 114, 122, 130, 138, 146, 154, 162, 170, 178, 186, 194]

set_option maxRecDepth 1000000 in
theorem pvDpas_blocks : pvDpas.all (fun d => pvBlocks.contains d.acc0) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem pvDpas_pair_sep : (pvDpas.all (fun e => pvDpas.all (fun w =>
    (w.acc0 + 8 ≤ e.srcA || e.srcA + 15 < w.acc0) &&
    (w.acc0 + 8 ≤ e.srcB || e.srcB + 7 < w.acc0)))) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem pvBlocks_sep : (pvBlocks.all (fun a => pvDpas.all (fun e =>
    (a + 8 ≤ e.srcA || e.srcA + 15 < a) &&
    (a + 8 ≤ e.srcB || e.srcB + 7 < a)))) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem pvBlocks_disjoint : (pvBlocks.all (fun a => pvDpas.all (fun d =>
    decide (d.acc0 = a) || decide (a + 8 ≤ d.acc0) ||
      decide (d.acc0 + 8 ≤ a)))) = true := by
  decide

/-- The whole PV phase, in program order: each block is its initial value
plus the ordered slabs of its own atoms. -/
theorem pvPhase_sums (rf : RegFile) (a : Nat) (ha : a ∈ pvBlocks)
    (m n : Nat) (hm : m < 8) (hn : n < 8) :
    readTileC (runFmhaDpas rf pvDpas) a m n =
      readTileC rf a m n +
        ((pvDpas.filter (fun d => decide (d.acc0 = a))).map
          fun d => fmhaBf16Slab rf d m n).sum := by
  refine runFmhaDpas_multiBlock rf pvDpas a ?_ ?_ m n hm hn
  · intro d hd hne
    have h := (List.all_eq_true.mp pvBlocks_disjoint) a ha
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd'
    omega
  · intro e he w hw
    rcases List.mem_cons.mp hw with hwa | hw'
    · rw [hwa]
      have h := (List.all_eq_true.mp pvBlocks_sep) a ha
      have he' := (List.all_eq_true.mp h) e he
      simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using he'
    · obtain ⟨d, hd, hdw⟩ := List.mem_map.mp hw'
      subst hdw
      have h := (List.all_eq_true.mp pvDpas_pair_sep) e he
      have hd' := (List.all_eq_true.mp h) d hd
      simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hd'

set_option maxRecDepth 1000000 in
/-- QK^T reads never touch the PV accumulator blocks. -/
theorem qkDpas_vs_pvBlocks_sep :
    (pvBlocks.all (fun w => qkDpas.all (fun e =>
      (w + 8 ≤ e.srcA || e.srcA + 15 < w) &&
      (w + 8 ≤ e.srcB || e.srcB + 7 < w)))) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- PV reads are separated from the last QK^T block. -/
theorem pvDpas_vs_qk66_sep :
    (pvDpas.all (fun e =>
      (66 + 8 ≤ e.srcA || e.srcA + 15 < 66) &&
      (66 + 8 ≤ e.srcB || e.srcB + 7 < 66))) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Sixteen PV atoms read registers overlapping the first QK^T block. -/
theorem pvDpas_overlap_qk42_count :
    (pvDpas.filter (fun e =>
      !((42 + 8 ≤ e.srcA || e.srcA + 15 < 42) &&
        (42 + 8 ≤ e.srcB || e.srcB + 7 < 42)))).length = 16 := by
  decide

set_option maxRecDepth 1000000 in
/-- Eight PV atoms read registers overlapping the `r58` block. -/
theorem pvDpas_overlap_qk58_count :
    (pvDpas.filter (fun e =>
      !((58 + 8 ≤ e.srcA || e.srcA + 15 < 58) &&
        (58 + 8 ≤ e.srcB || e.srcB + 7 < 58)))).length = 8 := by
  decide

set_option maxRecDepth 1000000 in
/-- No PV atom overlaps the `r66` block. -/
theorem pvDpas_overlap_qk66_count :
    (pvDpas.filter (fun e =>
      !((66 + 8 ≤ e.srcA || e.srcA + 15 < 66) &&
        (66 + 8 ≤ e.srcB || e.srcB + 7 < 66)))).length = 0 := by
  decide

end IntelGpu
