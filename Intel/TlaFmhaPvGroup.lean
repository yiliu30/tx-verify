-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaPv98
public import Intel.TlaFmhaPvCensus

@[expose] public section

/-!
# Generic PV group over the repacked A window

A PV accumulator group `steps` whose A bases lie in the written window and
whose B bases lie above the repack has its physical accumulator equal to the
initial block plus the repacked slabs. The theorem is stated once and
instantiated for `pv90`; eight of the sixteen groups satisfy the B condition.
-/

namespace IntelGpu

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- Generic physical PV group with repacked A reads. -/
theorem pvGroup_phys_sum_repacked (acc : Nat) (steps : List FmhaDpas)
    (hacc : ∀ d ∈ steps, d.acc0 = acc)
    (hsrc : steps.all (fun d => d.srcA + 8 ≤ acc && d.srcB + 8 ≤ acc) = true)
    (hB : steps.all (fun d => 31 ≤ d.srcB) = true)
    (hAwin : steps.all (fun d => 14 ≤ d.srcA && d.srcA + 3 ≤ 30) = true)
    (hsub : ∀ d ∈ steps, d ∈ pvDpas)
    (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun steps (pRunReg rf prefillPWordMoveList)) acc m n =
      readTileC (pRunReg rf prefillPWordMoveList) acc m n +
        (steps.map (fun d => dpasSlab 16
          (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf d.srcB k n') m n)).sum := by
  rw [physRun_fixed_acc steps (pRunReg rf prefillPWordMoveList) acc hacc
    (fun d hd => by
      have h := (List.all_eq_true.mp hsrc) d hd
      simp only [Bool.and_eq_true] at h
      exact Or.inr (of_decide_eq_true h.1))
    (fun d hd => by
      have h := (List.all_eq_true.mp hsrc) d hd
      simp only [Bool.and_eq_true] at h
      exact Or.inr (of_decide_eq_true h.2))
    m n (by omega) hn]
  have hmap : steps.map (fun d => physSlab (pRunReg rf prefillPWordMoveList) d m n) =
      steps.map (fun d => dpasSlab 16
        (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
        (fun k n' => readB16 rf d.srcB k n') m n) := by
    apply List.map_congr_left
    intro d hd
    have hBd : 31 ≤ d.srcB := by
      have h := (List.all_eq_true.mp hB) d hd
      simpa using h
    exact physSlab_pvDpas rf d (hsub d hd) m n hm hn hBd
  rw [hmap]

set_option maxRecDepth 1000000 in
/-- `pv90`'s both B bases are above the repack. -/
theorem pv90_B_above : (pvGroup 90).all (fun d => 31 ≤ d.srcB) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem pv90_A_window : (pvGroup 90).all (fun d => 14 ≤ d.srcA && d.srcA + 3 ≤ 30) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem pv90_sources :
    (pvGroup 90).all (fun d => d.srcA + 8 ≤ 90 && d.srcB + 8 ≤ 90) = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- `pv90` accumulator with repacked A reads. -/
theorem pv90_phys_sum_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun (pvGroup 90) (pRunReg rf prefillPWordMoveList)) 90 m n =
      readTileC (pRunReg rf prefillPWordMoveList) 90 m n +
        ((pvGroup 90).map (fun d => dpasSlab 16
          (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf d.srcB k n') m n)).sum :=
  pvGroup_phys_sum_repacked 90 (pvGroup 90)
    (fun d hd => of_decide_eq_true (List.mem_filter.mp hd).2)
    pv90_sources pv90_B_above pv90_A_window
    (fun d hd => (List.mem_filter.mp hd).1) rf m n hm hn

end IntelGpu
