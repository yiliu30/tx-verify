-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaPvGroup

@[expose] public section

/-!
# All PV groups with B bases above the repack

Eight of the sixteen PV accumulator groups have both B bases above the
written window: 90, 98, 122, 130, 154, 162, 186 and 194. Each satisfies the
generic group conditions, so its accumulator is the initial block plus the
repacked slabs for rows `m < 4`.
-/

namespace IntelGpu

/-- PV accumulator groups with both B bases at least 31. -/
def pvAboveGroups : List Nat := [90, 98, 122, 130, 154, 162, 186, 194]

set_option maxRecDepth 1000000 in
theorem pvAboveGroups_B :
    pvAboveGroups.all (fun a => (pvGroup a).all (fun d => 31 ≤ d.srcB)) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem pvAboveGroups_A :
    pvAboveGroups.all (fun a => (pvGroup a).all (fun d => 14 ≤ d.srcA && d.srcA + 3 ≤ 30)) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem pvAboveGroups_sources :
    pvAboveGroups.all (fun a =>
      (pvGroup a).all (fun d => d.srcA + 8 ≤ a && d.srcB + 8 ≤ a)) = true := by
  decide

/-- Extract a per-group `all` from the census (group-dependent predicate). -/
theorem all_of_mem_pvAbove2 (a : Nat) (f : Nat → FmhaDpas → Bool) (ha : a ∈ pvAboveGroups)
    (h : pvAboveGroups.all (fun x => (pvGroup x).all (f x)) = true) :
    (pvGroup a).all (f a) = true := by
  have hh := (List.all_eq_true.mp h) a ha
  simpa using hh

/-- Extract a per-group `all` from the census. -/
theorem all_of_mem_pvAbove (a : Nat) (f : FmhaDpas → Bool) (ha : a ∈ pvAboveGroups)
    (h : pvAboveGroups.all (fun a => (pvGroup a).all f) = true) :
    (pvGroup a).all f = true := by
  have hh := (List.all_eq_true.mp h) a ha
  simpa using hh

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- Every B-above group is the initial block plus the repacked slabs. -/
theorem pvAboveGroups_phys_sum (a : Nat) (ha : a ∈ pvAboveGroups)
    (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun (pvGroup a) (pRunReg rf prefillPWordMoveList)) a m n =
      readTileC (pRunReg rf prefillPWordMoveList) a m n +
        ((pvGroup a).map (fun d => dpasSlab 16
          (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf d.srcB k n') m n)).sum :=
  pvGroup_phys_sum_repacked a (pvGroup a)
    (fun d hd => of_decide_eq_true (List.mem_filter.mp hd).2)
    (all_of_mem_pvAbove2 a (fun x d => d.srcA + 8 ≤ x && d.srcB + 8 ≤ x) ha pvAboveGroups_sources)
    (all_of_mem_pvAbove a _ ha pvAboveGroups_B)
    (all_of_mem_pvAbove a _ ha pvAboveGroups_A)
    (fun d hd => (List.mem_filter.mp hd).1) rf m n hm hn

end IntelGpu
