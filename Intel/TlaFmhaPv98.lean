-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackPvAll

@[expose] public section

/-!
# A physical PV group over the repacked A window

`pv98` is the PV group accumulating into `r98`: two atoms with B bases 54
and 38 (both above the repack) and A bases 22 and 14 (both inside the
written window). This module composes the physical slab run with the
repacked A reads for rows `m < 4`.
-/

namespace IntelGpu

/-- The PV atoms accumulating into `r98`. -/
def pv98 : List FmhaDpas := pvDpas.filter (fun d => d.acc0 = 98)

set_option maxRecDepth 1000000 in
theorem pv98_length : pv98.length = 2 := by decide

set_option maxRecDepth 1000000 in
theorem pv98_sources :
    pv98.all (fun d => d.srcA + 8 ≤ 98 && d.srcB + 8 ≤ 98) = true := by decide

set_option maxRecDepth 1000000 in
theorem pv98_B_above : pv98.all (fun d => 31 ≤ d.srcB) = true := by decide

/-- The two pv98 atoms sum their physical slabs into `r98`. -/
theorem pv98_phys_sum (rf : RegFile) (m n : Nat) (hm : m < 8) (hn : n < 8) :
    readTileC (physRun pv98 rf) 98 m n =
      readTileC rf 98 m n + (pv98.map (fun d => physSlab rf d m n)).sum := by
  refine physRun_fixed_acc pv98 rf 98 ?_ ?_ ?_ m n hm hn
  · intro d hd
    have h := (List.mem_filter.mp hd).2
    simpa using h
  · intro d hd
    have h := (List.all_eq_true.mp pv98_sources) d hd
    simp only [Bool.and_eq_true] at h
    exact Or.inr (of_decide_eq_true h.1)
  · intro d hd
    have h := (List.all_eq_true.mp pv98_sources) d hd
    simp only [Bool.and_eq_true] at h
    exact Or.inr (of_decide_eq_true h.2)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The two pv98 atoms. -/
def pv98a : FmhaDpas := ⟨98, some 98, 54, 22⟩
def pv98b : FmhaDpas := ⟨98, some 98, 38, 14⟩

set_option maxRecDepth 1000000 in
theorem pv98_eq : pv98 = [pv98a, pv98b] := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The slab sum with each A read from the repacked window. -/
theorem pv98_slabs_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    (pv98.map (fun d => physSlab (pRunReg rf prefillPWordMoveList) d m n)).sum =
      (pv98.map (fun d => dpasSlab 16
        (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
        (fun k n' => readB16 rf d.srcB k n') m n)).sum := by
  rw [pv98_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [physSlab_pvDpas rf pv98a (by decide) m n hm hn (by decide)]
  rw [physSlab_pvDpas rf pv98b (by decide) m n hm hn (by decide)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The same sum with each A slab read from the repacked window. -/
theorem pv98_phys_sum_repacked (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pv98 (pRunReg rf prefillPWordMoveList)) 98 m n =
      readTileC (pRunReg rf prefillPWordMoveList) 98 m n +
        (pv98.map (fun d => dpasSlab 16
          (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf d.srcB k n') m n)).sum := by
  calc
    readTileC (physRun pv98 (pRunReg rf prefillPWordMoveList)) 98 m n
        = readTileC (pRunReg rf prefillPWordMoveList) 98 m n +
            (pv98.map (fun d => physSlab (pRunReg rf prefillPWordMoveList) d m n)).sum :=
          pv98_phys_sum (pRunReg rf prefillPWordMoveList) m n (by omega) hn
    _ = readTileC (pRunReg rf prefillPWordMoveList) 98 m n +
            (pv98.map (fun d => dpasSlab 16
              (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
              (fun k n' => readB16 rf d.srcB k n') m n)).sum := by
          rw [pv98_slabs_repacked rf m n hm hn]

end IntelGpu
