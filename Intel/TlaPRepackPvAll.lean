-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackPv

@[expose] public section

/-!
# Every PV A row comes from the repacked window

All 32 PV atoms use one of the four A bases 14/18/22/26. Each operand's
four-register window `base..base+3` lies inside `r14..r29`, the part of the
repack that survives the subsequent V load at `r30:16`. This module lifts the
`readA16` bridge to every PV atom and every row `m < 4`, and records the B
split: 24 atoms read V bases 38/46/54 above the repack, 8 read the loaded
window at 30.
-/

namespace IntelGpu

/-- Every PV A base is one of 14, 18, 22, 26. -/
theorem pvDpas_srcA_mem (d : FmhaDpas) (hd : d ∈ pvDpas) :
    d.srcA = 14 ∨ d.srcA = 18 ∨ d.srcA = 22 ∨ d.srcA = 26 := by
  have h := (List.all_eq_true.mp pvDpas_srcA_repx) d hd
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  simpa only [or_assoc] using h

/-- The four-register A window of every PV atom lies in `r14..r29`. -/
theorem pvDpas_A_in_window (d : FmhaDpas) (hd : d ∈ pvDpas) (m : Nat) (hm : m < 4) :
    14 ≤ d.srcA + m ∧ d.srcA + m ≤ 29 := by
  rcases pvDpas_srcA_mem d hd with h | h | h | h
  · rw [h]; omega
  · rw [h]; omega
  · rw [h]; omega
  · rw [h]; omega

/-- A physical A read for any PV atom and row `m < 4` is a repacked dword. -/
theorem readA16_pvDpas (rf : RegFile) (d : FmhaDpas) (hd : d ∈ pvDpas)
    (m k : Nat) (hm : m < 4) (hk : k < 16) :
    readA16 (pRunReg rf prefillPWordMoveList) d.srcA m k =
      bf16Half (pRepackDword rf (8 * (d.srcA + m - 14) + k / 2)) k := by
  obtain ⟨hlo, hhi⟩ := pvDpas_A_in_window d hd m hm
  exact readA16_pRunReg rf d.srcA m k hlo (by omega) hk

/-- The physical slab of any PV atom, for rows `m < 4` and a V base above
the repack, reads the repacked A dwords and the original B window. -/
theorem physSlab_pvDpas (rf : RegFile) (d : FmhaDpas) (hd : d ∈ pvDpas)
    (m n : Nat) (hm : m < 4) (_hn : n < 8) (hB : 31 ≤ d.srcB) :
    physSlab (pRunReg rf prefillPWordMoveList) d m n =
      dpasSlab 16
        (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
        (fun k n' => readB16 rf d.srcB k n') m n := by
  obtain ⟨hlo, hhi⟩ := pvDpas_A_in_window d hd m hm
  exact physSlab_pRunReg rf d m n hlo (by omega) hB

set_option maxRecDepth 1000000 in
theorem pvDpas_B_above : (pvDpas.filter (fun d => 31 ≤ d.srcB)).length = 24 := by
  decide

set_option maxRecDepth 1000000 in
theorem pvDpas_B30 : (pvDpas.filter (fun d => d.srcB = 30)).length = 8 := by
  decide

set_option maxRecDepth 1000000 in
theorem pvDpas_B54 : (pvDpas.filter (fun d => d.srcB = 54)).length = 8 := by
  decide

set_option maxRecDepth 1000000 in
theorem pvDpas_B46 : (pvDpas.filter (fun d => d.srcB = 46)).length = 8 := by
  decide

set_option maxRecDepth 1000000 in
theorem pvDpas_B38 : (pvDpas.filter (fun d => d.srcB = 38)).length = 8 := by
  decide

end IntelGpu
