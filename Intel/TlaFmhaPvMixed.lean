-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaPvB30

@[expose] public section

/-!
# Mixed PV groups: a repacked slab and a constant-128 slab

Eight of the sixteen PV accumulator groups mix one atom whose B base lies
above the repack (`r46`) with one atom whose B base is the restored V
window (`r30`). `vOverlay` models the V load on top of the repacked P
state by overwriting `r30..r45` with the packed BF16 1.0 pattern. For each
mixed group the accumulator is the initial block plus one repacked slab
and one constant-128 slab (`pvMixedTwo_sum`), instantiated for all eight
groups in `pvMixedAll_sum`.
-/

namespace IntelGpu

/-- Replace `r30..r45` with the packed BF16 1.0 pattern. -/
def vOverlay (rf : RegFile) : RegFile :=
  fun r e => if 30 ≤ r ∧ r < 46 ∧ e < 8 then 0x3F803F80 else rf r e

theorem vOverlay_low (rf : RegFile) (r e : Nat) (h : r < 30) :
    vOverlay rf r e = rf r e := by
  unfold vOverlay
  have hnot : ¬ (30 ≤ r ∧ r < 46 ∧ e < 8) := by omega
  simp [hnot]

theorem vOverlay_high (rf : RegFile) (r e : Nat) (h : 46 ≤ r) :
    vOverlay rf r e = rf r e := by
  unfold vOverlay
  have hnot : ¬ (30 ≤ r ∧ r < 46 ∧ e < 8) := by omega
  simp [hnot]

/-- A B base at or above `r46` is untouched by the V overlay. -/
theorem vOverlay_above (rf : RegFile) (b k n : Nat) (hb : 46 ≤ b) :
    readB16 (vOverlay rf) b k n = readB16 rf b k n := by
  unfold readB16
  rw [vOverlay_high rf (b + n) (k / 2) (by omega)]

/-- The restored `r30` window holds the constant-128 B slab. -/
theorem vOverlay_B30 (rf : RegFile) (k n : Nat) (hk : k < 16) (hn : n < 8) :
    readB16 (vOverlay rf) 30 k n = 128 := by
  unfold readB16
  rw [vOverlay]
  have hcond : 30 ≤ 30 + n ∧ 30 + n < 46 ∧ k / 2 < 8 := by omega
  simp [hcond, bf16Half, bf16Lo, bf16Hi]
  decide

/-- An A row below `r30` is untouched by the V overlay. -/
theorem vOverlay_A (rf : RegFile) (base m k : Nat) (h : base + m < 30) :
    readA16 (vOverlay rf) base m k = readA16 rf base m k := by
  unfold readA16
  rw [vOverlay_low rf (base + m) (k / 2) (by omega)]

theorem pRunReg_high (rf : RegFile) (r e : Nat) (h : 31 ≤ r) :
    pRunReg rf prefillPWordMoveList r e = rf r e := by
  apply pRunReg_frame
  intro m hm
  have hd : m.dst ≤ 29 := by
    have := (List.all_eq_true.mp prefillPWordMoveList_dst_le) m hm
    simpa using this
  omega

/-- One mixed group: repacked A reads, a B-above atom and a `r30` atom. -/
def MixedGroupSpec (steps : List FmhaDpas) (acc bHi aHi aLo : Nat) : Prop :=
  ∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
    readTileC (physRun steps (vOverlay (pRunReg rf prefillPWordMoveList))) acc m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) acc m n +
        dpasSlab 16 (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) aHi m' k)
          (fun k n' => readB16 rf bHi k n') m n +
        dpasSlab 16 (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) aLo m' k)
          (fun _ _ => 128) m n

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- A mixed group accumulates one repacked slab and one constant-128 slab. -/
theorem pvMixedTwo_sum (acc bHi aHi aLo : Nat)
    (hB : 46 ≤ bHi) (hAccHi : aHi + 8 ≤ acc) (hAccLo : aLo + 8 ≤ acc)
    (hAccB : bHi + 8 ≤ acc) (hLoHi : 14 ≤ aHi) (hLoLo : 14 ≤ aLo)
    (hWinHi : aHi + 3 < 30) (hWinLo : aLo + 3 < 30) :
    MixedGroupSpec [⟨acc, some acc, bHi, aHi⟩, ⟨acc, some acc, 30, aLo⟩]
      acc bHi aHi aLo := by
  intro rf m n hm hn
  rw [physRun_fixed_acc [⟨acc, some acc, bHi, aHi⟩, ⟨acc, some acc, 30, aLo⟩]
    (vOverlay (pRunReg rf prefillPWordMoveList)) acc
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rfl)
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Or.inr hAccHi
      · exact Or.inr hAccLo)
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Or.inr hAccB
      · exact Or.inr (show 38 ≤ acc by omega))
    m n (by omega) hn]
  have h1 : physSlab (vOverlay (pRunReg rf prefillPWordMoveList))
        ⟨acc, some acc, bHi, aHi⟩ m n =
      dpasSlab 16 (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) aHi m' k)
        (fun k n' => readB16 rf bHi k n') m n := by
    show dpasSlab 16
        (fun k m' => readA16 (vOverlay (pRunReg rf prefillPWordMoveList)) aHi m' k)
        (fun k n' => readB16 (vOverlay (pRunReg rf prefillPWordMoveList)) bHi k n') m n = _
    refine dpasSlab_congr 16 _ _ _ _ m n ?_ ?_
    · intro k hk
      exact vOverlay_A (pRunReg rf prefillPWordMoveList) aHi m k (by omega)
    · intro k hk
      rw [vOverlay_above (pRunReg rf prefillPWordMoveList) bHi k n (by omega)]
      exact readB16_pRunReg_frame rf bHi k n (by omega)
  have h2 : physSlab (vOverlay (pRunReg rf prefillPWordMoveList))
        ⟨acc, some acc, 30, aLo⟩ m n =
      dpasSlab 16 (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) aLo m' k)
        (fun _ _ => 128) m n := by
    show dpasSlab 16
        (fun k m' => readA16 (vOverlay (pRunReg rf prefillPWordMoveList)) aLo m' k)
        (fun k n' => readB16 (vOverlay (pRunReg rf prefillPWordMoveList)) 30 k n') m n = _
    refine dpasSlab_congr 16 _ _ _ _ m n ?_ ?_
    · intro k hk
      exact vOverlay_A (pRunReg rf prefillPWordMoveList) aLo m k (by omega)
    · intro k hk
      exact vOverlay_B30 (pRunReg rf prefillPWordMoveList) k n hk hn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The same decomposition with the A slab written as the repack dwords. -/
theorem pvMixedTwo_sum_repacked (rf : RegFile) (acc bHi aHi aLo : Nat)
    (hB : 46 ≤ bHi) (hAccHi : aHi + 8 ≤ acc) (hAccLo : aLo + 8 ≤ acc)
    (hAccB : bHi + 8 ≤ acc) (hLoHi : 14 ≤ aHi) (hLoLo : 14 ≤ aLo)
    (hWinHi : aHi + 3 < 30) (hWinLo : aLo + 3 < 30)
    (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun [⟨acc, some acc, bHi, aHi⟩, ⟨acc, some acc, 30, aLo⟩]
        (vOverlay (pRunReg rf prefillPWordMoveList))) acc m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) acc m n +
        dpasSlab 16
          (fun k m' => bf16Half (pRepackDword rf (8 * (aHi + m' - 14) + k / 2)) k)
          (fun k n' => readB16 rf bHi k n') m n +
        dpasSlab 16
          (fun k m' => bf16Half (pRepackDword rf (8 * (aLo + m' - 14) + k / 2)) k)
          (fun _ _ => 128) m n := by
  rw [pvMixedTwo_sum acc bHi aHi aLo hB hAccHi hAccLo hAccB hLoHi hLoLo hWinHi hWinLo
    rf m n hm hn]
  have hHi : dpasSlab 16 (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) aHi m' k)
        (fun k n' => readB16 rf bHi k n') m n =
      dpasSlab 16
        (fun k m' => bf16Half (pRepackDword rf (8 * (aHi + m' - 14) + k / 2)) k)
        (fun k n' => readB16 rf bHi k n') m n := by
    refine dpasSlab_congr 16 _ _ _ _ m n ?_ ?_
    · intro k hk
      exact readA16_pRunReg rf aHi m k (by omega) (by omega) hk
    · intro k hk
      rfl
  have hLo : dpasSlab 16 (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) aLo m' k)
        (fun _ _ => 128) m n =
      dpasSlab 16
        (fun k m' => bf16Half (pRepackDword rf (8 * (aLo + m' - 14) + k / 2)) k)
        (fun _ _ => 128) m n := by
    refine dpasSlab_congr 16 _ _ _ _ m n ?_ ?_
    · intro k hk
      exact readA16_pRunReg rf aLo m k (by omega) (by omega) hk
    · intro k hk
      rfl
  rw [hHi, hLo]

/-- The eight mixed PV accumulator groups. -/
def pvMixedGroups : List Nat := [74, 82, 106, 114, 138, 146, 170, 178]

set_option maxRecDepth 1000000 in
theorem pvMixedGroups_length : pvMixedGroups.length = 8 := by decide

set_option maxRecDepth 1000000 in
/-- Every mixed group contains exactly one `r30` atom. -/
theorem pvMixedGroups_B30 :
    pvMixedGroups.all (fun a => ((pvGroup a).filter (fun d => d.srcB = 30)).length = 1) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Every mixed group contains exactly one atom above the repack. -/
theorem pvMixedGroups_Babove :
    pvMixedGroups.all (fun a => ((pvGroup a).filter (fun d => 31 ≤ d.srcB)).length = 1) = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_74_eq :
    pvGroup 74 = [⟨74, some 74, 46, 26⟩,
      ⟨74, some 74, 30, 18⟩] := by
  decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_82_eq :
    pvGroup 82 = [⟨82, some 82, 46, 22⟩,
      ⟨82, some 82, 30, 14⟩] := by
  decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_106_eq :
    pvGroup 106 = [⟨106, some 106, 46, 26⟩,
      ⟨106, some 106, 30, 18⟩] := by
  decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_114_eq :
    pvGroup 114 = [⟨114, some 114, 46, 22⟩,
      ⟨114, some 114, 30, 14⟩] := by
  decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_138_eq :
    pvGroup 138 = [⟨138, some 138, 46, 26⟩,
      ⟨138, some 138, 30, 18⟩] := by
  decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_146_eq :
    pvGroup 146 = [⟨146, some 146, 46, 22⟩,
      ⟨146, some 146, 30, 14⟩] := by
  decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_170_eq :
    pvGroup 170 = [⟨170, some 170, 46, 26⟩,
      ⟨170, some 170, 30, 18⟩] := by
  decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_178_eq :
    pvGroup 178 = [⟨178, some 178, 46, 22⟩,
      ⟨178, some 178, 30, 14⟩] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv74_mixed_sum : MixedGroupSpec (pvGroup 74) 74 46 26 18 := by
  intro rf m n hm hn
  rw [pvGroup_74_eq]
  exact pvMixedTwo_sum 74 46 26 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv82_mixed_sum : MixedGroupSpec (pvGroup 82) 82 46 22 14 := by
  intro rf m n hm hn
  rw [pvGroup_82_eq]
  exact pvMixedTwo_sum 82 46 22 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv106_mixed_sum : MixedGroupSpec (pvGroup 106) 106 46 26 18 := by
  intro rf m n hm hn
  rw [pvGroup_106_eq]
  exact pvMixedTwo_sum 106 46 26 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv114_mixed_sum : MixedGroupSpec (pvGroup 114) 114 46 22 14 := by
  intro rf m n hm hn
  rw [pvGroup_114_eq]
  exact pvMixedTwo_sum 114 46 22 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv138_mixed_sum : MixedGroupSpec (pvGroup 138) 138 46 26 18 := by
  intro rf m n hm hn
  rw [pvGroup_138_eq]
  exact pvMixedTwo_sum 138 46 26 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv146_mixed_sum : MixedGroupSpec (pvGroup 146) 146 46 22 14 := by
  intro rf m n hm hn
  rw [pvGroup_146_eq]
  exact pvMixedTwo_sum 146 46 22 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv170_mixed_sum : MixedGroupSpec (pvGroup 170) 170 46 26 18 := by
  intro rf m n hm hn
  rw [pvGroup_170_eq]
  exact pvMixedTwo_sum 170 46 26 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv178_mixed_sum : MixedGroupSpec (pvGroup 178) 178 46 22 14 := by
  intro rf m n hm hn
  rw [pvGroup_178_eq]
  exact pvMixedTwo_sum 178 46 22 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rf m n hm hn

/-- All eight mixed groups: one repacked slab plus one constant-128 slab. -/
theorem pvMixedAll_sum :
    MixedGroupSpec (pvGroup 74) 74 46 26 18 ∧
    MixedGroupSpec (pvGroup 82) 82 46 22 14 ∧
    MixedGroupSpec (pvGroup 106) 106 46 26 18 ∧
    MixedGroupSpec (pvGroup 114) 114 46 22 14 ∧
    MixedGroupSpec (pvGroup 138) 138 46 26 18 ∧
    MixedGroupSpec (pvGroup 146) 146 46 22 14 ∧
    MixedGroupSpec (pvGroup 170) 170 46 26 18 ∧
    MixedGroupSpec (pvGroup 178) 178 46 22 14 :=
  ⟨pv74_mixed_sum, pv82_mixed_sum, pv106_mixed_sum, pv114_mixed_sum,
   pv138_mixed_sum, pv146_mixed_sum, pv170_mixed_sum, pv178_mixed_sum⟩

end IntelGpu
