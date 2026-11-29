-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaPvPhase

@[expose] public section

/-!
# The PV phase under the V load

The V loads at PCs 1401/1402 restore `r30..r45`, and the slice at 1403-1455
leaves that window alone. Under this state every one of the sixteen PV
groups has the same shape: one repacked slab whose B base is above the
window (`r46` or `r54`), and one repacked slab whose B base lies inside it
(`r30` or `r38`), which reads the constant BF16 1.0 pattern.

* `vOverlay_constant`: any B base in `r30..r45` reads `128`.
* `physSlab_vOverlay_high`/`_low`: the two slabs in closed form.
* `pvGroupV_two`: generic group theorem; the eight groups with B pair
  `(46, 30)` are stage 326, the eight with `(54, 38)` are here.
* `pv74_phaseV` ... `pv194_phaseV`: the whole phase, each accumulator in
  the two-slab closed form.
-/

namespace IntelGpu

/-- A B base inside the restored window reads the packed BF16 1.0 pattern. -/
theorem vOverlay_constant (rf : RegFile) (b k n : Nat) (hb30 : 30 ≤ b)
    (hb46 : b + 7 < 46) (hk : k < 16) (hn : n < 8) :
    readB16 (vOverlay rf) b k n = 128 := by
  unfold readB16
  rw [vOverlay]
  have hcond : 30 ≤ b + n ∧ b + n < 46 ∧ k / 2 < 8 := by omega
  simp [hcond, bf16Half, bf16Lo, bf16Hi]
  decide

/-- The high slab: repacked A, B above the restored window. -/
theorem physSlab_vOverlay_high (rf : RegFile) (acc bHi aHi : Nat)
    (hB : 46 ≤ bHi) (hWin : aHi + 3 < 30) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    physSlab (vOverlay (pRunReg rf prefillPWordMoveList))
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

/-- The low slab: repacked A, B inside the restored window. -/
theorem physSlab_vOverlay_low (rf : RegFile) (acc bLo aLo : Nat)
    (hb30 : 30 ≤ bLo) (hb46 : bLo + 7 < 46) (hWin : aLo + 3 < 30)
    (m n : Nat) (hm : m < 4) (hn : n < 8) :
    physSlab (vOverlay (pRunReg rf prefillPWordMoveList))
        ⟨acc, some acc, bLo, aLo⟩ m n =
      dpasSlab 16 (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) aLo m' k)
        (fun _ _ => 128) m n := by
  show dpasSlab 16
      (fun k m' => readA16 (vOverlay (pRunReg rf prefillPWordMoveList)) aLo m' k)
      (fun k n' => readB16 (vOverlay (pRunReg rf prefillPWordMoveList)) bLo k n') m n = _
  refine dpasSlab_congr 16 _ _ _ _ m n ?_ ?_
  · intro k hk
    exact vOverlay_A (pRunReg rf prefillPWordMoveList) aLo m k (by omega)
  · intro k hk
    exact vOverlay_constant (pRunReg rf prefillPWordMoveList) bLo k n hb30 hb46 hk hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- A two-slab PV group under the V load. -/
theorem pvGroupV_two (acc bHi aHi bLo aLo : Nat)
    (hBhi : 46 ≤ bHi) (hBlo30 : 30 ≤ bLo) (hBlo46 : bLo + 7 < 46)
    (hAccHi : aHi + 8 ≤ acc) (hAccLo : aLo + 8 ≤ acc) (hAccBhi : bHi + 8 ≤ acc)
    (hAccBlo : bLo + 8 ≤ acc) (hLoHi : 14 ≤ aHi) (hLoLo : 14 ≤ aLo)
    (hWinHi : aHi + 3 < 30) (hWinLo : aLo + 3 < 30) :
    MixedGroupSpec [⟨acc, some acc, bHi, aHi⟩, ⟨acc, some acc, bLo, aLo⟩]
      acc bHi aHi aLo := by
  intro rf m n hm hn
  rw [physRun_fixed_acc [⟨acc, some acc, bHi, aHi⟩, ⟨acc, some acc, bLo, aLo⟩]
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
      · exact Or.inr hAccBhi
      · exact Or.inr hAccBlo)
    m n (by omega) hn]
  have h1 := physSlab_vOverlay_high rf acc bHi aHi hBhi hWinHi m n hm hn
  have h2 := physSlab_vOverlay_low rf acc bLo aLo hBlo30 hBlo46 hWinLo m n hm hn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_90_eq :
    pvGroup 90 = [⟨90, some 90, 54, 26⟩, ⟨90, some 90, 38, 18⟩] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_98_eq :
    pvGroup 98 = [⟨98, some 98, 54, 22⟩, ⟨98, some 98, 38, 14⟩] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_122_eq :
    pvGroup 122 = [⟨122, some 122, 54, 26⟩, ⟨122, some 122, 38, 18⟩] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_130_eq :
    pvGroup 130 = [⟨130, some 130, 54, 22⟩, ⟨130, some 130, 38, 14⟩] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_154_eq :
    pvGroup 154 = [⟨154, some 154, 54, 26⟩, ⟨154, some 154, 38, 18⟩] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_162_eq :
    pvGroup 162 = [⟨162, some 162, 54, 22⟩, ⟨162, some 162, 38, 14⟩] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_186_eq :
    pvGroup 186 = [⟨186, some 186, 54, 26⟩, ⟨186, some 186, 38, 18⟩] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pvGroup_194_eq :
    pvGroup 194 = [⟨194, some 194, 54, 22⟩, ⟨194, some 194, 38, 14⟩] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The `(54, 38)` group at `r90` under the V load. -/
theorem pv90V_sum : MixedGroupSpec (pvGroup 90) 90 54 26 18 := by
  intro rf m n hm hn
  rw [pvGroup_90_eq]
  exact pvGroupV_two 90 54 26 38 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The `(54, 38)` group at `r98` under the V load. -/
theorem pv98V_sum : MixedGroupSpec (pvGroup 98) 98 54 22 14 := by
  intro rf m n hm hn
  rw [pvGroup_98_eq]
  exact pvGroupV_two 98 54 22 38 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The `(54, 38)` group at `r122` under the V load. -/
theorem pv122V_sum : MixedGroupSpec (pvGroup 122) 122 54 26 18 := by
  intro rf m n hm hn
  rw [pvGroup_122_eq]
  exact pvGroupV_two 122 54 26 38 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The `(54, 38)` group at `r130` under the V load. -/
theorem pv130V_sum : MixedGroupSpec (pvGroup 130) 130 54 22 14 := by
  intro rf m n hm hn
  rw [pvGroup_130_eq]
  exact pvGroupV_two 130 54 22 38 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The `(54, 38)` group at `r154` under the V load. -/
theorem pv154V_sum : MixedGroupSpec (pvGroup 154) 154 54 26 18 := by
  intro rf m n hm hn
  rw [pvGroup_154_eq]
  exact pvGroupV_two 154 54 26 38 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The `(54, 38)` group at `r162` under the V load. -/
theorem pv162V_sum : MixedGroupSpec (pvGroup 162) 162 54 22 14 := by
  intro rf m n hm hn
  rw [pvGroup_162_eq]
  exact pvGroupV_two 162 54 22 38 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The `(54, 38)` group at `r186` under the V load. -/
theorem pv186V_sum : MixedGroupSpec (pvGroup 186) 186 54 26 18 := by
  intro rf m n hm hn
  rw [pvGroup_186_eq]
  exact pvGroupV_two 186 54 26 38 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The `(54, 38)` group at `r194` under the V load. -/
theorem pv194V_sum : MixedGroupSpec (pvGroup 194) 194 54 22 14 := by
  intro rf m n hm hn
  rw [pvGroup_194_eq]
  exact pvGroupV_two 194 54 22 38 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rf m n hm hn

set_option maxHeartbeats 8000000 in
def PvGroupsVAll : Prop :=
    MixedGroupSpec (pvGroup 74) 74 46 26 18 ∧
    MixedGroupSpec (pvGroup 82) 82 46 22 14 ∧
    MixedGroupSpec (pvGroup 90) 90 54 26 18 ∧
    MixedGroupSpec (pvGroup 98) 98 54 22 14 ∧
    MixedGroupSpec (pvGroup 106) 106 46 26 18 ∧
    MixedGroupSpec (pvGroup 114) 114 46 22 14 ∧
    MixedGroupSpec (pvGroup 122) 122 54 26 18 ∧
    MixedGroupSpec (pvGroup 130) 130 54 22 14 ∧
    MixedGroupSpec (pvGroup 138) 138 46 26 18 ∧
    MixedGroupSpec (pvGroup 146) 146 46 22 14 ∧
    MixedGroupSpec (pvGroup 154) 154 54 26 18 ∧
    MixedGroupSpec (pvGroup 162) 162 54 22 14 ∧
    MixedGroupSpec (pvGroup 170) 170 46 26 18 ∧
    MixedGroupSpec (pvGroup 178) 178 46 22 14 ∧
    MixedGroupSpec (pvGroup 186) 186 54 26 18 ∧
    MixedGroupSpec (pvGroup 194) 194 54 22 14

theorem pvGroupsV_all : PvGroupsVAll :=
  ⟨pv74_mixed_sum, pv82_mixed_sum, pv90V_sum, pv98V_sum, pv106_mixed_sum, pv114_mixed_sum,
   pv122V_sum, pv130V_sum, pv138_mixed_sum, pv146_mixed_sum, pv154V_sum, pv162V_sum,
   pv170_mixed_sum, pv178_mixed_sum, pv186V_sum, pv194V_sum⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv74_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 74 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 74 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 74 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 74).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
        (fun k n' => readB16 rf 46 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_74_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 74 46 26 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 74 30 18 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv82_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 82 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 82 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 82 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 82).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
        (fun k n' => readB16 rf 46 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_82_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 82 46 22 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 82 30 14 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv90_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 90 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 90 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 90 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 90).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
        (fun k n' => readB16 rf 54 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_90_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 90 54 26 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 90 38 18 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv98_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 98 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 98 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 98 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 98).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
        (fun k n' => readB16 rf 54 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_98_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 98 54 22 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 98 38 14 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv106_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 106 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 106 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 106 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 106).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
        (fun k n' => readB16 rf 46 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_106_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 106 46 26 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 106 30 18 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv114_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 114 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 114 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 114 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 114).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
        (fun k n' => readB16 rf 46 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_114_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 114 46 22 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 114 30 14 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv122_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 122 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 122 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 122 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 122).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
        (fun k n' => readB16 rf 54 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_122_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 122 54 26 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 122 38 18 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv130_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 130 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 130 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 130 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 130).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
        (fun k n' => readB16 rf 54 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_130_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 130 54 22 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 130 38 14 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv138_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 138 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 138 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 138 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 138).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
        (fun k n' => readB16 rf 46 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_138_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 138 46 26 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 138 30 18 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv146_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 146 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 146 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 146 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 146).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
        (fun k n' => readB16 rf 46 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_146_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 146 46 22 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 146 30 14 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv154_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 154 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 154 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 154 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 154).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
        (fun k n' => readB16 rf 54 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_154_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 154 54 26 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 154 38 18 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv162_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 162 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 162 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 162 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 162).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
        (fun k n' => readB16 rf 54 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_162_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 162 54 22 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 162 38 14 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv170_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 170 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 170 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 170 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 170).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
        (fun k n' => readB16 rf 46 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_170_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 170 46 26 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 170 30 18 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv178_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 178 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 178 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 178 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 178).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
        (fun k n' => readB16 rf 46 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_178_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 178 46 22 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 178 30 14 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv186_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 186 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 186 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 186 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 186).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
        (fun k n' => readB16 rf 54 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_186_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 186 54 26 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 186 38 18 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem pv194_phaseV (rf : RegFile) (m n : Nat) (hm : m < 4) (hn : n < 8) :
    readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 194 m n =
      readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 194 m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n := by
  rw [pvPhase_sum 194 (by decide) _ m n (by omega) hn]
  have hsum : ((pvGroup 194).map (fun d =>
        physSlab (vOverlay (pRunReg rf prefillPWordMoveList)) d m n)).sum =
      dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
        (fun k n' => readB16 rf 54 k n') m n +
      (dpasSlab 16
        (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
        (fun _ _ => 128) m n + 0) := by
    rw [pvGroup_194_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [physSlab_vOverlay_high rf 194 54 22 (by decide) (by decide) m n hm hn,
        physSlab_vOverlay_low rf 194 38 14 (by decide) (by decide) (by decide)
          m n hm hn]
  rw [hsum]
  bv_omega

/-- Every PV accumulator after the whole phase, under the V load. -/
def PvPhaseVAll : Prop :=
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 74 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 74 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 82 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 82 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 90 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 90 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 98 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 98 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 106 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 106 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 114 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 114 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 122 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 122 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 130 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 130 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 138 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 138 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 146 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 146 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 154 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 154 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 162 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 162 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 170 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 170 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 178 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 178 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 46 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 186 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 186 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 26 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 18 m' k)
          (fun _ _ => 128) m n) ∧
    (∀ (rf : RegFile) (m n : Nat), m < 4 → n < 8 →
      readTileC (physRun pvDpas (vOverlay (pRunReg rf prefillPWordMoveList))) 194 m n =
        readTileC (vOverlay (pRunReg rf prefillPWordMoveList)) 194 m n +
          dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 22 m' k)
          (fun k n' => readB16 rf 54 k n') m n +
        dpasSlab 16
          (fun k m' => readA16 (pRunReg rf prefillPWordMoveList) 14 m' k)
          (fun _ _ => 128) m n)

theorem pvPhaseV_all : PvPhaseVAll :=
  ⟨pv74_phaseV, pv82_phaseV, pv90_phaseV, pv98_phaseV, pv106_phaseV, pv114_phaseV, pv122_phaseV,
   pv130_phaseV, pv138_phaseV, pv146_phaseV, pv154_phaseV, pv162_phaseV, pv170_phaseV,
   pv178_phaseV, pv186_phaseV, pv194_phaseV⟩

end IntelGpu
