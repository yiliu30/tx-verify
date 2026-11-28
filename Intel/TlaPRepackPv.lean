-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackA
public import Intel.TlaFmhaPv

@[expose] public section

/-!
# The first PV atom over the repacked A window

`Intel/TlaPRepackA.lean` reads the repacked dwords through `readA16`. This
module lifts that bridge to a whole physical slab and instantiates it at the
first PV atom of the prefill dump, `dpas.8x8 r98 r54 r22` (PC 1492):

* the A slab reads the repacked window based at `r22`;
* the B slab reads `r54`, which the repack does not touch (all destinations
  are at most `r30`);
* the A entries are the packed table dwords from the word-level trace.
-/

namespace IntelGpu

/-- The first PV atom of the prefill dump. -/
def pvFirst : FmhaDpas := ⟨98, some 98, 54, 22⟩

set_option maxRecDepth 1000000 in
theorem pvFirst_head : pvDpas.head? = some pvFirst := by
  decide

set_option maxRecDepth 1000000 in
theorem pvFirst_mem : pvFirst ∈ pvDpas := by
  decide

set_option maxRecDepth 1000000 in
/-- Every repack destination is at most `r29` (writing `r29` and `r30`). -/
theorem prefillPWordMoveList_dst_le :
    prefillPWordMoveList.all (fun m => m.dst ≤ 29) = true := by
  decide

/-- A block whose destinations all lie below `r` leaves word `(r, e)` alone. -/
theorem pRunReg_frame (rf : RegFile) (ms : List PWordMove) (r e : Nat)
    (h : ∀ m ∈ ms, r < m.dst ∨ m.dst + 2 ≤ r) :
    pRunReg rf ms r e = rf r e := by
  induction ms generalizing rf with
  | nil => rfl
  | cons m ms ih =>
      simp only [pRunReg]
      rw [ih]
      · unfold pMoveReg
        have hm : r < m.dst ∨ m.dst + 2 ≤ r := h m (by simp)
        have hnot : ¬ (m.dst ≤ r ∧ r < m.dst + 2 ∧ e < 8) := by omega
        simp [hnot]
      · intro j hj
        exact h j (by simp [hj])

/-- The repack leaves the V window at `r54` unchanged. -/
theorem readB16_pRunReg_frame (rf : RegFile) (b k n : Nat) (hb : 31 ≤ b) :
    readB16 (pRunReg rf prefillPWordMoveList) b k n = readB16 rf b k n := by
  unfold readB16
  rw [pRunReg_frame rf prefillPWordMoveList (b + n) (k / 2)]
  intro m hm
  have hd : m.dst ≤ 29 := by
    have := (List.all_eq_true.mp prefillPWordMoveList_dst_le) m hm
    simpa using this
  omega

/-- A physical slab whose A row lies in `r14..r30` and whose B base lies
above the repack reads the repacked A dwords and the original B window. -/
theorem physSlab_pRunReg (rf : RegFile) (d : FmhaDpas) (m n : Nat)
    (hlo : 14 ≤ d.srcA + m) (hhi : d.srcA + m ≤ 30) (hB : 31 ≤ d.srcB) :
    physSlab (pRunReg rf prefillPWordMoveList) d m n =
      dpasSlab 16
        (fun k m' => bf16Half (pRepackDword rf (8 * (d.srcA + m' - 14) + k / 2)) k)
        (fun k n' => readB16 rf d.srcB k n') m n := by
  unfold physSlab
  apply dpasSlab_congr 16 _ _ _ _ m n
  · intro k hk
    exact readA16_pRunReg rf d.srcA m k hlo hhi hk
  · intro k hk
    exact readB16_pRunReg_frame rf d.srcB k n hB

/-- The first PV atom's physical slab over the repacked A window. -/
theorem pvFirst_physSlab (rf : RegFile) (m n : Nat) (hm : m < 8) (hn : n < 8) :
    physSlab (pRunReg rf prefillPWordMoveList) pvFirst m n =
      dpasSlab 16
        (fun k m' => bf16Half (pRepackDword rf (8 * (22 + m' - 14) + k / 2)) k)
        (fun k n' => readB16 rf 54 k n') m n := by
  unfold pvFirst
  exact physSlab_pRunReg rf ⟨98, some 98, 54, 22⟩ m n
    (by show 14 ≤ 22 + m; omega)
    (by show 22 + m ≤ 30; omega)
    (by show 31 ≤ 54; decide)

/-- The same slab with the A entries expanded to the packed table words. -/
theorem pvFirst_physSlab_table (rf : RegFile) (m n : Nat) (hm : m < 8) (hn : n < 8) :
    physSlab (pRunReg rf prefillPWordMoveList) pvFirst m n =
      dpasSlab 16
        (fun k m' => bf16Half (packBf16Words
          (gWordAt rf (prefillPvATrace.getD (2 * (8 * (22 + m' - 14) + k / 2)) 0))
          (gWordAt rf (prefillPvATrace.getD
            (2 * (8 * (22 + m' - 14) + k / 2) + 1) 0))) k)
        (fun k n' => readB16 rf 54 k n') m n := by
  rw [pvFirst_physSlab rf m n hm hn]
  apply dpasSlab_congr 16 _ _ _ _ m n
  · intro k hk
    have hd : 8 * (22 + m - 14) + k / 2 < 136 := by omega
    rw [pRepackDword_eq rf _ hd]
  · intro k hk
    rfl

end IntelGpu
