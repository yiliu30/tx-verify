-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaPvMixed

@[expose] public section

/-!
# The whole PV phase as sixteen independent accumulators

`pvDpas` lists all 32 PV atoms in program order. Their accumulators are the
sixteen bases of `pvAccs`, every source window lies below `r74`, and the
accumulator windows are pairwise disjoint. Hence running the whole phase
leaves each accumulator equal to its initial block plus the slabs of its own
group: atoms of other groups never write this tile and never read a word
that a step of this group writes.

The main argument is a filtered-run lemma. If `P` selects exactly the atoms
of accumulator `a`, then `physRun l` and `physRun (l.filter P)` agree on
tile `a`, provided the two starting states agree below `r74` and on tile
`a`.
-/

namespace IntelGpu

/-- Two register files agree on every word below register `b`. -/
def AgreeBelow (rf₁ rf₂ : RegFile) (b : Nat) : Prop :=
  ∀ r e, r < b → rf₁ r e = rf₂ r e

theorem agreeBelow_refl (rf : RegFile) (b : Nat) : AgreeBelow rf rf b :=
  fun _ _ _ => rfl

theorem readA16_agreeBelow {rf₁ rf₂ : RegFile} {b : Nat} (h : AgreeBelow rf₁ rf₂ b)
    (base m k : Nat) (hb : base + m < b) :
    readA16 rf₁ base m k = readA16 rf₂ base m k := by
  unfold readA16
  exact congrArg (fun w => bf16Half w k) (h (base + m) (k / 2) hb)

theorem readB16_agreeBelow {rf₁ rf₂ : RegFile} {b : Nat} (h : AgreeBelow rf₁ rf₂ b)
    (base k n : Nat) (hb : base + n < b) :
    readB16 rf₁ base k n = readB16 rf₂ base k n := by
  unfold readB16
  exact congrArg (fun w => bf16Half w k) (h (base + n) (k / 2) hb)

/-- A slab only reads words below `r74`, so agreement there is enough. -/
theorem physSlab_agreeBelow {rf₁ rf₂ : RegFile} {b : Nat} (h : AgreeBelow rf₁ rf₂ b)
    (d : FmhaDpas) (hA : d.srcA + 8 ≤ b) (hB : d.srcB + 8 ≤ b)
    (m n : Nat) (hm : m < 8) (hn : n < 8) :
    physSlab rf₁ d m n = physSlab rf₂ d m n := by
  unfold physSlab
  refine dpasSlab_congr 16 _ _ _ _ m n ?_ ?_
  · intro k _
    exact readA16_agreeBelow h d.srcA m k (by omega)
  · intro k _
    exact readB16_agreeBelow h d.srcB k n (by omega)

/-- A step whose accumulator lies at or above `b` keeps agreement below `b`. -/
theorem physStep_agreeBelow {rf₁ rf₂ : RegFile} (d : FmhaDpas) {b : Nat}
    (h : AgreeBelow rf₁ rf₂ b) (hacc : b ≤ d.acc0) :
    AgreeBelow (physStep rf₁ d) (physStep rf₂ d) b := by
  intro r e hr
  have hnot : ¬ inTileC d.acc0 r e := by unfold inTileC; omega
  rw [physStep_frame rf₁ d r e hnot, physStep_frame rf₂ d r e hnot]
  exact h r e hr

/-- A step of tile `a` keeps agreement on tile `a`. -/
theorem physStep_readTileC_same {rf₁ rf₂ : RegFile} (d : FmhaDpas) (a b : Nat)
    (hacc : d.acc0 = a) (h : AgreeBelow rf₁ rf₂ b) (hA : d.srcA + 8 ≤ b)
    (hB : d.srcB + 8 ≤ b)
    (htile : ∀ m n, m < 8 → n < 8 → readTileC rf₁ a m n = readTileC rf₂ a m n) :
    ∀ m n, m < 8 → n < 8 →
      readTileC (physStep rf₁ d) a m n = readTileC (physStep rf₂ d) a m n := by
  intro m n hm hn
  have ht : readTileC rf₁ d.acc0 m n = readTileC rf₂ d.acc0 m n := by
    rw [hacc]
    exact htile m n hm hn
  have hs : physSlab rf₁ d m n = physSlab rf₂ d m n :=
    physSlab_agreeBelow h d hA hB m n hm hn
  rw [← hacc, physStep_acc0 rf₁ d m n hm hn, physStep_acc0 rf₂ d m n hm hn, ht, hs]

/-- A step of a disjoint tile keeps agreement on tile `a`. -/
theorem physStep_readTileC_other {rf₁ rf₂ : RegFile} (d : FmhaDpas) (a : Nat)
    (hdisj : TileCDisjoint a d.acc0)
    (htile : ∀ m n, m < 8 → n < 8 → readTileC rf₁ a m n = readTileC rf₂ a m n) :
    ∀ m n, m < 8 → n < 8 →
      readTileC (physStep rf₁ d) a m n = readTileC (physStep rf₂ d) a m n := by
  intro m n hm hn
  unfold physStep
  rw [readTileC_writeTileC_of_disjoint rf₁ a d.acc0 _ hdisj m n hm hn,
    readTileC_writeTileC_of_disjoint rf₂ a d.acc0 _ hdisj m n hm hn]
  exact htile m n hm hn

theorem tileCDisjoint_of_case {a b : Nat} (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    TileCDisjoint a b := by
  intro r e hr
  unfold inTileC at hr
  omega

/-- Every atom of the list reads only words below `r74`. -/
def PvSourceOk (l : List FmhaDpas) : Prop :=
  ∀ d ∈ l, d.srcA + 8 ≤ 74 ∧ d.srcB + 8 ≤ 74

/-- Every atom of the list writes a disjoint accumulator at or above `r74`. -/
def PvAccOk (l : List FmhaDpas) (a : Nat) : Prop :=
  (∀ d ∈ l, 74 ≤ d.acc0) ∧ (∀ d ∈ l, d.acc0 ≠ a → TileCDisjoint a d.acc0)

set_option maxHeartbeats 8000000 in
/-- A run of the whole list and a run of the selected atoms agree on the
selected tile. -/
theorem readTileC_physRun_filter (l : List FmhaDpas) (P : FmhaDpas → Bool) (a : Nat)
    (hP : ∀ d, P d = true → d.acc0 = a)
    (hPn : ∀ d, P d = false → d.acc0 ≠ a)
    (hsrc : PvSourceOk l) (hacc : PvAccOk l a) :
    ∀ (rf₁ rf₂ : RegFile), AgreeBelow rf₁ rf₂ 74 →
      (∀ m n, m < 8 → n < 8 → readTileC rf₁ a m n = readTileC rf₂ a m n) →
      ∀ m n, m < 8 → n < 8 →
        readTileC (physRun l rf₁) a m n =
          readTileC (physRun (l.filter P) rf₂) a m n := by
  induction l with
  | nil =>
      intro rf₁ rf₂ _ htile m n hm hn
      simpa [physRun] using htile m n hm hn
  | cons d ds ih =>
      intro rf₁ rf₂ hbelow htile m n hm hn
      have hsrc' : PvSourceOk ds := fun e he => hsrc e (List.mem_cons_of_mem d he)
      have hacc' : PvAccOk ds a :=
        ⟨fun e he => hacc.1 e (List.mem_cons_of_mem d he),
         fun e he => hacc.2 e (List.mem_cons_of_mem d he)⟩
      have hdSrc : d.srcA + 8 ≤ 74 ∧ d.srcB + 8 ≤ 74 := hsrc d (by simp)
      have hdAcc : 74 ≤ d.acc0 := hacc.1 d (by simp)
      cases hPd : P d with
      | true =>
          have hde : d.acc0 = a := hP d hPd
          rw [physRun, List.foldl_cons, List.filter_cons_of_pos hPd, physRun, List.foldl_cons]
          exact ih hsrc' hacc' (physStep rf₁ d) (physStep rf₂ d)
            (physStep_agreeBelow d hbelow (by omega))
            (physStep_readTileC_same d a 74 hde hbelow hdSrc.1 hdSrc.2 htile) m n hm hn
      | false =>
          have hdne : d.acc0 ≠ a := hPn d hPd
          have hbelow' : AgreeBelow (physStep rf₁ d) rf₂ 74 := by
            intro r e hr
            rw [physStep_frame rf₁ d r e (by unfold inTileC; omega)]
            exact hbelow r e hr
          have htile' : ∀ m n, m < 8 → n < 8 →
              readTileC (physStep rf₁ d) a m n = readTileC rf₂ a m n := by
            intro m n hm' hn'
            unfold physStep
            rw [readTileC_writeTileC_of_disjoint rf₁ a d.acc0 _
              (hacc.2 d (by simp) hdne) m n hm' hn']
            exact htile m n hm' hn'
          rw [physRun, List.foldl_cons, List.filter_cons_of_neg (by rw [hPd]; decide)]
          exact ih hsrc' hacc' (physStep rf₁ d) rf₂ hbelow' htile' m n hm hn

set_option maxRecDepth 1000000 in
theorem pvDpas_src_lt74 :
    pvDpas.all (fun d => d.srcA + 8 ≤ 74 && d.srcB + 8 ≤ 74) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem pvDpas_acc_ge74 : pvDpas.all (fun d => 74 ≤ d.acc0) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- The census bases, spelled out. -/
theorem pvAccs_cases (a : Nat) (ha : a ∈ pvAccs) :
    a = 74 ∨ a = 82 ∨ a = 90 ∨ a = 98 ∨ a = 106 ∨ a = 114 ∨ a = 122 ∨
      a = 130 ∨ a = 138 ∨ a = 146 ∨ a = 154 ∨ a = 162 ∨ a = 170 ∨ a = 178 ∨
      a = 186 ∨ a = 194 := by
  simpa [pvAccs] using ha

/-- The sixteen accumulator windows are pairwise disjoint. -/
theorem pvAccs_disjoint (a b : Nat) (ha : a ∈ pvAccs) (hb : b ∈ pvAccs) (hne : a ≠ b) :
    TileCDisjoint a b := by
  have ha' := pvAccs_cases a ha
  have hb' := pvAccs_cases b hb
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | exact tileCDisjoint_of_case (by omega)

set_option maxRecDepth 1000000 in
theorem pvAccs_ge74 : pvAccs.all (fun a => 74 ≤ a) = true := by
  decide

theorem pvDpas_sourceOk : PvSourceOk pvDpas := by
  intro d hd
  have h := (List.all_eq_true.mp pvDpas_src_lt74) d hd
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

theorem pvDpas_accOk (a : Nat) (ha : a ∈ pvAccs) : PvAccOk pvDpas a := by
  constructor
  · intro d hd
    exact of_decide_eq_true ((List.all_eq_true.mp pvDpas_acc_ge74) d hd)
  · intro d hd hne
    have hmem : d.acc0 ∈ pvAccs :=
      of_decide_eq_true ((List.all_eq_true.mp pvDpas_accs_mem) d hd)
    exact pvAccs_disjoint a d.acc0 ha hmem (fun h => hne h.symm)

set_option maxHeartbeats 8000000 in
/-- The physical slab sum of one census group. -/
theorem pvGroup_physRun_sum_of_mem (a : Nat) (ha : a ∈ pvAccs) (rf : RegFile)
    (m n : Nat) (hm : m < 8) (hn : n < 8) :
    readTileC (physRun (pvGroup a) rf) a m n =
      readTileC rf a m n + ((pvGroup a).map (fun d => physSlab rf d m n)).sum := by
  have h := (List.all_eq_true.mp pvAccs_ok) a ha
  simp only [Bool.and_eq_true] at h
  refine physRun_fixed_acc (pvGroup a) rf a ?_ ?_ ?_ m n hm hn
  · intro d hd
    have := (List.mem_filter.mp hd).2
    simpa using this
  · intro d hd
    have h' := (List.all_eq_true.mp h.2) d hd
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h'
    simpa using h'.1
  · intro d hd
    have h' := (List.all_eq_true.mp h.2) d hd
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h'
    simpa using h'.2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- Every PV accumulator after the whole phase is its initial block plus the
slabs of its own group. -/
theorem pvPhase_sum (a : Nat) (ha : a ∈ pvAccs) (rf : RegFile) (m n : Nat)
    (hm : m < 8) (hn : n < 8) :
    readTileC (physRun pvDpas rf) a m n =
      readTileC rf a m n + ((pvGroup a).map (fun d => physSlab rf d m n)).sum := by
  have hfilter := readTileC_physRun_filter pvDpas (fun d => d.acc0 = a) a
    (fun d hd => of_decide_eq_true hd)
    (fun d hd => of_decide_eq_false hd)
    pvDpas_sourceOk (pvDpas_accOk a ha)
    rf rf (agreeBelow_refl rf 74) (fun _ _ _ _ => rfl) m n hm hn
  rw [hfilter]
  exact pvGroup_physRun_sum_of_mem a ha rf m n hm hn

end IntelGpu
