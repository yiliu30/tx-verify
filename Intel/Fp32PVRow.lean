-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32PVTotal

@[expose] public section

/-!
# End-to-end PV row bound

Lift the PV term bound to a row: each term carries its exp input, exact
score, score budget and PV word pair. The per-term bounds sum into a
row-level budget for the signed PV output.
-/

namespace IntelGpu

/-- The PV signal of a word pair. -/
def pvSig (p : Word × Word) : Rat :=
  f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2)

/-- The exp-exact PV term. -/
def pvEx (m : MufuModel) (s : Word) (sigma : Rat) (p : Word × Word) : Rat :=
  m.expRef sigma * m.invRef (m.toRat s) * f32ClassValue p.2

/-- The total per-term budget. -/
def pvBud (m : MufuModel) (L : Rat) (A B d : Rat) (p : Word × Word) : Rat :=
  (if f32IsSubnormal p.1 then 0 else f32HalfUlp (fp32Mul p.1 p.2)) +
    ((m.expErr + L * d) * B + A * m.invErr) * (f32ClassValue p.2).abs

/-- Row terms: exp input, exact score, score budget, PV word pair. -/
def pvRowSig : List (Word × Rat × Rat × (Word × Word)) → Rat
  | [] => 0
  | (_, _, _, p) :: rest => pvSig p + pvRowSig rest

def pvRowEx (m : MufuModel) (s : Word) :
    List (Word × Rat × Rat × (Word × Word)) → Rat
  | [] => 0
  | (_, sigma, _, p) :: rest => pvEx m s sigma p + pvRowEx m s rest

def pvRowBud (m : MufuModel) (L : Rat) (A B : Rat) :
    List (Word × Rat × Rat × (Word × Word)) → Rat
  | [] => 0
  | (_, _, d, p) :: rest => pvBud m L A B d p + pvRowBud m L A B rest

/-- Termwise PV-row facts. -/
def PvRowTermwise (m : MufuModel) (s : Word) (L : Rat) (A B : Rat) :
    List (Word × Rat × Rat × (Word × Word)) → Prop
  | [] => True
  | (x, sigma, d, p) :: rest =>
      (m.toRat x - sigma).abs ≤ d ∧ 0 ≤ d ∧ PVTermOk p ∧
      (m.toRat (m.expFun x)).abs ≤ A ∧
      f32ClassValue (f32FlushSub p.1) = m.toRat (m.expFun x) * m.toRat (m.invFun s) ∧
      PvRowTermwise m s L A B rest

/-- The whole PV row is within the summed budgets of the exp-exact row. -/
theorem pvRow_bound (m : MufuModel) (hm : m.Spec) (L : Rat) (hL : ExpLip m L)
    (s : Word) (hs : m.toRat s ≠ 0) (A B : Rat) (hA0 : 0 ≤ A)
    (hB : (m.invRef (m.toRat s)).abs ≤ B) :
    ∀ (l : List (Word × Rat × Rat × (Word × Word))),
    PvRowTermwise m s L A B l →
    pvRowSig l - pvRowEx m s l ≤ pvRowBud m L A B l ∧
      pvRowEx m s l - pvRowSig l ≤ pvRowBud m L A B l
  | [], _ => by
    constructor <;>
      (show (0 : Rat) - 0 ≤ 0
       rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
       exact Rat.le_refl)
  | (x, sigma, d, p) :: rest, h => by
    obtain ⟨hscore, hd0, hok, hAx, hrep, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := pvRow_bound m hm L hL s hs A B hA0 hB rest hrest
    have hterm := pv_term_total m hm L hL x sigma d hd0 hscore s hs A B hA0
      hAx hB p hok hrep
    have htwo := rat_abs_le_two_sided hterm
    constructor
    · show pvSig p + pvRowSig rest - (pvEx m s sigma p + pvRowEx m s rest) ≤
        pvBud m L A B d p + pvRowBud m L A B rest
      rw [rat_add_sub_add]
      exact rat_add_le_add htwo.1 ih1
    · show pvEx m s sigma p + pvRowEx m s rest - (pvSig p + pvRowSig rest) ≤
        pvBud m L A B d p + pvRowBud m L A B rest
      rw [rat_add_sub_add]
      have hrev : pvEx m s sigma p - pvSig p ≤ pvBud m L A B d p := by
        rw [← Rat.neg_sub (pvSig p) (pvEx m s sigma p)]
        exact htwo.2
      exact rat_add_le_add hrev ih2


end IntelGpu
