-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32PVRow

@[expose] public section

/-!
# Epilogue reciprocal gluing

The epilogue scales the PV row output by the reciprocal of the softmax
denominator. One row of MUFU reciprocal noise plus the PV row budget
compose into the epilogue output error via the
product-of-approximations lemma.
-/

namespace IntelGpu

/-- The epilogue-scaled output error: one reciprocal budget and the PV
row budget compose through the product-of-approximations lemma. -/
theorem pvRow_epilogue_error (m : MufuModel) (hm : m.Spec) (L : Rat)
    (hL : ExpLip m L) (s : Word) (hs : m.toRat s ≠ 0) (A B : Rat)
    (hA0 : 0 ≤ A) (hB : (m.invRef (m.toRat s)).abs ≤ B)
    (l : List (Word × Rat × Rat × (Word × Word)))
    (h : PvRowTermwise m s L A B l) :
    (m.toRat (m.invFun s) * pvRowSig l -
        m.invRef (m.toRat s) * pvRowEx m s l).abs ≤
      m.invErr * (pvRowEx m s l).abs +
        (m.toRat (m.invFun s)).abs * pvRowBud m L A B l := by
  have hrow := pvRow_bound m hm L hL s hs A B hA0 hB l h
  have hy : (pvRowSig l - pvRowEx m s l).abs ≤ pvRowBud m L A B l :=
    rat_abs_le_of_bounds hrow.1 (by simpa [Rat.neg_sub] using hrow.2)
  have hr : (m.toRat (m.invFun s) - m.invRef (m.toRat s)).abs ≤ m.invErr :=
    hm.2.1 s hs
  have hi0 : 0 ≤ m.invErr := Rat.le_trans (rat_abs_nonneg _) hr
  exact rat_abs_mul_error hr hy Rat.le_refl Rat.le_refl hi0 (rat_abs_nonneg _)


end IntelGpu
