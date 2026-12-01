-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32RowOutput
public import Intel.Fp32PV

@[expose] public section

/-!
# End-to-end PV term bound

One PV term from the score to the signed product: the stored weight word
represents the model weight, the softmax chain bounds the weight error by
`(expErr + L*dsig)*B + A*invErr`, the PV product carries its own budget,
and the triangle inequality combines both into the total term error.
-/

namespace IntelGpu

/-- The total error of one PV term against the exp-exact weight. -/
theorem pv_term_total (m : MufuModel) (hm : m.Spec) (L : Rat) (hL : ExpLip m L)
    (x : Word) (sigma dsig : Rat)
    (hdsig0 : 0 ≤ dsig) (hscore : (m.toRat x - sigma).abs ≤ dsig)
    (s : Word) (hs : m.toRat s ≠ 0) (A B : Rat) (hA0 : 0 ≤ A)
    (hAx : (m.toRat (m.expFun x)).abs ≤ A)
    (hB : (m.invRef (m.toRat s)).abs ≤ B)
    (p : Word × Word) (hok : PVTermOk p)
    (hrep : f32ClassValue (f32FlushSub p.1) =
      m.toRat (m.expFun x) * m.toRat (m.invFun s)) :
    (f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2) -
        m.expRef sigma * m.invRef (m.toRat s) * f32ClassValue p.2).abs ≤
      (if f32IsSubnormal p.1 then 0 else f32HalfUlp (fp32Mul p.1 p.2)) +
        ((m.expErr + L * dsig) * B + A * m.invErr) *
          (f32ClassValue p.2).abs := by
  have he0 : 0 ≤ m.expErr := Rat.le_trans (rat_abs_nonneg _) (hm.1 0)
  have hda0 : 0 ≤ m.expErr + L * dsig :=
    Rat.add_nonneg he0 (Rat.mul_nonneg hL.1 hdsig0)
  have hdW : (m.toRat (m.expFun x) - m.expRef sigma).abs ≤
      m.expErr + L * dsig := mufu_exp_error m hm L hL x sigma dsig hscore
  have hwidth : (m.toRat (m.expFun x) * m.toRat (m.invFun s) -
      m.expRef sigma * m.invRef (m.toRat s)).abs ≤
      (m.expErr + L * dsig) * B + A * m.invErr :=
    rat_abs_mul_error hdW (hm.2.1 s hs) hAx hB hda0 hA0
  have hPV := fp32PV_term p hok
  have hPVabs : (f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2) -
      f32ClassValue (f32FlushSub p.1) * f32ClassValue p.2).abs ≤
      (if f32IsSubnormal p.1 then 0 else f32HalfUlp (fp32Mul p.1 p.2)) :=
    rat_abs_le_of_bounds hPV.1 (by simpa [Rat.neg_sub] using hPV.2)
  rw [hrep] at hPVabs
  have hstep : (m.toRat (m.expFun x) * m.toRat (m.invFun s) *
        f32ClassValue p.2 -
        m.expRef sigma * m.invRef (m.toRat s) * f32ClassValue p.2).abs ≤
      ((m.expErr + L * dsig) * B + A * m.invErr) *
        (f32ClassValue p.2).abs := by
    have hsub : m.toRat (m.expFun x) * m.toRat (m.invFun s) * f32ClassValue p.2 -
        m.expRef sigma * m.invRef (m.toRat s) * f32ClassValue p.2 =
        (m.toRat (m.expFun x) * m.toRat (m.invFun s) -
          m.expRef sigma * m.invRef (m.toRat s)) * f32ClassValue p.2 :=
      (rat_sub_mul _ _ _).symm
    rw [hsub, rat_abs_mul]
    exact Rat.mul_le_mul_of_nonneg_right hwidth (rat_abs_nonneg _)
  exact Rat.le_trans
    (rat_abs_sub_le_add
      (f32ClassValue (fp32MulFull (f32FlushSub p.1) p.2))
      (m.toRat (m.expFun x) * m.toRat (m.invFun s) * f32ClassValue p.2)
      (m.expRef sigma * m.invRef (m.toRat s) * f32ClassValue p.2))
    (rat_add_le_add hPVabs hstep)


end IntelGpu
