-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32RowOutput
public import Intel.Fp32Dot

@[expose] public section

/-!
# QK-fed attention row bound

Feed the concrete QK dot-product budgets into the row assembly: each
key's score word is the modelled dot-product sum, and the per-key budget
is the summed half-ulps of its operand pairs.
-/

namespace IntelGpu

theorem ratSum_nonneg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ ratSum l := by
  induction l with
  | nil =>
    show (0 : Rat) ≤ 0
    exact Rat.le_refl
  | cons x xs ih =>
    rw [ratSum]
    exact Rat.add_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem f32HalfUlp_nonneg (x : Word) : 0 ≤ f32HalfUlp x := by
  unfold f32HalfUlp
  exact Rat.le_of_lt (Rat.zpow_pos (by decide : (0 : Rat) < 2))

theorem fp32DotBudget_nonneg (pairs : List (Word × Word)) :
    ∀ d ∈ fp32DotBudget pairs, 0 ≤ d := by
  intro d hd
  unfold fp32DotBudget at hd
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd
  exact f32HalfUlp_nonneg _


/-- The score words of the row entries. -/
def qkScoreWords (rows : List (Word × List (Word × Word))) : List Word := rows.map Prod.fst

/-- The exact QK dot-product sums of the row entries. -/
def qkSigmas (rows : List (Word × List (Word × Word))) : List Rat :=
  rows.map fun r => ratSum (fp32DotExact r.2)

/-- The QK dot-product budgets of the row entries. -/
def qkBudgets (rows : List (Word × List (Word × Word))) : List Rat :=
  rows.map fun r => ratSum (fp32DotBudget r.2)

/-- The concrete QK budgets supply the score termwise bounds. -/
theorem qk_score_termwise (m : MufuModel) : ∀ (rows : List (Word × List (Word × Word))),
    (∀ r ∈ rows, ∀ p ∈ r.2, WordPairOk p) →
    (∀ r ∈ rows, m.toRat r.1 = ratSum (fp32DotSignal r.2)) →
    RatTermwise (qkScoreWords rows |>.map m.toRat) (qkSigmas rows)
      (qkBudgets rows)
  | [], _, _ => trivial
  | r :: rs, hok, hval => by
    have hokr := hok r (by simp)
    have hvalr := hval r (by simp)
    have hb := fp32Dot_sum_halfUlp r.2 hokr
    have hrest := qk_score_termwise m rs
      (fun s hs => hok s (by simp [hs])) (fun s hs => hval s (by simp [hs]))
    refine ⟨?_, ?_, hrest⟩
    · rw [hvalr]
      exact hb.1
    · rw [hvalr]
      exact hb.2

/-- The attention row output bound with the concrete QK score budgets. -/
theorem mufu_row_output_of_qk (m : MufuModel) (hm : m.Spec) (L : Rat)
    (hL : ExpLip m L) (s : Word) (hs : m.toRat s ≠ 0) (A B : Rat)
    (hA0 : 0 ≤ A) (hB : (m.invRef (m.toRat s)).abs ≤ B)
    (rows : List (Word × List (Word × Word))) (hok : ∀ r ∈ rows, ∀ p ∈ r.2, WordPairOk p)
    (hval : ∀ r ∈ rows, m.toRat r.1 = ratSum (fp32DotSignal r.2))
    (hA : ∀ x ∈ qkScoreWords rows, (m.toRat (m.expFun x)).abs ≤ A)
    (vs : List Rat) (hv : ∀ v ∈ vs, 0 ≤ v) (hlen : vs.length = rows.length) :
    ratMulSum (qkScoreWords rows |>.map fun x =>
        m.toRat (m.expFun x) * m.toRat (m.invFun s)) vs -
        ratMulSum (qkSigmas rows |>.map fun sg =>
          m.expRef sg * m.invRef (m.toRat s)) vs ≤
      ratMulSum (qkBudgets rows |>.map fun d =>
        (m.expErr + L * d) * B + A * m.invErr) vs ∧
      ratMulSum (qkSigmas rows |>.map fun sg =>
          m.expRef sg * m.invRef (m.toRat s)) vs -
        ratMulSum (qkScoreWords rows |>.map fun x =>
          m.toRat (m.expFun x) * m.toRat (m.invFun s)) vs ≤
      ratMulSum (qkBudgets rows |>.map fun d =>
        (m.expErr + L * d) * B + A * m.invErr) vs := by
  have ht := qk_score_termwise m rows hok hval
  have hd0 : ∀ d ∈ qkBudgets rows, 0 ≤ d := by
    intro d hd
    unfold qkBudgets at hd
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hd
    exact ratSum_nonneg _ (fp32DotBudget_nonneg r.2)
  exact mufu_row_output_error m hm L hL s hs A B hA0 hB (qkScoreWords rows)
    (qkSigmas rows) (qkBudgets rows) vs ht hd0 hA hv (by
      rw [qkScoreWords, List.length_map]
      exact hlen)


end IntelGpu
