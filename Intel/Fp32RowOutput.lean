-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32ScoreExp

@[expose] public section

/-!
# End-to-end attention row output bound

Assemble the chain: score budgets propagate through the exp
(`expErr + L*dsig`), the exp and reciprocal budgets compose into weight
budgets `(expErr + L*dsig)*B + A*invErr`, and the weighted sums with the
value magnitudes differ by at most the budget-weighted sum.
-/

namespace IntelGpu

/-- Termwise weight budgets are also weighted-termwise when the magnitudes
are nonnegative and the lists have matching lengths. -/
theorem ratWeightedTermwise_of_termwise : ∀ (ws ws0 ds vs : List Rat),
    RatTermwise ws ws0 ds → (∀ v ∈ vs, 0 ≤ v) → vs.length = ws.length →
    RatWeightedTermwise ws ws0 ds vs
  | x :: xs, y :: ys, d :: ds, v :: vs, h, hv, hlen => by
    obtain ⟨h1, h2, hrest⟩ := h
    have hv1 : 0 ≤ v := hv v (by simp)
    have hrest' := ratWeightedTermwise_of_termwise xs ys ds vs hrest
      (fun w hw => hv w (by simp [hw])) (by simpa using hlen)
    exact ⟨h1, h2, hv1, hrest'⟩
  | [], [], [], [], _, _, _ => trivial
  | [], [], [], _ :: _, _, _, hlen => by simp at hlen
  | [], [], _ :: _, _, h, _, _ => by simp [RatTermwise] at h
  | [], _ :: _, _, _, h, _, _ => by simp [RatTermwise] at h
  | _ :: _, [], _, _, h, _, _ => by simp [RatTermwise] at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp [RatTermwise] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, hlen => by simp at hlen

/-- Termwise weight budgets from the score budgets. -/
theorem mufu_row_weight_termwise (m : MufuModel) (hm : m.Spec) (L : Rat)
    (hL : ExpLip m L) (s : Word) (hs : m.toRat s ≠ 0) (A B : Rat)
    (hA0 : 0 ≤ A) (hB : (m.invRef (m.toRat s)).abs ≤ B) :
    ∀ (xs : List Word) (sigmas dsigs : List Rat),
    RatTermwise (xs.map m.toRat) sigmas dsigs →
    (∀ d ∈ dsigs, 0 ≤ d) →
    (∀ x ∈ xs, (m.toRat (m.expFun x)).abs ≤ A) →
    RatTermwise
      (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s))
      (sigmas.map fun sg => m.expRef sg * m.invRef (m.toRat s))
      (dsigs.map fun d => (m.expErr + L * d) * B + A * m.invErr)
  | [], [], [], _, _, _ => trivial
  | [], [], _ :: _, h, _, _ => by simp [RatTermwise] at h
  | [], _ :: _, _, h, _, _ => by simp [RatTermwise] at h
  | _ :: _, [], _, h, _, _ => by simp [RatTermwise] at h
  | x :: xs, sg :: ss, d :: ds, h, hd0, hA => by
    obtain ⟨h1, h2, hrest⟩ := h
    have hd0x : 0 ≤ d := hd0 d (by simp)
    have hArest : ∀ y ∈ xs, (m.toRat (m.expFun y)).abs ≤ A :=
      fun y hy => hA y (by simp [hy])
    have hAx : (m.toRat (m.expFun x)).abs ≤ A := hA x (by simp)
    have hscore : (m.toRat x - sg).abs ≤ d :=
      rat_abs_le_of_bounds h1 (by simpa [Rat.neg_sub] using h2)
    have hexp := mufu_exp_error m hm L hL x sg d hscore
    have he0 : 0 ≤ m.expErr := Rat.le_trans (rat_abs_nonneg _) (hm.1 0)
    have hda0 : 0 ≤ m.expErr + L * d :=
      Rat.add_nonneg he0 (Rat.mul_nonneg hL.1 hd0x)
    have hwidth : (m.toRat (m.expFun x) * m.toRat (m.invFun s) -
        m.expRef sg * m.invRef (m.toRat s)).abs ≤
        (m.expErr + L * d) * B + A * m.invErr :=
      rat_abs_mul_error hexp (hm.2.1 s hs) hAx hB hda0 hA0
    have htwo := rat_abs_le_two_sided hwidth
    refine ⟨htwo.1, ?_, mufu_row_weight_termwise m hm L hL s hs A B hA0 hB
      xs ss ds hrest (fun e he => hd0 e (by simp [he])) hArest⟩
    simpa [Rat.neg_sub] using htwo.2

/-- The end-to-end attention row output bound: the model and exp-exact
weighted sums differ by at most the budget-weighted sum. -/
theorem mufu_row_output_error (m : MufuModel) (hm : m.Spec) (L : Rat)
    (hL : ExpLip m L) (s : Word) (hs : m.toRat s ≠ 0) (A B : Rat)
    (hA0 : 0 ≤ A) (hB : (m.invRef (m.toRat s)).abs ≤ B)
    (xs : List Word) (sigmas dsigs vs : List Rat)
    (hscore : RatTermwise (xs.map m.toRat) sigmas dsigs)
    (hd0 : ∀ d ∈ dsigs, 0 ≤ d)
    (hA : ∀ x ∈ xs, (m.toRat (m.expFun x)).abs ≤ A)
    (hv : ∀ v ∈ vs, 0 ≤ v) (hlen : vs.length = xs.length) :
    ratMulSum (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s)) vs -
        ratMulSum (sigmas.map fun sg => m.expRef sg * m.invRef (m.toRat s)) vs ≤
      ratMulSum (dsigs.map fun d => (m.expErr + L * d) * B + A * m.invErr) vs ∧
      ratMulSum (sigmas.map fun sg => m.expRef sg * m.invRef (m.toRat s)) vs -
        ratMulSum (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s)) vs ≤
      ratMulSum (dsigs.map fun d => (m.expErr + L * d) * B + A * m.invErr) vs := by
  have hw := mufu_row_weight_termwise m hm L hL s hs A B hA0 hB xs sigmas dsigs
    hscore hd0 hA
  have hwt := ratWeightedTermwise_of_termwise _ _ _ vs hw hv (by
    simpa using hlen)
  exact ratMulSum_error _ _ _ vs hwt


end IntelGpu
