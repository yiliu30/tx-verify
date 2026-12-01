-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.RatAbs
public import Intel.Fp32PV
public import Intel.TlaMath

@[expose] public section

/-!
# Softmax normalization bound

The softmax weight is an exp approximation times a reciprocal
approximation. Under the `MufuModel` contract the weight error is
`expErr * |r| + |p| * invErr`, and a whole row sums the budgets:
`n * (expErr * B + A * invErr)` for uniform magnitude bounds.
-/

namespace IntelGpu

/-- Under the MUFU contract the normalized weight error is bounded by the
exp and reciprocal budgets. -/
theorem mufu_weight_error (m : MufuModel) (hm : m.Spec) (x s : Word)
    (hs : m.toRat s ≠ 0) (A B : Rat)
    (hA : (m.toRat (m.expFun x)).abs ≤ A)
    (hB : (m.invRef (m.toRat s)).abs ≤ B)
    (he0 : 0 ≤ m.expErr) (hA0 : 0 ≤ A) :
    (m.toRat (m.expFun x) * m.toRat (m.invFun s) -
        m.expRef (m.toRat x) * m.invRef (m.toRat s)).abs ≤
      m.expErr * B + A * m.invErr :=
  rat_abs_mul_error (hm.1 x) (hm.2.1 s hs) hA hB he0 hA0

/-- Sum of a constant budget list. -/
theorem ratSum_replicate : ∀ (n : Nat) (c : Rat),
    ratSum (List.replicate n c) = (n : Rat) * c
  | 0, c => by
    show (0 : Rat) = (0 : Rat) * c
    rw [Rat.zero_mul]
  | n + 1, c => by
    rw [List.replicate_succ, ratSum, ratSum_replicate n c, Rat.natCast_add,
      Rat.add_mul]
    have h1 : ((1 : Nat) : Rat) = 1 := by decide
    rw [h1, Rat.one_mul, Rat.add_comm]

/-- Termwise budgets for a softmax row under uniform magnitude bounds. -/
theorem mufu_softmax_termwise (m : MufuModel) (hm : m.Spec) (s : Word)
    (hs : m.toRat s ≠ 0) (A B : Rat)
    (he0 : 0 ≤ m.expErr) (hA0 : 0 ≤ A)
    (hB : (m.invRef (m.toRat s)).abs ≤ B) : ∀ (xs : List Word),
    (∀ x ∈ xs, (m.toRat (m.expFun x)).abs ≤ A) →
    RatTermwise
      (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s))
      (xs.map fun x => m.expRef (m.toRat x) * m.invRef (m.toRat s))
      (List.replicate xs.length (m.expErr * B + A * m.invErr))
  | [], _ => trivial
  | x :: xs, h => by
    have hx : (m.toRat (m.expFun x)).abs ≤ A := h x (by simp)
    have hrest : ∀ y ∈ xs, (m.toRat (m.expFun y)).abs ≤ A :=
      fun y hy => h y (by simp [hy])
    have hterm := rat_abs_le_two_sided
      (mufu_weight_error m hm x s hs A B hx hB he0 hA0)
    refine ⟨hterm.1, ?_,
      mufu_softmax_termwise m hm s hs A B he0 hA0 hB xs hrest⟩
    simpa [Rat.neg_sub] using hterm.2

/-- The whole softmax row sum is within the summed budgets of the exact
row sum. -/
theorem mufu_softmax_row_error (m : MufuModel) (hm : m.Spec) (s : Word)
    (hs : m.toRat s ≠ 0) (A B : Rat)
    (he0 : 0 ≤ m.expErr) (hA0 : 0 ≤ A)
    (hB : (m.invRef (m.toRat s)).abs ≤ B) (xs : List Word)
    (hx : ∀ x ∈ xs, (m.toRat (m.expFun x)).abs ≤ A) :
    ratSum (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s)) -
        ratSum (xs.map fun x => m.expRef (m.toRat x) * m.invRef (m.toRat s)) ≤
      (xs.length : Rat) * (m.expErr * B + A * m.invErr) ∧
      ratSum (xs.map fun x => m.expRef (m.toRat x) * m.invRef (m.toRat s)) -
        ratSum (xs.map fun x => m.toRat (m.expFun x) * m.toRat (m.invFun s)) ≤
      (xs.length : Rat) * (m.expErr * B + A * m.invErr) := by
  have h := ratSum_error _ _ _
    (mufu_softmax_termwise m hm s hs A B he0 hA0 hB xs hx)
  rw [ratSum_replicate] at h
  exact h


end IntelGpu
