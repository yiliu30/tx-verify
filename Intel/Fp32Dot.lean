-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SumError
public import Intel.Fp32ValueError

@[expose] public section

/-!
# Dot-product half-ulp bound

The QK-style dot product: each term is a normal-operand product with its
half-ulp budget, and `ratSum_error` sums the budgets. The approximate
dot-product sum is within the summed half-ulps of the exact sum.
-/

namespace IntelGpu

/-- The per-term side conditions of the normal half-ulp product law. -/
def WordPairOk (p : Word × Word) : Prop :=
  127 ≤ f32Exp p.1 + f32Exp p.2 ∧
    1 ≤ fp32MulExp p.1 p.2 ∧ fp32MulExp p.1 p.2 ≤ 254

/-- The modelled product values of a word-pair list. -/
def fp32DotSignal (pairs : List (Word × Word)) : List Rat :=
  pairs.map fun p => f32Value (fp32Mul p.1 p.2)

/-- The exact product values of a word-pair list. -/
def fp32DotExact (pairs : List (Word × Word)) : List Rat :=
  pairs.map fun p => f32Value p.1 * f32Value p.2

/-- The per-term half-ulp budgets of a word-pair list. -/
def fp32DotBudget (pairs : List (Word × Word)) : List Rat :=
  pairs.map fun p => f32HalfUlp (fp32Mul p.1 p.2)

/-- Termwise budgets from the product half-ulp law. -/
theorem fp32Dot_termwise : ∀ (pairs : List (Word × Word)),
    (∀ p ∈ pairs, WordPairOk p) →
    RatTermwise (fp32DotSignal pairs) (fp32DotExact pairs) (fp32DotBudget pairs)
  | [], _ => trivial
  | p :: ps, h => by
    have hp : WordPairOk p := h p (by simp)
    have hrest : ∀ q ∈ ps, WordPairOk q := fun q hq => h q (by simp [hq])
    obtain ⟨h1, h2⟩ := f32Value_fp32Mul_halfUlp p.1 p.2 hp.1 hp.2.1 hp.2.2
    exact ⟨h1, h2, fp32Dot_termwise ps hrest⟩

/-- The dot-product sum is within the summed half-ulps of the exact sum. -/
theorem fp32Dot_sum_halfUlp (pairs : List (Word × Word))
    (h : ∀ p ∈ pairs, WordPairOk p) :
    ratSum (fp32DotSignal pairs) - ratSum (fp32DotExact pairs) ≤
        ratSum (fp32DotBudget pairs) ∧
      ratSum (fp32DotExact pairs) - ratSum (fp32DotSignal pairs) ≤
        ratSum (fp32DotBudget pairs) :=
  ratSum_error _ _ _ (fp32Dot_termwise pairs h)


end IntelGpu
