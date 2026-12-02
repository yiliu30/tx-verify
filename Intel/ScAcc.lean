-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.RatAbs

@[expose] public section

/-!
# The scaled-accumulation closed form

The PV phase runs a rolling accumulator: each step scales the
accumulator and adds a slab, `acc := acc * s + d`. This module defines
the fold and proves the closed form
`acc = init * (s1*...*sn) + (d1*(s2*...*sn) + ... + dn)`, the numeric
target of the rescale schedule (stage 525) once composed with the slab
independence (stage 535).
-/

namespace IntelGpu

/-- Product of the step scales. -/
def prodScales : List (Rat × Rat) → Rat
  | [] => 1
  | (s, _) :: rest => s * prodScales rest

/-- The scale-weighted slab sum: step `i`'s slab weighted by the product
of the scales after it. -/
def scaledTerms : List (Rat × Rat) → Rat
  | [] => 0
  | (_, d) :: rest => d * prodScales rest + scaledTerms rest

/-- The rolling accumulator `acc := acc * s + d`. -/
def scaledAcc (init : Rat) : List (Rat × Rat) → Rat
  | [] => init
  | (s, d) :: rest => scaledAcc (init * s + d) rest

theorem scaledAcc_append (init : Rat) (a b : List (Rat × Rat)) :
    scaledAcc init (a ++ b) = scaledAcc (scaledAcc init a) b := by
  induction a generalizing init with
  | nil => rfl
  | cons h rest ih =>
      obtain ⟨s, d⟩ := h
      simp only [List.cons_append, scaledAcc]
      exact ih (init * s + d)

theorem prodScales_append (a b : List (Rat × Rat)) :
    prodScales (a ++ b) = prodScales a * prodScales b := by
  induction a with
  | nil =>
      simp only [List.nil_append, prodScales]
      rw [Rat.one_mul]
  | cons h rest ih =>
      obtain ⟨s, d⟩ := h
      simp only [List.cons_append, prodScales]
      rw [ih, Rat.mul_assoc]

theorem scaledTerms_append (a b : List (Rat × Rat)) :
    scaledTerms (a ++ b) = scaledTerms a * prodScales b + scaledTerms b := by
  induction a with
  | nil =>
      simp only [List.nil_append, scaledTerms]
      rw [Rat.zero_mul, Rat.zero_add]
  | cons h rest ih =>
      obtain ⟨s, d⟩ := h
      simp only [List.cons_append, scaledTerms]
      rw [prodScales_append, ih]
      calc
        d * (prodScales rest * prodScales b) +
            (scaledTerms rest * prodScales b + scaledTerms b)
            = (d * prodScales rest) * prodScales b +
                (scaledTerms rest * prodScales b + scaledTerms b) := by
              rw [Rat.mul_assoc]
        _ = ((d * prodScales rest) * prodScales b +
                scaledTerms rest * prodScales b) + scaledTerms b := by
              rw [Rat.add_assoc]
        _ = (d * prodScales rest + scaledTerms rest) * prodScales b +
                scaledTerms b := by
              rw [Rat.add_mul]

/-- The closed form of the rolling accumulator. -/
theorem scaledAcc_closed (init : Rat) (steps : List (Rat × Rat)) :
    scaledAcc init steps = init * prodScales steps + scaledTerms steps := by
  induction steps generalizing init with
  | nil =>
      simp only [scaledAcc, prodScales, scaledTerms]
      rw [Rat.mul_one, Rat.add_zero]
  | cons h rest ih =>
      obtain ⟨s, d⟩ := h
      simp only [scaledAcc, prodScales, scaledTerms]
      rw [ih, Rat.add_mul, Rat.mul_assoc, Rat.add_assoc]

end IntelGpu
