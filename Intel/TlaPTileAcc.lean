-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaOnlineSoftmax

@[expose] public section

/-!
# The loop-carried tile accumulator

Each KV iteration rescales the output tile by a factor `alpha` (the
online-softmax rescale `exp (m_old - m_new)`) and adds the iteration's PV
tile `S`. This module isolates that algebraic skeleton on `Rat` tiles:

* `tileStep` is one iteration: `T <- alpha * T + S`;
* `tileRun` folds a list of `(alpha, S)` pairs in program order;
* `tileRun_append` lets a prefix and suffix be composed;
* `tileRun_decomp` splits the result into the initial tile scaled by the
  product of all factors plus the zero-initialised fold.

The rescale factors and PV tiles themselves come from `TlaOnlineSoftmax`
(scalar fold) and the physical PV phase (`pvPhase_sum`); this module is the
tile-level bookkeeping that connects them.
-/

namespace IntelGpu

set_option maxRecDepth 1000000

abbrev Tile := Nat → Nat → Rat

def tileStep (T : Tile) (p : Rat × Tile) : Tile := fun m n => p.1 * T m n + p.2 m n

def tileRun (l : List (Rat × Tile)) (T : Tile) : Tile := l.foldl tileStep T

theorem tileRun_cons (p : Rat × Tile) (l : List (Rat × Tile)) (T : Tile) :
    tileRun (p :: l) T = tileRun l (tileStep T p) := rfl

theorem tileRun_append (l₁ l₂ : List (Rat × Tile)) (T : Tile) :
    tileRun (l₁ ++ l₂) T = tileRun l₂ (tileRun l₁ T) := by
  induction l₁ generalizing T with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.cons_append, tileRun_cons]
      exact ih (tileStep T p)

theorem tileRun_decomp (l : List (Rat × Tile)) (T : Tile) (m n : Nat) :
    tileRun l T m n = (l.map Prod.fst).prod * T m n + tileRun l (fun _ _ => 0) m n := by
  induction l generalizing T with
  | nil => simp [tileRun, tileStep, Rat.add_zero]
  | cons p rest ih =>
      simp only [List.map_cons, List.prod_cons, tileRun_cons]
      rw [ih (tileStep T p), ih (tileStep (fun _ _ => 0) p)]
      simp only [tileStep]
      rw [Rat.mul_add, Rat.mul_zero, Rat.zero_add]
      rw [← Rat.mul_assoc, Rat.mul_comm (rest.map Prod.fst).prod p.1]
      rw [Rat.add_assoc]
/-- One tile iteration, as used by the KV loop. -/
theorem tileRun_single (p : Rat × Tile) (T : Tile) (m n : Nat) :
    tileRun [p] T m n = p.1 * T m n + p.2 m n := rfl

end IntelGpu
