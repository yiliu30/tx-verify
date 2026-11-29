-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRescale
public import Intel.FmhaLoopCount

@[expose] public section

/-!
# Unrolling the KV loop into the tile fold

Stage 321 counts the KV-loop bodies; stage 346 folds the per-iteration tile
updates. `iterStep` is the machine-shaped iteration: apply the step for
iteration `0`, then `1`, ... `n-1`.

* `iterStep_eq`: the n-fold iteration equals `tileRun` of the list of
  per-iteration parameters, in program order — the loop unrolls into the
  fold.
* `iterStep_prod`: the per-element product decomposition.
* `iterStep_telescope`: when the factors are the online-softmax rescales
  over successive row maxima, the initial tile is scaled by the single
  telescoped factor `e (m0 - lastOf ms)`.
-/

namespace IntelGpu

set_option maxRecDepth 1000000

def iterStep : Nat → (Nat → Rat × Tile) → Tile → Tile
  | 0, _, T => T
  | n + 1, p, T => tileStep (iterStep n p T) (p n)

theorem iterStep_eq (n : Nat) (p : Nat → Rat × Tile) (T : Tile) :
    iterStep n p T = tileRun ((List.range n).map p) T := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show tileStep (iterStep n p T) (p n) = tileRun (List.map p (List.range (n + 1))) T
      rw [ih, List.range_succ, List.map_append, tileRun_append]
      rfl

theorem iterStep_prod (n : Nat) (p : Nat → Rat × Tile) (T : Tile) (m k : Nat) :
    iterStep n p T m k =
      ((List.range n).map (fun i => (p i).1)).prod * T m k +
        tileRun ((List.range n).map p) (fun _ _ => 0) m k := by
  rw [iterStep_eq, tileRun_decomp]
  rw [show (List.map p (List.range n)).map Prod.fst =
        (List.range n).map (fun i => (p i).1) by
    rw [List.map_map]
    rfl]

theorem iterStep_telescope (n : Nat) (p : Nat → Rat × Tile) (T : Tile) (m k : Nat)
    (e : Rat → Rat) (hLaw : ∀ a b, e a * e b = e (a + b))
    (m0 : Rat) (ms : List Rat) (hne : ms ≠ [])
    (hfac : (List.range n).map (fun i => (p i).1) = rescalesFrom e m0 ms) :
    iterStep n p T m k =
      e (m0 - lastOf ms) * T m k +
        tileRun ((List.range n).map p) (fun _ _ => 0) m k := by
  rw [iterStep_eq, tileRun_decomp]
  rw [show (List.map p (List.range n)).map Prod.fst =
        (List.range n).map (fun i => (p i).1) by
    rw [List.map_map]
    rfl]
  rw [hfac, rescales_prod e hLaw m0 ms hne]

/-- The loop count from stage 321 unrolls into the same fold. -/
theorem iterStep_kvBody (init bound : Nat) (p : Nat → Rat × Tile) (T : Tile) :
    iterStep (kvBodyCount init bound) p T =
      tileRun ((List.range (kvBodyCount init bound)).map p) T :=
  iterStep_eq (kvBodyCount init bound) p T

end IntelGpu
