-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPTileAcc

@[expose] public section

/-!
# Telescoping the online-softmax rescales

Each KV iteration rescales the output by `exp (m_old - m_new)`. Over a run
of successive row maxima the product of those factors collapses to a single
exponential:

* `rescalesFrom e m0 ms` is the factor list `e (m0 - m1), e (m1 - m2), ...`;
* `lastOf ms` is the final maximum;
* `rescales_prod`: the product is `e (m0 - lastOf ms)` for any nonempty
  maximum list, using the exponential law `e a * e b = e (a + b)`;
* `tileRun_maxima`: the tile accumulator's affine decomposition from stage
  346 specialised to these factors — the initial tile is scaled by the
  single telescoped factor.

Together with `TlaOnlineSoftmax` this closes the loop-level rescale
algebra: the running output after a KV run is the final maximum's
exponential times the initial tile plus the weighted sum of the per-tile
contributions.
-/

namespace IntelGpu

set_option maxRecDepth 1000000

def lastOf : List Rat → Rat
  | [] => 0
  | [a] => a
  | _ :: b :: rest => lastOf (b :: rest)

def rescalesFrom (e : Rat → Rat) (m : Rat) : List Rat → List Rat
  | [] => []
  | b :: rest => e (m - b) :: rescalesFrom e b rest

theorem rescalesFrom_length (e : Rat → Rat) (m0 : Rat) (ms : List Rat) :
    (rescalesFrom e m0 ms).length = ms.length := by
  induction ms generalizing m0 with
  | nil => rfl
  | cons b rest ih => simp [rescalesFrom, ih]

theorem rescales_prod (e : Rat → Rat) (hLaw : ∀ a b, e a * e b = e (a + b)) :
    ∀ (m0 : Rat) (ms : List Rat), ms ≠ [] →
      (rescalesFrom e m0 ms).prod = e (m0 - lastOf ms)
  | _, [], h => absurd rfl h
  | m0, [a], _ => by simp [rescalesFrom, lastOf, List.prod_cons]
  | m0, b :: c :: rest, _ => by
      have ih := rescales_prod e hLaw b (c :: rest) (by simp)
      have h1 : rescalesFrom e m0 (b :: c :: rest) =
          e (m0 - b) :: rescalesFrom e b (c :: rest) := rfl
      rw [h1, List.prod_cons, ih]
      exact exp_sub_mul e hLaw m0 b (lastOf (c :: rest))

theorem tileRun_maxima (e : Rat → Rat) (hLaw : ∀ a b, e a * e b = e (a + b))
    (m0 : Rat) (ms : List Rat) (h : ms ≠ []) (S : List Tile)
    (hlen : ms.length ≤ S.length) (T : Tile) (m n : Nat) :
    tileRun ((rescalesFrom e m0 ms).zip S) T m n =
      e (m0 - lastOf ms) * T m n +
        tileRun ((rescalesFrom e m0 ms).zip S) (fun _ _ => 0) m n := by
  rw [tileRun_decomp]
  rw [List.map_fst_zip (by rw [rescalesFrom_length]; exact hlen)]
  rw [rescales_prod e hLaw m0 ms h]

end IntelGpu
