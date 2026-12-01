-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32DpasPhase
public import Intel.TlaDpasBf16
public import Intel.TlaFmhaPv

@[expose] public section

/-!
# FMHA DPAS slab-value chain

For a chain whose atoms all write one accumulator block, with the
sources above that block, the final tile is the initial tile plus the
ordered BF16 slab sum. This mirrors `tlaBf16Run_acc0_sum` for the FMHA
atoms.
-/

namespace IntelGpu

/-- The right-fold runner equals the left-fold chain. -/
theorem runFmhaDpas_eq_fmhaAtomRun (rf : RegFile) (ds : List FmhaDpas) :
    runFmhaDpas rf ds = fmhaAtomRun ds rf := by
  induction ds generalizing rf with
  | nil => rfl
  | cons d ds ih =>
    simp only [runFmhaDpas, fmhaAtomRun, List.foldl_cons]
    exact ih (fmhaAtomStep rf d)

/-- The general above-or-below slab-value chain for the phase runner. -/
theorem runFmhaDpas_acc0_sum_general (rf : RegFile) (ds : List FmhaDpas)
    (a : Nat) (hacc : ∀ d ∈ ds, d.acc0 = a)
    (hA : ∀ d ∈ ds, a + 8 ≤ d.srcA ∨ d.srcA + 8 ≤ a)
    (hB : ∀ d ∈ ds, a + 8 ≤ d.srcB ∨ d.srcB + 8 ≤ a) :
    ∀ m n, m < 8 → n < 8 →
      readTileC (runFmhaDpas rf ds) a m n =
        readTileC rf a m n + (ds.map fun d => fmhaBf16Slab rf d m n).sum := by
  rw [runFmhaDpas_eq_fmhaAtomRun]
  exact fmhaAtomRun_fixed_acc ds rf a hacc hA hB

/-- A slab read above the accumulator block is unchanged by a step. -/
theorem fmhaBf16Slab_step (rf : RegFile) (d e : FmhaDpas)
    (ha : d.acc0 = e.acc0) (hA : e.acc0 + 8 ≤ e.srcA)
    (hB : e.acc0 + 8 ≤ e.srcB) (m n : Nat) :
    fmhaBf16Slab (fmhaAtomStep rf d) e m n = fmhaBf16Slab rf e m n := by
  unfold fmhaBf16Slab fmhaAtomStep
  rw [bf16ReadA_writeTileC _ _ e.srcA d.acc0 (by omega)]
  rw [bf16ReadB_writeTileC _ _ e.srcB d.acc0 (by omega)]

set_option maxHeartbeats 2000000 in
/-- A single-accumulator FMHA chain writes the ordered slab sum. -/
theorem runFmhaDpas_acc0_sum (rf : RegFile) (ds : List FmhaDpas) (a : Nat)
    (hacc : ∀ d ∈ ds, d.acc0 = a)
    (hA : ∀ d ∈ ds, a + 8 ≤ d.srcA)
    (hB : ∀ d ∈ ds, a + 8 ≤ d.srcB) :
    ∀ m n, m < 8 → n < 8 →
      readTileC (runFmhaDpas rf ds) a m n =
        readTileC rf a m n + (ds.map fun d => fmhaBf16Slab rf d m n).sum := by
  induction ds generalizing rf with
  | nil => intro m n _ _; simp [runFmhaDpas]
  | cons d ds ih =>
    intro m n hm hn
    have hd : d.acc0 = a := hacc d (by simp)
    have hstep : readTileC (fmhaAtomStep rf d) a m n =
        readTileC rf a m n + fmhaBf16Slab rf d m n := by
      rw [← hd]
      exact fmhaAtomStep_acc0 rf d m n hm hn
    have hmap : ds.map (fun e => fmhaBf16Slab (fmhaAtomStep rf d) e m n) =
        ds.map (fun e => fmhaBf16Slab rf e m n) := by
      apply List.map_congr_left
      intro e he
      have hea : e.acc0 = a := hacc e (by simp [he])
      refine fmhaBf16Slab_step rf d e ?_ ?_ ?_ m n
      · rw [hd, hea]
      · rw [hea]; exact hA e (by simp [he])
      · rw [hea]; exact hB e (by simp [he])
    simp only [runFmhaDpas]
    rw [ih (fmhaAtomStep rf d) (fun e he => hacc e (by simp [he]))
      (fun e he => hA e (by simp [he]))
      (fun e he => hB e (by simp [he])) m n hm hn]
    rw [hstep, hmap]
    simp [List.sum_cons, BitVec.add_assoc]


end IntelGpu
