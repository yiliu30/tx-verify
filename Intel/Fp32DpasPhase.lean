-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaDpas

@[expose] public section

/-!
# FMHA DPAS phase chain

Run the 64 DPAS atoms of the prefill dump in program order. Registers
outside every atom's accumulator block are framed through the whole
phase; the slab-value chain follows in a later stage.
-/

namespace IntelGpu

/-- Run a phase's DPAS atoms in order. -/
def runFmhaDpas (rf : RegFile) : List FmhaDpas → RegFile
  | [] => rf
  | d :: ds => runFmhaDpas (fmhaAtomStep rf d) ds

/-- Registers outside every atom's accumulator block are framed through
the whole phase. -/
theorem runFmhaDpas_frame (rf : RegFile) (ds : List FmhaDpas) (r e : Nat)
    (h : ∀ d ∈ ds, ¬ inTileC d.acc0 r e) :
    runFmhaDpas rf ds r e = rf r e := by
  induction ds generalizing rf with
  | nil => rfl
  | cons d ds ih =>
    have hd : ¬ inTileC d.acc0 r e := h d (by simp)
    have hstep : fmhaAtomStep rf d r e = rf r e :=
      fmhaAtomStep_frame rf d r e hd
    have hrest := ih (fmhaAtomStep rf d) (fun d' hd' => h d' (by simp [hd']))
    show runFmhaDpas (fmhaAtomStep rf d) ds r e = rf r e
    rw [hrest, hstep]

/-- The prefill phase frames registers outside the accumulated blocks. -/
theorem runFmhaPrefillDpas_frame (rf : RegFile) (r e : Nat)
    (h : ∀ d ∈ fmhaDpas, ¬ inTileC d.acc0 r e) :
    runFmhaDpas rf fmhaDpas r e = rf r e :=
  runFmhaDpas_frame rf fmhaDpas r e h

set_option maxRecDepth 1000000 in
/-- The phase writes 20 distinct accumulator blocks. -/
theorem fmhaDpas_acc0_count :
    (fmhaDpas.map (fun d => d.acc0)).eraseDups.length = 20 := by decide

set_option maxRecDepth 1000000 in
/-- The QK^T atoms write 4 distinct accumulator blocks. -/
theorem qkDpas_acc0_count :
    (qkDpas.map (fun d => d.acc0)).eraseDups.length = 4 := by decide

set_option maxRecDepth 1000000 in
/-- The PV atoms write 16 distinct accumulator blocks. -/
theorem pvDpas_acc0_count :
    (pvDpas.map (fun d => d.acc0)).eraseDups.length = 16 := by decide


end IntelGpu
