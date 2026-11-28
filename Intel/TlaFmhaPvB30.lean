-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaPvGroups
public import Intel.TlaPRepackPv30

@[expose] public section

/-!
# The eight B=30 PV atoms in the V-load state

After the PC 1402 V load and the 1403-1455 slice, the `r30` window carries
the packed BF16 1.0 pattern. This module evaluates the B side of the eight
B=30 PV atoms as the constant-128 slab; the A side remains the repacked or
loaded window.
-/

namespace IntelGpu

/-- The concrete V-load state used by stages 277/297. -/
def pvVState : TlaFullMachine := runFmha (runFmha pvMachine pvLoadSlice) pvSlice

/-- The eight PV atoms with B base 30. -/
def pvB30Atoms : List FmhaDpas := pvDpas.filter (fun d => d.srcB = 30)

set_option maxRecDepth 1000000 in
theorem pvB30Atoms_length : pvB30Atoms.length = 8 := by decide

set_option maxRecDepth 1000000 in
theorem pvB30Atoms_srcB : pvB30Atoms.all (fun d => d.srcB = 30) = true := by decide

set_option maxRecDepth 1000000 in
/-- The B slab of every B=30 atom is the constant-128 slab in the V state. -/
theorem pvB30Atoms_slab (d : FmhaDpas) (hd : d ∈ pvB30Atoms) (m n : Nat) (hn : n < 8) :
    physSlab pvVState.state.regs d m n =
      dpasSlab 16 (fun k m' => readA16 pvVState.state.regs d.srcA m' k)
        (fun _ _ => 128) m n := by
  have hB : d.srcB = 30 := by
    have h := (List.all_eq_true.mp pvB30Atoms_srcB) d hd
    simpa using h
  unfold physSlab
  apply dpasSlab_congr 16 _ _ _ _ m n
  · intro k hk
    rfl
  · intro k hk
    have hdPv : d ∈ pvDpas.filter (fun d => d.srcB = 30) := hd
    have h := (List.all_eq_true.mp pvDpas_B30_V) d hdPv
    have hk' := (List.all_eq_true.mp h) k (List.mem_range.mpr hk)
    have hn' := (List.all_eq_true.mp hk') n (List.mem_range.mpr hn)
    simpa [pvVState, hB] using of_decide_eq_true hn'

end IntelGpu
