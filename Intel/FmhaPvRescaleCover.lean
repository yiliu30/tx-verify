-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPvRescaleRun

@[expose] public section

/-!
# Per-register coverage of the PV rescales

The 96 rescale destinations cover `r106..r201` exactly. Every register in
that range is scaled by its recorded `r7` element, and every register
below `r106` (in particular the first four accumulator blocks) is framed
by the rescale run.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
theorem pvRescaleMuls_cover :
    (List.range 96).all (fun i =>
      (pvRescaleMuls.map (fun t => t.2.1)).contains (106 + i)) = true := by
  decide

set_option maxHeartbeats 4000000 in
/-- Every register of `r106..r201` is scaled by its recorded `r7` element. -/
theorem pvRescale_reg (st : TlaState) (r : Nat) (hr : 106 ≤ r) (hr' : r ≤ 201)
    (k : Nat) (hk : k < 16) :
    ∃ st', runLseOps st pvRescaleOps = some st' ∧
      st'.regs r k = fp32Mul (st.regs r k) (st.regs 7 ((r + 6) % 16)) := by
  obtain ⟨st', hrun, hval, _hframe⟩ := pvRescaleRun st
  have hmem : r ∈ pvRescaleMuls.map (fun t => t.2.1) := by
    have h := (List.all_eq_true.mp pvRescaleMuls_cover) (r - 106) (by
      simp only [List.mem_range]
      omega)
    rw [show 106 + (r - 106) = r by omega] at h
    exact List.contains_iff_mem.mp h
  obtain ⟨t, ht, hdst⟩ := List.mem_map.mp hmem
  obtain ⟨pc, d, jj⟩ := t
  have hd : d = r := hdst
  have hval' := hval (pc, d, jj) ht k hk
  have hj := (List.all_eq_true.mp pvRescaleMuls_elem) (pc, d, jj) ht
  subst d
  have hj' : jj = (r + 6) % 16 := of_decide_eq_true hj
  rw [hj'] at hval'
  exact ⟨st', hrun, hval'⟩

/-- Registers below `r106` are framed by the rescale run. -/
theorem pvRescale_reg_low (st : TlaState) (r : Nat) (hr : r < 106) (k : Nat) :
    ∃ st', runLseOps st pvRescaleOps = some st' ∧ st'.regs r k = st.regs r k := by
  obtain ⟨st', hrun, _hval, hframe⟩ := pvRescaleRun st
  exact ⟨st', hrun, hframe r (Or.inl hr) k⟩

end IntelGpu
