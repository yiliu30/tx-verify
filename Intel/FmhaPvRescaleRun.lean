-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPvRescale
public import Intel.FmhaLseChain
public import Intel.FmhaEpilogueFullRun

@[expose] public section

/-!
# The PV rescale run

Run the 96 recorded rescale muls in program order. Every register
`r106..r201` is multiplied by its broadcast `r7` element in the initial
state, and every other register is framed. This is the schedule half of
the PV scaled-accumulation model.
-/

namespace IntelGpu

/-- The ALU form of one recorded rescale. -/
def pvRescaleOp (d j : Nat) : LseOp :=
  LseOp.alu ⟨.mul, ⟨16, 0, true⟩, .r ⟨d, 0, 0, 1, 1, 1⟩,
    .reg ⟨d, 0, 0, 1, 1, 0⟩, .reg ⟨7, 0, j, 0, 1, 0⟩, none⟩

/-- The rescale execution list in program order. -/
def pvRescaleOps : List LseOp :=
  pvRescaleMuls.map fun t => pvRescaleOp t.2.1 t.2.2

/-- One rescale step: the register is multiplied by the broadcast scalar. -/
theorem pvRescaleStep (st : TlaState) (d j : Nat) :
    lseOpStep st (pvRescaleOp d j) =
      some { st with regs := (writeTlaMasked st.regs ⟨d, 0, 0, 1, 1, 1⟩
        ⟨16, 0, true⟩ (fun i => fp32Mul (st.regs d i) (st.regs 7 j))) } := by
  simp [pvRescaleOp, lseOpStep, tlaAluFloatStateStep?_mul, fp32AluModel,
    readTlaSrcState, srcIndex]

theorem pvRescaleRunAux (st : TlaState) (ts : List (Nat × Nat × Nat))
    (hnd : (ts.map (fun t => t.2.1)).Nodup)
    (hrange : ∀ t ∈ ts, 106 ≤ t.2.1 ∧ t.2.1 ≤ 201) :
    ∃ st', runLseOps st (ts.map (fun t => pvRescaleOp t.2.1 t.2.2)) =
        some st' ∧
      (∀ t ∈ ts, ∀ k < 16,
        st'.regs t.2.1 k = fp32Mul (st.regs t.2.1 k) (st.regs 7 t.2.2)) ∧
      (∀ r, r ∉ ts.map (fun t => t.2.1) → ∀ k, st'.regs r k = st.regs r k) := by
  induction ts generalizing st with
  | nil =>
      refine ⟨st, rfl, ?_, ?_⟩
      · intro t ht; cases ht
      · intro r _ k; rfl
  | cons t rest ih =>
      obtain ⟨hnotin, hnd_tail⟩ := List.nodup_cons.mp hnd
      have hrt := hrange t (by simp)
      have hrange_tail : ∀ x ∈ rest, 106 ≤ x.2.1 ∧ x.2.1 ≤ 201 :=
        fun x hx => hrange x (List.mem_cons_of_mem t hx)
      let st1 : TlaState :=
        { st with regs := (writeTlaMasked st.regs ⟨t.2.1, 0, 0, 1, 1, 1⟩
          ⟨16, 0, true⟩ (fun i => fp32Mul (st.regs t.2.1 i) (st.regs 7 t.2.2))) }
      have hstep : lseOpStep st (pvRescaleOp t.2.1 t.2.2) = some st1 :=
        pvRescaleStep st t.2.1 t.2.2
      obtain ⟨st2, hrun2, hval2, hframe2⟩ := ih st1 hnd_tail hrange_tail
      refine ⟨st2, ?_, ?_, ?_⟩
      · simp [runLseOps, hstep, hrun2]
      · intro x hx k hk
        rcases List.mem_cons.mp hx with hxeq | hx_rest
        · subst x
          rw [hframe2 t.2.1 hnotin k]
          simp [st1, writeTlaMasked_lane16, hk]
        · have hsrc_ne : x.2.1 ≠ t.2.1 := by
            intro hEq
            exact hnotin (List.mem_map.mpr ⟨x, hx_rest, hEq⟩)
          have hseven : (7 : Nat) ≠ t.2.1 := by omega
          rw [hval2 x hx_rest k hk]
          simp [st1, writeTlaMasked_neq, hsrc_ne, hseven]
      · intro r hr k
        simp only [List.map_cons, List.mem_cons, not_or] at hr
        obtain ⟨hr1, hr2⟩ := hr
        rw [hframe2 r hr2 k]
        simp [st1, writeTlaMasked_neq, hr1]

theorem pvRescaleRun (st : TlaState) :
    ∃ st', runLseOps st pvRescaleOps = some st' ∧
      (∀ t ∈ pvRescaleMuls, ∀ k < 16,
        st'.regs t.2.1 k = fp32Mul (st.regs t.2.1 k) (st.regs 7 t.2.2)) ∧
      (∀ r, r < 106 ∨ 201 < r → ∀ k, st'.regs r k = st.regs r k) := by
  have hnd : (pvRescaleMuls.map (fun t => t.2.1)).Nodup := by
    rw [pvRescaleMuls_nodup]
  have hrange : ∀ t ∈ pvRescaleMuls, 106 ≤ t.2.1 ∧ t.2.1 ≤ 201 := by
    intro t ht
    have h := (List.all_eq_true.mp pvRescaleMuls_range) t ht
    simpa using h
  obtain ⟨st', hrun, hval, hframe⟩ :=
    pvRescaleRunAux st pvRescaleMuls hnd hrange
  refine ⟨st', ?_, hval, ?_⟩
  · simpa [pvRescaleOps] using hrun
  · intro r hr k
    exact hframe r (fun hmem => by
      obtain ⟨t, ht, hEq⟩ := List.mem_map.mp hmem
      have := hrange t ht
      omega) k

end IntelGpu
