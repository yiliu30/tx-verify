-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaQBlock

@[expose] public section

/-!
# The pre-loop guard

At the mainloop preheader PC 580 recomputes the KV tile bound in `r1.12`,
PC 583 compares the counter with it, and PC 588 jumps to `_0_032` (PC 773)
when the counter is below the bound. With the zero-start bridge and a
non-empty KV loop the jump is taken.
-/

namespace IntelGpu

/-- A single-lane mask write frames every element outside its destination. -/
theorem writeTlaMasked_single_frame (rf : RegFile) (g : Grf) (f : Nat → Word)
    (hs : g.hstride = 1) (r j : Nat)
    (hr : ¬(r = g.num ∧ j = g.row * 8 + g.col)) :
    writeTlaMasked rf g ⟨1, 0, true⟩ f r j = rf r j := by
  unfold writeTlaMasked
  simp only [Exec.laneActive, ite_true]
  split
  · rename_i h1
    split
    · rename_i h2
      split
      · rename_i h3
        simp at h3
        exact absurd ⟨h1, by omega⟩ hr
      · rfl
    · split
      · rename_i h2
        rw [hs] at h2
        simp at h2
      · rfl
  · rfl

/-- PC 580: `r1.12 = r1.14 >> 5`. -/
def fmhaPreLoopBound : TlaAlu :=
  ⟨.shr, ⟨1, 0, true⟩, .r ⟨1, 0, 12, 1, 1, 1⟩,
    .reg ⟨1, 0, 14, 0, 1, 0⟩, .imm 5 .w16, none⟩

/-- PC 583: `(W) cmp (lt)f0.0 null r1.10:ud r1.12:ud`. -/
def fmhaPreLoopCmp : TlaCmp :=
  ⟨"(W) cmp", ⟨16, 0, true⟩, "lt", 0, 0,
    .reg ⟨1, 0, 10, 0, 1, 0⟩, .reg ⟨1, 0, 12, 0, 1, 0⟩⟩

/-- PC 588: `(W&f0.0) jmpi _0_032`. -/
def fmhaPreLoopJmp : TlaJmp := ⟨"(W&f0.0) jmpi", "_0_032"⟩

set_option maxRecDepth 1000000 in
theorem parseFmhaPreLoopBound :
    (fmhaParsedAt 580).bind parseTlaAluInstr = some fmhaPreLoopBound := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaPreLoopCmp :
    (fmhaParsedAt 583).bind parseTlaCmpInstr = some fmhaPreLoopCmp := by
  decide

set_option maxRecDepth 1000000 in
theorem parseFmhaPreLoopJmp :
    (fmhaParsedAt 588).bind parseTlaJmpInstr = some fmhaPreLoopJmp := by
  decide

theorem fmhaPreLoopBound_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st fmhaPreLoopBound = some st' ∧
      st'.regs 1 12 = st.regs 1 14 >>> 5 := by
  refine ⟨_, rfl, ?_⟩
  simp [fmhaPreLoopBound, readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]

theorem fmhaPreLoopCmp_holds (st : TlaState) :
    fmhaPreLoopCmp.holds st = decide (st.regs 1 10 < st.regs 1 12) := by
  simp [fmhaPreLoopCmp, TlaCmp.holds, TlaCmp.valL, TlaCmp.valR,
    readTlaSrcState, srcIndex]

theorem fmhaPreLoopCmp_step (st : TlaState) :
    TlaCmp.step st fmhaPreLoopCmp =
      { st with flags :=
          writeBank st.flags 0 0 (if fmhaPreLoopCmp.holds st then 1 else 0) } := by
  have h : fmhaPreLoopCmp.condFlag = none := by decide
  rw [TlaCmp.step_unconditional st fmhaPreLoopCmp h]
  simp [fmhaPreLoopCmp, TlaCmp.writeFlag]

theorem fmhaPreLoopJmp_cond :
    parseTlaCond fmhaPreLoopJmp.predicate = .flag 0 0 false := by
  decide

theorem fmhaPreLoopJmp_taken (st : TlaState) (h : st.flags 0 0 ≠ 0) :
    (parseTlaCond fmhaPreLoopJmp.predicate).taken st = true := by
  rw [fmhaPreLoopJmp_cond]
  simp [TlaCond.taken]
  exact h

set_option maxRecDepth 1000000 in
/-- The loop target `_0_032` is PC 773. -/
theorem fmhaPreLoop_target : fmhaLabelPc "_0_032" = some 773 := by
  decide

/-- A zero-start bridge with a non-empty KV loop enters the body: the bound
shift gives a positive tile count, the comparison sets `f0.0`, and the jump
to `_0_032` is taken. -/
theorem fmhaPreLoop_enters (st st1 st2 : TlaState) (seqKv : Nat)
    (hbridge : FmhaIndividualLoopBridge st seqKv 0)
    (h32 : 32 ≤ seqKv) (hword : seqKv < 2 ^ 32)
    (h580 : tlaAluStateStep? st fmhaPreLoopBound = some st1)
    (h583 : TlaCmp.step st1 fmhaPreLoopCmp = st2) :
    st2.flags 0 0 ≠ 0 ∧
      (parseTlaCond fmhaPreLoopJmp.predicate).taken st2 = true := by
  have hcounter : st.regs 1 10 = 0#32 := by
    rw [hbridge.counter, fmhaCacheTileCount_zero]
  have hbound : st.regs 1 14 = BitVec.ofNat 32 seqKv := by
    rw [hbridge.bound, Nat.add_zero]
  have hshift : st1.regs 1 12 = BitVec.ofNat 32 (seqKv >>> 5) := by
    obtain ⟨s', hs', hv⟩ := fmhaPreLoopBound_value st
    rw [h580] at hs'
    cases hs'
    rw [hv, hbound]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hword]
    have hklt : seqKv >>> 5 < 2 ^ 32 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [Nat.mod_eq_of_lt hklt]
  have hk : 0 < seqKv >>> 5 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hlt : st1.regs 1 10 < st1.regs 1 12 := by
    have hframe10 : st1.regs 1 10 = st.regs 1 10 := by
      unfold tlaAluStateStep? at h580
      simp [fmhaPreLoopBound, tlaAluFun, writeTlaMasked, Exec.laneActive] at h580
      cases h580
      exact writeTlaMasked_single_frame (rf := st.regs) (g := ⟨1, 0, 12, 1, 1, 1⟩)
        (f := fun i => readTlaSrcState st (.reg ⟨1, 0, 14, 0, 1, 0⟩) i >>>
          (readTlaSrcState st (.imm 5 .w16) i).toNat)
        (by decide) 1 10 (by decide)
    have h10 : st1.regs 1 10 = 0#32 := hframe10.trans hcounter
    rw [h10, hshift, BitVec.lt_def]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    have hkmod : (seqKv >>> 5) % 2 ^ 32 = seqKv >>> 5 := by
      rw [Nat.mod_eq_of_lt]
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [hkmod]
    exact hk
  have hholds : fmhaPreLoopCmp.holds st1 = true := by
    rw [fmhaPreLoopCmp_holds]
    exact decide_eq_true hlt
  have hflag : st2.flags 0 0 ≠ 0 := by
    rw [← h583, fmhaPreLoopCmp_step]
    simp [hholds, writeBank]
  exact ⟨hflag, fmhaPreLoopJmp_taken st2 hflag⟩

end IntelGpu
