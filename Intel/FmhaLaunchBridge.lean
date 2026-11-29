-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaSchedulerLoop

@[expose] public section

/-!
# The remaining FMHA launch bridge

The dumped prologue computes the KV-loop start and bound in registers
`r1.10` and `r1.14`. The persistent scheduler identifies them with
`fmhaNumComputedBlocks` and `localK`. This module names that remaining
assembly-to-source assumption in one structure and proves its loop
consequences.

The bridge is a trusted contract, not a theorem about the assembly prologue
yet.
-/

namespace IntelGpu

/-- The remaining assembly-to-scheduler launch contract. -/
structure FmhaLaunchBridge (st : TlaState) (wg blocksPerWg localK : Nat) : Prop where
  counter : st.regs 1 10 = BitVec.ofNat 32 (fmhaNumComputedBlocks wg blocksPerWg localK)
  bound : st.regs 1 14 = BitVec.ofNat 32 localK
  localK_pos : 0 < localK
  localK_word : localK < 2 ^ 32

theorem fmhaLaunchBridge_counter_toNat (st : TlaState) (wg blocksPerWg localK : Nat)
    (h : FmhaLaunchBridge st wg blocksPerWg localK) :
    (st.regs 1 10).toNat = fmhaNumComputedBlocks wg blocksPerWg localK := by
  rw [h.counter, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans
    (fmhaNumComputedBlocks_lt wg blocksPerWg localK h.localK_pos) h.localK_word)

theorem fmhaLaunchBridge_counter_lt (st : TlaState) (wg blocksPerWg localK : Nat)
    (h : FmhaLaunchBridge st wg blocksPerWg localK) :
    (st.regs 1 10).toNat < localK := by
  rw [fmhaLaunchBridge_counter_toNat st wg blocksPerWg localK h]
  exact fmhaNumComputedBlocks_lt wg blocksPerWg localK h.localK_pos

theorem fmhaLaunchBridge_bound_toNat (st : TlaState) (wg blocksPerWg localK : Nat)
    (h : FmhaLaunchBridge st wg blocksPerWg localK) :
    (st.regs 1 14).toNat = localK := by
  rw [h.bound, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.localK_word]

theorem fmhaLaunchBridge_kvTileCount (st : TlaState) (wg blocksPerWg localK : Nat)
    (h : FmhaLaunchBridge st wg blocksPerWg localK) :
    ((st.regs 1 14) >>> 5).toNat = fmhaKvTileCount localK := by
  rw [fmhaKvTileCount_word, fmhaLaunchBridge_bound_toNat st wg blocksPerWg localK h]

theorem fmhaLaunchBridge_firstSlice (st : TlaState) (wg blocksPerWg localK : Nat)
    (h : FmhaLaunchBridge st wg blocksPerWg localK) :
    let c := (st.regs 1 10).toNat
    let r := fmhaKvSlice c blocksPerWg localK
    r.1.start ≤ r.1.stop ∧ r.1.stop ≤ localK ∧
      (r.1.stop = localK ∨ r.2 = 0) := by
  rw [fmhaLaunchBridge_counter_toNat st wg blocksPerWg localK h]
  exact fmhaNumComputedBlocks_slice_bounds wg blocksPerWg localK h.localK_pos

/-- The launch contract for the dumped Individual-scheduler kernel: its
mainloop is entered with `blk_k0 = 0`. -/
structure FmhaIndividualLaunchBridge (st : TlaState) (localK : Nat) : Prop where
  counter : st.regs 1 10 = 0#32
  bound : st.regs 1 14 = BitVec.ofNat 32 localK
  localK_pos : 0 < localK
  localK_word : localK < 2 ^ 32

theorem fmhaIndividualLaunchBridge_counter (st : TlaState) (localK : Nat)
    (h : FmhaIndividualLaunchBridge st localK) :
    (st.regs 1 10).toNat = 0 := by
  rw [h.counter]
  decide

theorem fmhaIndividualLaunchBridge_bound (st : TlaState) (localK : Nat)
    (h : FmhaIndividualLaunchBridge st localK) :
    (st.regs 1 14).toNat = localK := by
  rw [h.bound, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.localK_word]

theorem fmhaIndividualLaunchBridge_kvTileCount (st : TlaState) (localK : Nat)
    (h : FmhaIndividualLaunchBridge st localK) :
    ((st.regs 1 14) >>> 5).toNat = fmhaKvTileCount localK := by
  rw [fmhaKvTileCount_word, fmhaIndividualLaunchBridge_bound st localK h]

theorem fmhaIndividualLaunchBridge_firstSlice (st : TlaState) (localK : Nat)
    (_h : FmhaIndividualLaunchBridge st localK) :
    let r := fmhaKvSlice 0 localK localK
    r.1.start ≤ r.1.stop ∧ r.1.stop ≤ localK ∧
      (r.1.stop = localK ∨ r.2 = 0) :=
  fmhaKvSlice_bounds 0 localK localK (Nat.zero_le _)

/-- The two source-register facts left before the final loop-entry writes. -/
structure FmhaIndividualEntryPre (st : TlaState) (localK : Nat) : Prop where
  counterSource : st.regs 3 0 = 0#32
  boundSource : st.regs 2 6 + st.regs 2 7 = BitVec.ofNat 32 localK
  localK_pos : 0 < localK
  localK_word : localK < 2 ^ 32

/-- Executing PC 100 then PC 156 turns the entry preconditions into the
Individual zero-start launch bridge. -/
theorem fmhaIndividualEntryPre_bridge (st st1 st2 : TlaState) (localK : Nat)
    (hpre : FmhaIndividualEntryPre st localK)
    (h1 : tlaAluStateStep? st fmhaCounterFinal = some st1)
    (h2 : tlaAluStateStep? st1 fmhaBoundFinal = some st2) :
    FmhaIndividualLaunchBridge st2 localK := by
  have hc : st1.regs 1 10 = 0#32 := by
    obtain ⟨s', hs', hv⟩ := fmhaCounterFinal_value st
    rw [h1] at hs'
    cases hs'
    rw [hv, hpre.counterSource]
    simp
  have hcFrame : st2.regs 1 10 = st1.regs 1 10 := by
    unfold tlaAluStateStep? at h2
    simp [fmhaBoundFinal, tlaAluFun, writeTlaMasked, Exec.laneActive] at h2
    cases h2
    simp [writeTlaMasked, Exec.laneActive]
  have hfr6 : st1.regs 2 6 = st.regs 2 6 := by
    unfold tlaAluStateStep? at h1
    simp [fmhaCounterFinal, tlaAluFun, writeTlaMasked, Exec.laneActive] at h1
    cases h1
    simp [writeTlaMasked, Exec.laneActive]
  have hfr7 : st1.regs 2 7 = st.regs 2 7 := by
    unfold tlaAluStateStep? at h1
    simp [fmhaCounterFinal, tlaAluFun, writeTlaMasked, Exec.laneActive] at h1
    cases h1
    simp [writeTlaMasked, Exec.laneActive]
  have hb : st2.regs 1 14 = BitVec.ofNat 32 localK := by
    obtain ⟨s', hs', hv⟩ := fmhaBoundFinal_value st1
    rw [h2] at hs'
    cases hs'
    rw [hv, hfr6, hfr7, hpre.boundSource]
  exact ⟨hcFrame.trans hc, hb, hpre.localK_pos, hpre.localK_word⟩

end IntelGpu
