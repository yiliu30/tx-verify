-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueOrder
public import Intel.FmhaEpilogueRun

@[expose] public section

/-!
# Window frames for the program-order run

A register window `base..base+7` is untouched by any epilogue step whose
instruction writes a different register, by every store, and by every safe
housekeeping instruction. These are the per-instruction frames
(`windowFrame_mul`, `windowFrame_store`, `windowFrame_safe`) and the list
induction `runPcs_frame` that lifts them to a PC list.
-/

namespace IntelGpu

theorem tlaAluFloatStateStep?_frame_k (M : Fp32AluModel) (st st' : TlaState) (a : TlaAlu)
    (d : Grf) (hd : a.dst = .r d) (h : tlaAluFloatStateStep? M st a = some st')
    {r : Nat} (hr : r ≠ d.num) (k : Nat) : st'.regs r k = st.regs r k := by
  have h' := h
  unfold tlaAluFloatStateStep? at h'
  simp only [hd] at h'
  split at h'
  · cases h'
  · cases h'
    exact congrFun (writeTlaMasked_neq st.regs d a.exec _ hr) k

theorem windowFrame_mul (m m' : TlaFullMachine) (ctl : TlaCtl) (pc base : Nat)
    (a : TlaAlu) (d : Grf) (ha : parseTlaAluPlain (fmhaInstrAt pc) = some a)
    (hd : a.dst = .r d) (hout : d.num < base ∨ base + 7 < d.num)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl)) {i k : Nat}
    (hi : i < 8) (hk : k < 16) :
    m'.state.regs (base + i) k = m.state.regs (base + i) k := by
  have hne : base + i ≠ d.num := by omega
  rw [fmhaEpilogueStep_alu m _ a ha] at h
  cases hstep : tlaAluFloatStateStep? fp32AluModel m.state a with
  | none => simp [hstep] at h
  | some st =>
      simp [hstep] at h
      obtain ⟨rfl, rfl⟩ := h
      exact tlaAluFloatStateStep?_frame_k fp32AluModel m.state st a d hd hstep hne k

theorem windowFrame_store (m m' : TlaFullMachine) (ctl : TlaCtl) (pc base : Nat)
    (b : TlaBlock2d) (w : TlaWindow)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = some b)
    (hw : b.window? = some w) (hl : b.isLoadAny = false)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl)) {i k : Nat}
    (hi : i < 8) (hk : k < 16) :
    m'.state.regs (base + i) k = m.state.regs (base + i) k := by
  have hst := fmhaEpilogueStep_store_state m m' _ b w ctl ha hb hw hl h
  rw [hst]

theorem windowFrame_safe (m m' : TlaFullMachine) (ctl : TlaCtl) (pc base : Nat)
    (ha : parseTlaAluPlain (fmhaInstrAt pc) = none)
    (hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none)
    (hs : fmhaOtherSafeProt (fmhaInstrAt pc) = true)
    (hprot : ∀ i : Nat, i < 8 → fmhaProtected (base + i) = true)
    (h : fmhaEpilogueStep m (fmhaInstrAt pc) = some (m', ctl)) {i k : Nat}
    (hi : i < 8) (hk : k < 16) :
    m'.state.regs (base + i) k = m.state.regs (base + i) k := by
  have hframe := fmhaEpilogueStep_safe_prot m m' _ ctl h hs (hprot i hi)
  exact congrFun hframe k

theorem runPcs_frame (m m' : TlaFullMachine) (pcs : List Nat) (r : Nat)
    (h : runPcs m pcs = some m')
    (hframe : ∀ pc ∈ pcs, ∀ (m1 m1' : TlaFullMachine) (ctl : TlaCtl),
      fmhaEpilogueStep m1 (fmhaInstrAt pc) = some (m1', ctl) →
        m1'.state.regs r = m1.state.regs r) :
    m'.state.regs r = m.state.regs r := by
  induction pcs generalizing m with
  | nil =>
      have hm : m = m' := by simpa [runPcs] using h
      rw [← hm]
  | cons pc rest ih =>
      simp only [runPcs] at h
      cases hstep : fmhaEpilogueStep m (fmhaInstrAt pc) with
      | none => simp [hstep] at h
      | some mp =>
          obtain ⟨m1, ctl⟩ := mp
          simp [hstep] at h
          have hf := hframe pc (by simp) m m1 ctl hstep
          have hi' := ih m1 h (fun q hq m1' m1'' ctl' hs =>
            hframe q (List.mem_cons_of_mem pc hq) m1' m1'' ctl' hs)
          rw [hi']
          exact hf


end IntelGpu
