-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPvRescaleRun
public import Intel.Fp32DpasPhaseSum
public import Intel.TlaFmhaPvPhase

@[expose] public section

/-!
# The PV slabs survive the rescales

The interleaved PV rescales write only `r106..r201`, while every PV atom
reads its A slab from `srcA .. srcA + 15` and its B slab from
`srcB .. srcB + 7`, both below `r106` (`pvDpas_src_lt74`). Hence the
rescale run leaves every slab equal to its pre-run value, and the phase
sum can be computed from the pre-run slabs.
-/

namespace IntelGpu


set_option maxHeartbeats 4000000 in
theorem bf16ReadA_congr {rf rf' : RegFile} (base k m : Nat) (hm : m < 8)
    (h : ∀ r, r < 106 → ∀ x, rf' r x = rf r x) (hb : base + 7 < 106) :
    bf16ReadA rf' base k m = bf16ReadA rf base k m := by
  unfold bf16ReadA readTileA
  rw [h (base + m) (by omega) k]

set_option maxHeartbeats 4000000 in
theorem bf16ReadB_congr {rf rf' : RegFile} (base k n : Nat) (hn : n < 8)
    (h : ∀ r, r < 106 → ∀ x, rf' r x = rf r x) (hb : base + 7 < 106) :
    bf16ReadB rf' base k n = bf16ReadB rf base k n := by
  unfold bf16ReadB readTileB
  rw [h (base + n) (by omega) (0 + k)]

theorem fmhaBf16Slab_frame {rf rf' : RegFile} (d : FmhaDpas) (m n : Nat)
    (h : ∀ r, r < 106 → ∀ x, rf' r x = rf r x)
    (hm : m < 8) (hn : n < 8)
    (hA : d.srcA + 7 < 106) (hB : d.srcB + 7 < 106) :
    fmhaBf16Slab rf' d m n = fmhaBf16Slab rf d m n := by
  unfold fmhaBf16Slab
  refine dpasSlab_congr_at 16 m n ?_ ?_
  · intro k hk
    exact bf16ReadA_congr d.srcA k m hm h hA
  · intro k hk
    exact bf16ReadB_congr d.srcB k n hn h hB

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The slab is unchanged whenever the state agrees below `r106`. -/
theorem pvSlab_of_frame {st st' : TlaState}
    (hframe : ∀ r, r < 106 → ∀ k, st'.regs r k = st.regs r k)
    (d : FmhaDpas) (hd : d ∈ pvDpas) (m n : Nat) (hm : m < 8) (hn : n < 8) :
    fmhaBf16Slab st'.regs d m n = fmhaBf16Slab st.regs d m n := by
  have hlt := (List.all_eq_true.mp pvDpas_src_lt74) d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  exact fmhaBf16Slab_frame d m n hframe hm hn (by omega) (by omega)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Every PV atom's slab is unchanged by the rescale run. -/
theorem pvRescaleRun_slab (st : TlaState) (d : FmhaDpas) (hd : d ∈ pvDpas)
    (m n : Nat) (hm : m < 8) (hn : n < 8) :
    ∃ st', runLseOps st pvRescaleOps = some st' ∧
      fmhaBf16Slab st'.regs d m n = fmhaBf16Slab st.regs d m n := by
  obtain ⟨st', hrun, _hval, hframe⟩ := pvRescaleRun st
  exact ⟨st', hrun,
    pvSlab_of_frame (fun r hr k => hframe r (Or.inl hr) k) d hd m n hm hn⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The slab sum of a PV block is unchanged by the rescale run; composing
with `pvPhase_sums` gives the phase sum over the pre-run slabs. -/
theorem pvRescaleSlabSum (st : TlaState) (a : Nat) (m n : Nat)
    (hm : m < 8) (hn : n < 8) :
    ∃ st', runLseOps st pvRescaleOps = some st' ∧
      ((pvDpas.filter (fun d => decide (d.acc0 = a))).map
          (fun d => fmhaBf16Slab st'.regs d m n)).sum =
        ((pvDpas.filter (fun d => decide (d.acc0 = a))).map
          (fun d => fmhaBf16Slab st.regs d m n)).sum := by
  obtain ⟨st', hrun, _hval, hframe⟩ := pvRescaleRun st
  refine ⟨st', hrun, ?_⟩
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro d hd
  exact pvSlab_of_frame (fun r hr k => hframe r (Or.inl hr) k) d
    (List.mem_filter.mp hd).1 m n hm hn

end IntelGpu
