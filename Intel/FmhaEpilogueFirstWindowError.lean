-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueFirstWindow
public import Intel.Fp32SignedValue

@[expose] public section

/-!
# The first epilogue window's value error

The eight normalization muls of the first window (PCs 1777-1784) each
write `fp32Mul` of a source lane and a broadcast reciprocal element;
under the per-lane product side conditions every destination lane is
within half an ulp of the exact product.
-/

namespace IntelGpu

/-- One window entry's lane error, as a reusable step. -/
theorem firstNormLane_error (st : TlaState) (st' : TlaState) (r d j k : Nat)
    (hk : k < 16)
    (hval : st'.regs d k = fp32Mul (st.regs r k) (st.regs 4 j))
    (hok : f32MulOk (st.regs r k) (st.regs 4 j)) :
    (f32SignedValue (st'.regs d k) -
        f32SignedValue (st.regs r k) * f32SignedValue (st.regs 4 j)).abs ≤
      f32HalfUlp (fp32Mul (st.regs r k) (st.regs 4 j)) := by
  rw [hval]
  exact f32SignedValue_fp32Mul_halfUlp _ _
    hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2

set_option maxHeartbeats 4000000 in
/-- The first window's lanes are each within half an ulp of the exact
product. -/
theorem firstNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(74, 0), (75, 1), (76, 2), (77, 3), (78, 4), (79, 5),
        (80, 6), (81, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st firstNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 218 k) -
          f32SignedValue (st.regs 74 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 74 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 219 k) -
          f32SignedValue (st.regs 75 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 75 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 220 k) -
          f32SignedValue (st.regs 76 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 76 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 221 k) -
          f32SignedValue (st.regs 77 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 77 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 222 k) -
          f32SignedValue (st.regs 78 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 78 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 223 k) -
          f32SignedValue (st.regs 79 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 79 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 224 k) -
          f32SignedValue (st.regs 80 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 80 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 225 k) -
          f32SignedValue (st.regs 81 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 81 k) (st.regs 4 7))) := by
  obtain ⟨st', hrun, h218, h219, h220, h221, h222, h223, h224, h225⟩ :=
    firstNormRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 74 218 0 k hk (h218 k hk)
      (hok 74 0 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 75 219 1 k hk (h219 k hk)
      (hok 75 1 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 76 220 2 k hk (h220 k hk)
      (hok 76 2 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 77 221 3 k hk (h221 k hk)
      (hok 77 3 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 78 222 4 k hk (h222 k hk)
      (hok 78 4 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 79 223 5 k hk (h223 k hk)
      (hok 79 5 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 80 224 6 k hk (h224 k hk)
      (hok 80 6 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 81 225 7 k hk (h225 k hk)
      (hok 81 7 (by simp) k hk)


end IntelGpu
