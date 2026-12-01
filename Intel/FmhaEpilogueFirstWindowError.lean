-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueFirstWindow
public import Intel.FmhaEpilogueSecondWindow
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


set_option maxHeartbeats 4000000 in
/-- The second window's lanes are each within half an ulp of the exact
product. -/
theorem secondNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(82, 8), (83, 9), (84, 10), (85, 11), (86, 12), (87, 13), (88, 14), (89, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st secondNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 210 k) -
          f32SignedValue (st.regs 82 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 82 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 211 k) -
          f32SignedValue (st.regs 83 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 83 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 212 k) -
          f32SignedValue (st.regs 84 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 84 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 213 k) -
          f32SignedValue (st.regs 85 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 85 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 214 k) -
          f32SignedValue (st.regs 86 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 86 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 215 k) -
          f32SignedValue (st.regs 87 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 87 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 216 k) -
          f32SignedValue (st.regs 88 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 88 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 217 k) -
          f32SignedValue (st.regs 89 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 89 k) (st.regs 4 15))) := by
  obtain ⟨st', hrun, h210, h211, h212, h213, h214, h215, h216, h217⟩ :=
    secondNormRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 82 210 8 k hk (h210 k hk)
      (hok 82 8 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 83 211 9 k hk (h211 k hk)
      (hok 83 9 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 84 212 10 k hk (h212 k hk)
      (hok 84 10 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 85 213 11 k hk (h213 k hk)
      (hok 85 11 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 86 214 12 k hk (h214 k hk)
      (hok 86 12 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 87 215 13 k hk (h215 k hk)
      (hok 87 13 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 88 216 14 k hk (h216 k hk)
      (hok 88 14 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 89 217 15 k hk (h217 k hk)
      (hok 89 15 (by simp) k hk)

end IntelGpu
