-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueFirstWindow
public import Intel.FmhaEpilogueSecondWindow
public import Intel.FmhaEpilogueRemainingWindows
public import Intel.FmhaEpilogueFullRun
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


set_option maxHeartbeats 4000000 in
/-- The third window's lanes are each within half an ulp of the exact
product. -/
theorem thirdNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(90, 0), (91, 1), (92, 2), (93, 3), (94, 4), (95, 5),
        (96, 6), (97, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st thirdNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 202 k) -
          f32SignedValue (st.regs 90 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 90 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 203 k) -
          f32SignedValue (st.regs 91 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 91 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 204 k) -
          f32SignedValue (st.regs 92 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 92 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 205 k) -
          f32SignedValue (st.regs 93 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 93 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 206 k) -
          f32SignedValue (st.regs 94 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 94 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 207 k) -
          f32SignedValue (st.regs 95 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 95 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 208 k) -
          f32SignedValue (st.regs 96 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 96 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 209 k) -
          f32SignedValue (st.regs 97 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 97 k) (st.regs 4 7))) := by
  obtain ⟨st', hrun, h202, h203, h204, h205, h206, h207, h208, h209⟩ :=
    thirdRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 90 202 0 k hk (h202 k hk)
      (hok 90 0 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 91 203 1 k hk (h203 k hk)
      (hok 91 1 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 92 204 2 k hk (h204 k hk)
      (hok 92 2 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 93 205 3 k hk (h205 k hk)
      (hok 93 3 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 94 206 4 k hk (h206 k hk)
      (hok 94 4 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 95 207 5 k hk (h207 k hk)
      (hok 95 5 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 96 208 6 k hk (h208 k hk)
      (hok 96 6 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 97 209 7 k hk (h209 k hk)
      (hok 97 7 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The fourth window's lanes are each within half an ulp of the exact
product. -/
theorem fourthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(98, 8), (99, 9), (100, 10), (101, 11), (102, 12), (103, 13),
        (104, 14), (105, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st fourthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 7 k) -
          f32SignedValue (st.regs 98 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 98 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 8 k) -
          f32SignedValue (st.regs 99 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 99 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 9 k) -
          f32SignedValue (st.regs 100 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 100 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 10 k) -
          f32SignedValue (st.regs 101 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 101 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 11 k) -
          f32SignedValue (st.regs 102 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 102 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 12 k) -
          f32SignedValue (st.regs 103 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 103 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 13 k) -
          f32SignedValue (st.regs 104 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 104 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 14 k) -
          f32SignedValue (st.regs 105 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 105 k) (st.regs 4 15))) := by
  obtain ⟨st', hrun, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    fourthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 98 7 8 k hk (h7 k hk)
      (hok 98 8 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 99 8 9 k hk (h8 k hk)
      (hok 99 9 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 100 9 10 k hk (h9 k hk)
      (hok 100 10 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 101 10 11 k hk (h10 k hk)
      (hok 101 11 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 102 11 12 k hk (h11 k hk)
      (hok 102 12 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 103 12 13 k hk (h12 k hk)
      (hok 103 13 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 104 13 14 k hk (h13 k hk)
      (hok 104 14 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 105 14 15 k hk (h14 k hk)
      (hok 105 15 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The fifth window's lanes are each within half an ulp of the exact
product. -/
theorem fifthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(106, 0), (107, 1), (108, 2), (109, 3), (110, 4), (111, 5),
        (112, 6), (113, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st fifthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 15 k) -
          f32SignedValue (st.regs 106 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 106 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 16 k) -
          f32SignedValue (st.regs 107 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 107 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 17 k) -
          f32SignedValue (st.regs 108 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 108 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 18 k) -
          f32SignedValue (st.regs 109 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 109 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 19 k) -
          f32SignedValue (st.regs 110 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 110 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 20 k) -
          f32SignedValue (st.regs 111 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 111 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 21 k) -
          f32SignedValue (st.regs 112 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 112 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 22 k) -
          f32SignedValue (st.regs 113 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 113 k) (st.regs 4 7))) := by
  obtain ⟨st', hrun, h15, h16, h17, h18, h19, h20, h21, h22⟩ :=
    fifthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 106 15 0 k hk (h15 k hk)
      (hok 106 0 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 107 16 1 k hk (h16 k hk)
      (hok 107 1 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 108 17 2 k hk (h17 k hk)
      (hok 108 2 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 109 18 3 k hk (h18 k hk)
      (hok 109 3 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 110 19 4 k hk (h19 k hk)
      (hok 110 4 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 111 20 5 k hk (h20 k hk)
      (hok 111 5 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 112 21 6 k hk (h21 k hk)
      (hok 112 6 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 113 22 7 k hk (h22 k hk)
      (hok 113 7 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The sixth window's lanes are each within half an ulp of the exact
product. -/
theorem sixthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(114, 8), (115, 9), (116, 10), (117, 11), (118, 12), (119, 13),
        (120, 14), (121, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st sixthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 23 k) -
          f32SignedValue (st.regs 114 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 114 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 24 k) -
          f32SignedValue (st.regs 115 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 115 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 25 k) -
          f32SignedValue (st.regs 116 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 116 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 26 k) -
          f32SignedValue (st.regs 117 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 117 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 27 k) -
          f32SignedValue (st.regs 118 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 118 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 28 k) -
          f32SignedValue (st.regs 119 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 119 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 29 k) -
          f32SignedValue (st.regs 120 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 120 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 30 k) -
          f32SignedValue (st.regs 121 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 121 k) (st.regs 4 15))) := by
  obtain ⟨st', hrun, h23, h24, h25, h26, h27, h28, h29, h30⟩ :=
    sixthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 114 23 8 k hk (h23 k hk)
      (hok 114 8 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 115 24 9 k hk (h24 k hk)
      (hok 115 9 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 116 25 10 k hk (h25 k hk)
      (hok 116 10 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 117 26 11 k hk (h26 k hk)
      (hok 117 11 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 118 27 12 k hk (h27 k hk)
      (hok 118 12 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 119 28 13 k hk (h28 k hk)
      (hok 119 13 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 120 29 14 k hk (h29 k hk)
      (hok 120 14 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 121 30 15 k hk (h30 k hk)
      (hok 121 15 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The seventh window's lanes are each within half an ulp of the exact
product. -/
theorem seventhNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(122, 0), (123, 1), (124, 2), (125, 3), (126, 4), (127, 5),
        (128, 6), (129, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st seventhNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 31 k) -
          f32SignedValue (st.regs 122 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 122 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 32 k) -
          f32SignedValue (st.regs 123 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 123 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 33 k) -
          f32SignedValue (st.regs 124 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 124 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 34 k) -
          f32SignedValue (st.regs 125 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 125 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 35 k) -
          f32SignedValue (st.regs 126 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 126 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 36 k) -
          f32SignedValue (st.regs 127 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 127 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 37 k) -
          f32SignedValue (st.regs 128 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 128 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 38 k) -
          f32SignedValue (st.regs 129 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 129 k) (st.regs 4 7))) := by
  obtain ⟨st', hrun, h31, h32, h33, h34, h35, h36, h37, h38⟩ :=
    seventhRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 122 31 0 k hk (h31 k hk)
      (hok 122 0 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 123 32 1 k hk (h32 k hk)
      (hok 123 1 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 124 33 2 k hk (h33 k hk)
      (hok 124 2 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 125 34 3 k hk (h34 k hk)
      (hok 125 3 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 126 35 4 k hk (h35 k hk)
      (hok 126 4 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 127 36 5 k hk (h36 k hk)
      (hok 127 5 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 128 37 6 k hk (h37 k hk)
      (hok 128 6 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 129 38 7 k hk (h38 k hk)
      (hok 129 7 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The eighth window's lanes are each within half an ulp of the exact
product. -/
theorem eighthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(130, 8), (131, 9), (132, 10), (133, 11), (134, 12), (135, 13),
        (136, 14), (137, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st eighthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 39 k) -
          f32SignedValue (st.regs 130 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 130 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 40 k) -
          f32SignedValue (st.regs 131 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 131 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 41 k) -
          f32SignedValue (st.regs 132 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 132 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 42 k) -
          f32SignedValue (st.regs 133 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 133 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 43 k) -
          f32SignedValue (st.regs 134 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 134 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 44 k) -
          f32SignedValue (st.regs 135 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 135 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 45 k) -
          f32SignedValue (st.regs 136 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 136 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 46 k) -
          f32SignedValue (st.regs 137 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 137 k) (st.regs 4 15))) := by
  obtain ⟨st', hrun, h39, h40, h41, h42, h43, h44, h45, h46⟩ :=
    eighthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 130 39 8 k hk (h39 k hk)
      (hok 130 8 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 131 40 9 k hk (h40 k hk)
      (hok 131 9 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 132 41 10 k hk (h41 k hk)
      (hok 132 10 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 133 42 11 k hk (h42 k hk)
      (hok 133 11 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 134 43 12 k hk (h43 k hk)
      (hok 134 12 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 135 44 13 k hk (h44 k hk)
      (hok 135 13 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 136 45 14 k hk (h45 k hk)
      (hok 136 14 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 137 46 15 k hk (h46 k hk)
      (hok 137 15 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The ninth window's lanes are each within half an ulp of the exact
product. -/
theorem ninthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(138, 0), (139, 1), (140, 2), (141, 3), (142, 4), (143, 5),
        (144, 6), (145, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st ninthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 47 k) -
          f32SignedValue (st.regs 138 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 138 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 48 k) -
          f32SignedValue (st.regs 139 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 139 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 49 k) -
          f32SignedValue (st.regs 140 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 140 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 50 k) -
          f32SignedValue (st.regs 141 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 141 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 51 k) -
          f32SignedValue (st.regs 142 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 142 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 52 k) -
          f32SignedValue (st.regs 143 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 143 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 53 k) -
          f32SignedValue (st.regs 144 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 144 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 54 k) -
          f32SignedValue (st.regs 145 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 145 k) (st.regs 4 7))) := by
  obtain ⟨st', hrun, h47, h48, h49, h50, h51, h52, h53, h54⟩ :=
    ninthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 138 47 0 k hk (h47 k hk)
      (hok 138 0 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 139 48 1 k hk (h48 k hk)
      (hok 139 1 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 140 49 2 k hk (h49 k hk)
      (hok 140 2 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 141 50 3 k hk (h50 k hk)
      (hok 141 3 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 142 51 4 k hk (h51 k hk)
      (hok 142 4 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 143 52 5 k hk (h52 k hk)
      (hok 143 5 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 144 53 6 k hk (h53 k hk)
      (hok 144 6 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 145 54 7 k hk (h54 k hk)
      (hok 145 7 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The tenth window's lanes are each within half an ulp of the exact
product. -/
theorem tenthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(146, 8), (147, 9), (148, 10), (149, 11), (150, 12), (151, 13),
        (152, 14), (153, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st tenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 55 k) -
          f32SignedValue (st.regs 146 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 146 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 56 k) -
          f32SignedValue (st.regs 147 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 147 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 57 k) -
          f32SignedValue (st.regs 148 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 148 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 58 k) -
          f32SignedValue (st.regs 149 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 149 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 59 k) -
          f32SignedValue (st.regs 150 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 150 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 60 k) -
          f32SignedValue (st.regs 151 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 151 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 61 k) -
          f32SignedValue (st.regs 152 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 152 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 62 k) -
          f32SignedValue (st.regs 153 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 153 k) (st.regs 4 15))) := by
  obtain ⟨st', hrun, h55, h56, h57, h58, h59, h60, h61, h62⟩ :=
    tenthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 146 55 8 k hk (h55 k hk)
      (hok 146 8 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 147 56 9 k hk (h56 k hk)
      (hok 147 9 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 148 57 10 k hk (h57 k hk)
      (hok 148 10 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 149 58 11 k hk (h58 k hk)
      (hok 149 11 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 150 59 12 k hk (h59 k hk)
      (hok 150 12 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 151 60 13 k hk (h60 k hk)
      (hok 151 13 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 152 61 14 k hk (h61 k hk)
      (hok 152 14 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 153 62 15 k hk (h62 k hk)
      (hok 153 15 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The eleventh window's lanes are each within half an ulp of the exact
product. -/
theorem eleventhNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(154, 0), (155, 1), (156, 2), (157, 3), (158, 4), (159, 5),
        (160, 6), (161, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st eleventhNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 63 k) -
          f32SignedValue (st.regs 154 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 154 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 64 k) -
          f32SignedValue (st.regs 155 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 155 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 65 k) -
          f32SignedValue (st.regs 156 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 156 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 66 k) -
          f32SignedValue (st.regs 157 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 157 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 67 k) -
          f32SignedValue (st.regs 158 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 158 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 68 k) -
          f32SignedValue (st.regs 159 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 159 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 69 k) -
          f32SignedValue (st.regs 160 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 160 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 70 k) -
          f32SignedValue (st.regs 161 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 161 k) (st.regs 4 7))) := by
  obtain ⟨st', hrun, h63, h64, h65, h66, h67, h68, h69, h70⟩ :=
    eleventhRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 154 63 0 k hk (h63 k hk)
      (hok 154 0 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 155 64 1 k hk (h64 k hk)
      (hok 155 1 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 156 65 2 k hk (h65 k hk)
      (hok 156 2 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 157 66 3 k hk (h66 k hk)
      (hok 157 3 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 158 67 4 k hk (h67 k hk)
      (hok 158 4 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 159 68 5 k hk (h68 k hk)
      (hok 159 5 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 160 69 6 k hk (h69 k hk)
      (hok 160 6 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 161 70 7 k hk (h70 k hk)
      (hok 161 7 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The twelfth window's lanes are each within half an ulp of the exact
product. -/
theorem twelfthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(162, 8), (163, 9), (164, 10), (165, 11), (166, 12), (167, 13),
        (168, 14), (169, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st twelfthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 71 k) -
          f32SignedValue (st.regs 162 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 162 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 72 k) -
          f32SignedValue (st.regs 163 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 163 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 73 k) -
          f32SignedValue (st.regs 164 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 164 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 74 k) -
          f32SignedValue (st.regs 165 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 165 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 75 k) -
          f32SignedValue (st.regs 166 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 166 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 76 k) -
          f32SignedValue (st.regs 167 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 167 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 77 k) -
          f32SignedValue (st.regs 168 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 168 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 78 k) -
          f32SignedValue (st.regs 169 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 169 k) (st.regs 4 15))) := by
  obtain ⟨st', hrun, h71, h72, h73, h74, h75, h76, h77, h78⟩ :=
    twelfthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 162 71 8 k hk (h71 k hk)
      (hok 162 8 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 163 72 9 k hk (h72 k hk)
      (hok 163 9 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 164 73 10 k hk (h73 k hk)
      (hok 164 10 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 165 74 11 k hk (h74 k hk)
      (hok 165 11 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 166 75 12 k hk (h75 k hk)
      (hok 166 12 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 167 76 13 k hk (h76 k hk)
      (hok 167 13 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 168 77 14 k hk (h77 k hk)
      (hok 168 14 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 169 78 15 k hk (h78 k hk)
      (hok 169 15 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The thirteenth window's lanes are each within half an ulp of the exact
product. -/
theorem thirteenthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(170, 0), (171, 1), (172, 2), (173, 3), (174, 4), (175, 5),
        (176, 6), (177, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st thirteenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 79 k) -
          f32SignedValue (st.regs 170 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 170 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 80 k) -
          f32SignedValue (st.regs 171 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 171 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 81 k) -
          f32SignedValue (st.regs 172 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 172 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 82 k) -
          f32SignedValue (st.regs 173 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 173 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 83 k) -
          f32SignedValue (st.regs 174 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 174 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 84 k) -
          f32SignedValue (st.regs 175 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 175 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 85 k) -
          f32SignedValue (st.regs 176 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 176 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 86 k) -
          f32SignedValue (st.regs 177 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 177 k) (st.regs 4 7))) := by
  obtain ⟨st', hrun, h79, h80, h81, h82, h83, h84, h85, h86⟩ :=
    thirteenthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 170 79 0 k hk (h79 k hk)
      (hok 170 0 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 171 80 1 k hk (h80 k hk)
      (hok 171 1 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 172 81 2 k hk (h81 k hk)
      (hok 172 2 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 173 82 3 k hk (h82 k hk)
      (hok 173 3 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 174 83 4 k hk (h83 k hk)
      (hok 174 4 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 175 84 5 k hk (h84 k hk)
      (hok 175 5 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 176 85 6 k hk (h85 k hk)
      (hok 176 6 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 177 86 7 k hk (h86 k hk)
      (hok 177 7 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The fourteenth window's lanes are each within half an ulp of the exact
product. -/
theorem fourteenthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(178, 8), (179, 9), (180, 10), (181, 11), (182, 12), (183, 13),
        (184, 14), (185, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st fourteenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 87 k) -
          f32SignedValue (st.regs 178 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 178 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 88 k) -
          f32SignedValue (st.regs 179 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 179 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 89 k) -
          f32SignedValue (st.regs 180 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 180 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 90 k) -
          f32SignedValue (st.regs 181 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 181 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 91 k) -
          f32SignedValue (st.regs 182 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 182 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 92 k) -
          f32SignedValue (st.regs 183 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 183 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 93 k) -
          f32SignedValue (st.regs 184 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 184 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 94 k) -
          f32SignedValue (st.regs 185 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 185 k) (st.regs 4 15))) := by
  obtain ⟨st', hrun, h87, h88, h89, h90, h91, h92, h93, h94⟩ :=
    fourteenthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 178 87 8 k hk (h87 k hk)
      (hok 178 8 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 179 88 9 k hk (h88 k hk)
      (hok 179 9 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 180 89 10 k hk (h89 k hk)
      (hok 180 10 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 181 90 11 k hk (h90 k hk)
      (hok 181 11 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 182 91 12 k hk (h91 k hk)
      (hok 182 12 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 183 92 13 k hk (h92 k hk)
      (hok 183 13 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 184 93 14 k hk (h93 k hk)
      (hok 184 14 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 185 94 15 k hk (h94 k hk)
      (hok 185 15 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The fifteenth window's lanes are each within half an ulp of the exact
product. -/
theorem fifteenthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(186, 0), (187, 1), (188, 2), (189, 3), (190, 4), (191, 5),
        (192, 6), (193, 7)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st fifteenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 95 k) -
          f32SignedValue (st.regs 186 k) * f32SignedValue (st.regs 4 0)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 186 k) (st.regs 4 0))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 96 k) -
          f32SignedValue (st.regs 187 k) * f32SignedValue (st.regs 4 1)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 187 k) (st.regs 4 1))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 97 k) -
          f32SignedValue (st.regs 188 k) * f32SignedValue (st.regs 4 2)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 188 k) (st.regs 4 2))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 98 k) -
          f32SignedValue (st.regs 189 k) * f32SignedValue (st.regs 4 3)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 189 k) (st.regs 4 3))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 99 k) -
          f32SignedValue (st.regs 190 k) * f32SignedValue (st.regs 4 4)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 190 k) (st.regs 4 4))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 100 k) -
          f32SignedValue (st.regs 191 k) * f32SignedValue (st.regs 4 5)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 191 k) (st.regs 4 5))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 101 k) -
          f32SignedValue (st.regs 192 k) * f32SignedValue (st.regs 4 6)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 192 k) (st.regs 4 6))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 102 k) -
          f32SignedValue (st.regs 193 k) * f32SignedValue (st.regs 4 7)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 193 k) (st.regs 4 7))) := by
  obtain ⟨st', hrun, h95, h96, h97, h98, h99, h100, h101, h102⟩ :=
    fifteenthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 186 95 0 k hk (h95 k hk)
      (hok 186 0 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 187 96 1 k hk (h96 k hk)
      (hok 187 1 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 188 97 2 k hk (h97 k hk)
      (hok 188 2 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 189 98 3 k hk (h98 k hk)
      (hok 189 3 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 190 99 4 k hk (h99 k hk)
      (hok 190 4 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 191 100 5 k hk (h100 k hk)
      (hok 191 5 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 192 101 6 k hk (h101 k hk)
      (hok 192 6 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 193 102 7 k hk (h102 k hk)
      (hok 193 7 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The sixteenth window's lanes are each within half an ulp of the exact
product. -/
theorem sixteenthNormRun_error (st : TlaState)
    (hok : ∀ (r j : Nat),
      (r, j) ∈ ([(194, 8), (195, 9), (196, 10), (197, 11), (198, 12), (199, 13),
        (200, 14), (201, 15)] : List (Nat × Nat)) → ∀ k < 16,
        f32MulOk (st.regs r k) (st.regs 4 j)) :
    ∃ st', runLseOps st sixteenthNormOps = some st' ∧
      (∀ k < 16, (f32SignedValue (st'.regs 103 k) -
          f32SignedValue (st.regs 194 k) * f32SignedValue (st.regs 4 8)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 194 k) (st.regs 4 8))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 104 k) -
          f32SignedValue (st.regs 195 k) * f32SignedValue (st.regs 4 9)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 195 k) (st.regs 4 9))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 105 k) -
          f32SignedValue (st.regs 196 k) * f32SignedValue (st.regs 4 10)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 196 k) (st.regs 4 10))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 106 k) -
          f32SignedValue (st.regs 197 k) * f32SignedValue (st.regs 4 11)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 197 k) (st.regs 4 11))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 107 k) -
          f32SignedValue (st.regs 198 k) * f32SignedValue (st.regs 4 12)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 198 k) (st.regs 4 12))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 108 k) -
          f32SignedValue (st.regs 199 k) * f32SignedValue (st.regs 4 13)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 199 k) (st.regs 4 13))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 109 k) -
          f32SignedValue (st.regs 200 k) * f32SignedValue (st.regs 4 14)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 200 k) (st.regs 4 14))) ∧
      (∀ k < 16, (f32SignedValue (st'.regs 110 k) -
          f32SignedValue (st.regs 201 k) * f32SignedValue (st.regs 4 15)).abs ≤
        f32HalfUlp (fp32Mul (st.regs 201 k) (st.regs 4 15))) := by
  obtain ⟨st', hrun, h103, h104, h105, h106, h107, h108, h109, h110⟩ :=
    sixteenthRun st
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact firstNormLane_error st st' 194 103 8 k hk (h103 k hk)
      (hok 194 8 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 195 104 9 k hk (h104 k hk)
      (hok 195 9 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 196 105 10 k hk (h105 k hk)
      (hok 196 10 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 197 106 11 k hk (h106 k hk)
      (hok 197 11 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 198 107 12 k hk (h107 k hk)
      (hok 198 12 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 199 108 13 k hk (h108 k hk)
      (hok 199 13 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 200 109 14 k hk (h109 k hk)
      (hok 200 14 (by simp) k hk)
  · intro k hk
    exact firstNormLane_error st st' 201 110 15 k hk (h110 k hk)
      (hok 201 15 (by simp) k hk)

set_option maxHeartbeats 4000000 in
/-- The full normalization program: every destination lane is within half
an ulp of the exact product, under per-entry lane side conditions. -/
theorem fmhaNormAllRun_error (st : TlaState)
    (hok : ∀ e ∈ fmhaNormMulEntriesAll, ∀ k < 16,
      f32MulOk (st.regs e.src1Reg k) (st.regs 4 e.src2Sub)) :
    ∃ st', runLseOps st fmhaNormMulOps = some st' ∧
      ∀ e ∈ fmhaNormMulEntriesAll, ∀ k < 16,
        (f32SignedValue (st'.regs e.dstReg k) -
          f32SignedValue (st.regs e.src1Reg k) *
            f32SignedValue (st.regs 4 e.src2Sub)).abs ≤
        f32HalfUlp (fp32Mul (st.regs e.src1Reg k) (st.regs 4 e.src2Sub)) := by
  obtain ⟨st', hrun, hval⟩ := fmhaNormAllRun st
  refine ⟨st', hrun, ?_⟩
  intro e he k hk
  exact firstNormLane_error st st' e.src1Reg e.dstReg e.src2Sub k hk
    (hval e he k hk) (hok e he k hk)

end IntelGpu
