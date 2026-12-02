-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.ScAccError
public import Intel.FmhaPvRescaleCover
public import Intel.FmhaPvInterleave

@[expose] public section

/-!
# The block-106 PV schedule instance

The recorded schedule of accumulator block `r106` is: the rescale at
PC 1502 (`r106 *= r7.0`), then the atoms at PCs 1579 (`B46/A26`) and
1585 (`B30/A18`). This module instantiates the rolling-error law at that
schedule: the run is `((x * r7.0) + slab1) * 1 + slab2`, the spec steps
are `(s, d1)` and `(1, d2)`, and the error is bounded by the closed form
of the budget fold.
-/

namespace IntelGpu

/-- The FP32 one word (`0x3F800000`), the neutral scale between atoms. -/
def pvOneWord : Word := 0x3F800000

/-- The first block-106 slab at lane `(m, n)` (PC 1579, `B46/A26`). -/
def pvBlock106Slab1 (st : TlaState) (m n : Nat) : Word :=
  fmhaBf16Slab st.regs ⟨106, some 106, 46, 26⟩ m n

/-- The second block-106 slab at lane `(m, n)` (PC 1585, `B30/A18`). -/
def pvBlock106Slab2 (st : TlaState) (m n : Nat) : Word :=
  fmhaBf16Slab st.regs ⟨106, some 106, 30, 18⟩ m n

/-- The two rolling steps of block 106 at lane `(m, n)`. -/
def pvBlock106Steps (st : TlaState) (m n : Nat)
    (sr d1 d2 um0 ua0 um1 ua1 : Rat) : List WStep :=
  [⟨st.regs 7 0, pvBlock106Slab1 st m n, ⟨sr, d1, um0, ua0⟩⟩,
   ⟨pvOneWord, pvBlock106Slab2 st m n, ⟨1, d2, um1, ua1⟩⟩]

set_option maxRecDepth 1000000 in
/-- The recorded evidence: the rescale and the two atoms. -/
theorem pvBlock106_recorded :
    (1502, 106, 0) ∈ pvRescaleMuls ∧
      ⟨106, some 106, 46, 26⟩ ∈ pvDpas ∧
        ⟨106, some 106, 30, 18⟩ ∈ pvDpas := by
  decide

/-- The run is the recorded mul/add fold. -/
theorem pvBlock106_run (st : TlaState) (m n : Nat) (x0 : Word)
    (sr d1 d2 um0 ua0 um1 ua1 : Rat) :
    runSteps x0 (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1) =
      scAdd
        (scMul (scAdd (scMul x0 (st.regs 7 0)) (pvBlock106Slab1 st m n))
          pvOneWord)
        (pvBlock106Slab2 st m n) := rfl

/-- The spec steps are the recorded scale and the neutral scale. -/
theorem pvBlock106_spec (st : TlaState) (m n : Nat)
    (sr d1 d2 um0 ua0 um1 ua1 : Rat) :
    specSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1) =
      [(sr, d1), (1, d2)] := rfl

/-- The budget steps are the absolute scale and the two step budgets. -/
theorem pvBlock106_err (st : TlaState) (m n : Nat)
    (sr d1 d2 um0 ua0 um1 ua1 : Rat) :
    errSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1) =
      [(sr.abs, um0 + ua0), (1, um1 + ua1)] := rfl

set_option maxHeartbeats 4000000 in
/-- The rolling-error law at block 106. -/
theorem pvBlock106_error (val : Word → Rat) (st : TlaState) (m n : Nat) (x0 : Word)
    (init e0 : Rat) (sr d1 d2 um0 ua0 um1 ua1 : Rat)
    (h0 : (val x0 - init).abs ≤ e0) (he0 : 0 ≤ e0)
    (hstep : ∀ w ∈ pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1,
      ∀ x : Word,
        (val (scMul x w.s) - val x * w.st.sr).abs ≤ w.st.um ∧
        (val (scAdd (scMul x w.s) w.d) -
          (val (scMul x w.s) + w.st.dr)).abs ≤ w.st.ua) :
    (val (runSteps x0 (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1)) -
        scaledAcc init (specSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1))).abs ≤
      e0 * prodScales (errSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1)) +
        scaledTerms (errSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1)) :=
  runSteps_error_closed val x0 init e0 h0 he0 _ hstep

set_option maxHeartbeats 4000000 in
/-- The block-106 budget, evaluated: `e0 * |sr| + (b1 + b2)`. -/
theorem pvBlock106_bound (val : Word → Rat) (st : TlaState) (m n : Nat) (x0 : Word)
    (init e0 : Rat) (sr d1 d2 um0 ua0 um1 ua1 : Rat)
    (h0 : (val x0 - init).abs ≤ e0) (he0 : 0 ≤ e0)
    (hstep : ∀ w ∈ pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1,
      ∀ x : Word,
        (val (scMul x w.s) - val x * w.st.sr).abs ≤ w.st.um ∧
        (val (scAdd (scMul x w.s) w.d) -
          (val (scMul x w.s) + w.st.dr)).abs ≤ w.st.ua) :
    (val (runSteps x0 (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1)) -
        scaledAcc init (specSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1))).abs ≤
      e0 * (sr.abs * 1) + ((um0 + ua0) * 1 + (um1 + ua1)) := by
  refine Rat.le_trans
    (pvBlock106_error val st m n x0 init e0 sr d1 d2 um0 ua0 um1 ua1 h0 he0 hstep) ?_
  have hcalc :
      e0 * prodScales (errSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1)) +
        scaledTerms (errSteps (pvBlock106Steps st m n sr d1 d2 um0 ua0 um1 ua1)) =
      e0 * (sr.abs * 1) + ((um0 + ua0) * 1 + (um1 + ua1)) := by
    simp [errSteps, pvBlock106Steps, scaledTerms, prodScales, stepBudget,
      Rat.abs_of_nonneg (by decide : (0 : Rat) ≤ 1), Rat.mul_one, Rat.one_mul,
      Rat.add_zero]
  rw [hcalc]
  exact Rat.le_refl

end IntelGpu
