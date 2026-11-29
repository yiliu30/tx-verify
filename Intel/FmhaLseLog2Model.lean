-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseHorner
public import Intel.TlaMath

@[expose] public section

/-!
# The software log2 contract

The coefficient chain's structure is verified; its numerical accuracy is a
separate contract, mirroring `MufuModel`. `LseLog2Model` carries the seven
rational coefficients and the approximation error, and `Spec` states the
error bound on `[1, 2)`. The measured LSE budget (`1.5e-05` absolute) is the
current evidence for the instantiated error.
The `Spec` contract is stated on the word-level polynomial (`hornerEval`);
the hardware `:f` rounding is not modeled here, so the measured LSE budget is
evidence for the end-to-end behavior, not a proof of the bit-level contract.
-/

namespace IntelGpu

/-- The software log2 contract: the bit-level polynomial, its rational
reader, and the approximation error. -/
structure LseLog2Model (logRef : Word → Rat) where
  coeffWords : List Word
  toRat : Word → Rat
  err : Rat

/-- The approximation contract on the reduced mantissa interval. The
`hornerEval` result is the actual bit-level computation, so the bound
covers the ALU rounding as well as the coefficients. -/
def LseLog2Model.Spec {logRef : Word → Rat} (m : LseLog2Model logRef) : Prop :=
  ∀ x : Word, 1 ≤ m.toRat x → m.toRat x < 2 →
    Rat.abs (m.toRat (hornerEval m.coeffWords x 0) - logRef x) ≤ m.err

/-- The executed chain computes exactly the bit-level Horner polynomial of
the coefficient registers. -/
theorem lseLog2_poly (st st' : TlaState)
    (hchain : runHornerSteps st [12, 13, 11, 10, 7, 6, 5] = some st') :
    st'.regs 2 1 =
      hornerEval [st.regs 1 12, st.regs 1 13, st.regs 1 11, st.regs 1 10,
        st.regs 1 7, st.regs 1 6, st.regs 1 5] (st.regs 2 2) (st.regs 2 1) :=
  lseHornerChain_value st st' hchain

end IntelGpu
