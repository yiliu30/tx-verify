-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32MulClass
public import Intel.Fp32AluModel

@[expose] public section

/-!
# Finite-product overflow in the class multiply

`fp32MulFull` wraps the normal multiply with the overflow rule: when the
normal-product exponent exceeds 254 the result is the signed infinity. It
agrees with `fp32Mul` on `f32MulOk` inputs and with `fp32MulClass` on
non-normal operand pairs.
-/

namespace IntelGpu

def fp32MulOverflow (a b : Word) : Bool :=
  decide (254 < fp32MulExp a b)

def fp32MulFull (a b : Word) : Word :=
  match decodeF32 a, decodeF32 b with
  | .normal _ _ _, .normal _ _ _ =>
      if fp32MulOverflow a b then fp32Inf (fpMulSign a b) else fp32Mul a b
  | _, _ => fp32MulClass a b

theorem fp32MulFull_of_mulOk (a b : Word) (h : f32MulOk a b) :
    fp32MulFull a b = fp32Mul a b := by
  obtain ⟨ha, hb, _, _, he2⟩ := h
  have hda : decodeF32 a = .normal (f32Sign a) (f32Exp a) (f32Frac a) :=
    decodeF32_normal a ha.1 ha.2
  have hdb : decodeF32 b = .normal (f32Sign b) (f32Exp b) (f32Frac b) :=
    decodeF32_normal b hb.1 hb.2
  have hov : fp32MulOverflow a b = false := by
    unfold fp32MulOverflow
    have hlt : ¬ (254 < fp32MulExp a b) := by omega
    simp [hlt]
  unfold fp32MulFull
  rw [hda, hdb]
  simp [hov]

theorem fp32MulFull_overflow (a b : Word) (sga sgb : Bool) (ea fa eb fb : Nat)
    (ha : decodeF32 a = .normal sga ea fa) (hb : decodeF32 b = .normal sgb eb fb)
    (hov : fp32MulOverflow a b = true) :
    fp32MulFull a b = fp32Inf (fpMulSign a b) := by
  unfold fp32MulFull
  rw [ha, hb]
  simp [hov]

theorem decodeF32_fp32MulFull_overflow (a b : Word) (sga sgb : Bool)
    (ea fa eb fb : Nat)
    (ha : decodeF32 a = .normal sga ea fa) (hb : decodeF32 b = .normal sgb eb fb)
    (hov : fp32MulOverflow a b = true) :
    decodeF32 (fp32MulFull a b) = .inf (fpMulSign a b) := by
  rw [fp32MulFull_overflow a b sga sgb ea fa eb fb ha hb hov]
  exact decodeF32_fp32Inf (fpMulSign a b)

theorem fp32MulFull_not_normal_eq (a b : Word)
    (h : ¬ ((∃ s e f, decodeF32 a = .normal s e f) ∧ (∃ s e f, decodeF32 b = .normal s e f))) :
    fp32MulFull a b = fp32MulClass a b := by
  unfold fp32MulFull
  split
  · rename_i sa ea fa sb eb fb hda hdb
    exact absurd ⟨⟨sa, ea, fa, hda⟩, ⟨sb, eb, fb, hdb⟩⟩ h
  · rfl


end IntelGpu
