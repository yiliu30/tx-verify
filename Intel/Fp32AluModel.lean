-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32SignedValue
public import Intel.TlaAluState

@[expose] public section

/-!
# An FP32 scalar ALU model

The word-level `TlaAlu` executes `mul`/`add`/`mad` as 32-bit bitvector
operations. The FMHA epilogue and LSE read the same words as FP32 values.
This module separates the two layers:

* `Fp32MulModel` carries a modeled multiply, an error budget and the
  condition under which the budget applies;
* `fp32MulModel` instantiates it with `fp32Mul` and the stage-412 signed
  half-ulp bound;
* `Fp32AluModel` extends the multiply model with `add` and `mad` contracts;
* `tlaAluFloatStateStep?` executes the float operations through the model
  and keeps the integer semantics for the remaining ALU operations.

The contracts are explicit: a theorem that consumes `Fp32AluModel` carries
the model and its error budgets in its statement, like `MufuModel`.
-/

namespace IntelGpu

/-- A normal finite FP32 word. -/
def f32Normal (x : Word) : Prop :=
  1 ≤ f32Exp x ∧ f32Exp x ≤ 254

/-- The product-specific normal range used by the stage-411 bound. -/
def f32MulOk (a b : Word) : Prop :=
  f32Normal a ∧ f32Normal b ∧ 127 ≤ f32Exp a + f32Exp b ∧
    1 ≤ fp32MulExp a b ∧ fp32MulExp a b ≤ 254

/-- A modeled FP32 multiply with an explicit error budget. -/
structure Fp32MulModel where
  mul : Word → Word → Word
  mulErr : Word → Word → Rat
  mulOk : Word → Word → Prop
  mul_value : ∀ a b : Word, mulOk a b →
    (f32SignedValue (mul a b) -
      f32SignedValue a * f32SignedValue b).abs ≤ mulErr a b

/-- The concrete multiply model: `fp32Mul` with the signed half-ulp budget. -/
def fp32MulModel : Fp32MulModel where
  mul := fp32Mul
  mulErr := fun a b => f32HalfUlp (fp32Mul a b)
  mulOk := f32MulOk
  mul_value := by
    intro a b h
    exact f32SignedValue_fp32Mul_halfUlp a b h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- A modeled scalar FP32 ALU: multiply plus add and fused multiply-add. -/
structure Fp32AluModel extends Fp32MulModel where
  add : Word → Word → Word
  addErr : Word → Word → Rat
  addOk : Word → Word → Prop
  add_value : ∀ a b : Word, addOk a b →
    (f32SignedValue (add a b) -
      (f32SignedValue a + f32SignedValue b)).abs ≤ addErr a b
  mad : Word → Word → Word → Word
  madErr : Word → Word → Word → Rat
  madOk : Word → Word → Word → Prop
  mad_value : ∀ a b c : Word, madOk a b c →
    (f32SignedValue (mad a b c) -
      (f32SignedValue a * f32SignedValue b + f32SignedValue c)).abs ≤
        madErr a b c

/-- Float ALU operations: `mul`, `add` and `mad` go through the model. -/
def tlaAluFloatFun (M : Fp32AluModel) :
    TlaAluOp → (Nat → Word) → (Nat → Word) → (Nat → Word) →
      Option (Nat → Word)
  | .mul, f, g, _ => some (fun i => M.mul (f i) (g i))
  | .add, f, g, _ => some (fun i => M.add (f i) (g i))
  | .mad, f, g, h => some (fun i => M.mad (f i) (g i) (h i))
  | op, f, g, h => tlaAluFun op f g h

/-- Execute a scalar ALU instruction with the modeled FP32 operations. -/
def tlaAluFloatStateStep? (M : Fp32AluModel) (st : TlaState)
    (a : TlaAlu) : Option TlaState :=
  let f := readTlaSrcState st a.src1
  let g := readTlaSrcState st a.src2
  let h := match a.src3 with
    | some s => readTlaSrcState st s
    | none => fun _ => 0
  match tlaAluFloatFun M a.op f g h with
  | none => none
  | some r =>
      match a.dst with
      | .r d => some { st with regs := writeTlaMasked st.regs d a.exec r }
      | .acc n sub => some { st with acc := writeBank st.acc n sub (r 0) }
      | .addr n sub => some { st with addr := writeBank st.addr n sub (r 0) }
      | .cr n sub => some { st with cr := writeBank st.cr n sub (r 0) }
      | .flag n sub => some { st with flags := writeBank st.flags n sub (r 0) }

/-- A float `mul` writes the model's product into the destination register. -/
theorem tlaAluFloatStateStep?_mul (M : Fp32AluModel) (st : TlaState)
    (ex : Exec) (g : Grf) (s1 s2 : TlaSrc) :
    tlaAluFloatStateStep? M st ⟨.mul, ex, .r g, s1, s2, none⟩ =
      some { st with regs := (writeTlaMasked st.regs g ex
        (fun i => M.mul (readTlaSrcState st s1 i) (readTlaSrcState st s2 i))) } := by
  simp [tlaAluFloatStateStep?, tlaAluFloatFun]

/-- A float `add` writes the model's sum into the destination register. -/
theorem tlaAluFloatStateStep?_add (M : Fp32AluModel) (st : TlaState)
    (ex : Exec) (g : Grf) (s1 s2 : TlaSrc) :
    tlaAluFloatStateStep? M st ⟨.add, ex, .r g, s1, s2, none⟩ =
      some { st with regs := (writeTlaMasked st.regs g ex
        (fun i => M.add (readTlaSrcState st s1 i) (readTlaSrcState st s2 i))) } := by
  simp [tlaAluFloatStateStep?, tlaAluFloatFun]

/-- A float `mad` writes the model's fused result into the destination. -/
theorem tlaAluFloatStateStep?_mad (M : Fp32AluModel) (st : TlaState)
    (ex : Exec) (g : Grf) (s1 s2 s3 : TlaSrc) :
    tlaAluFloatStateStep? M st ⟨.mad, ex, .r g, s1, s2, some s3⟩ =
      some { st with regs := (writeTlaMasked st.regs g ex
        (fun i => M.mad (readTlaSrcState st s1 i) (readTlaSrcState st s2 i)
          (readTlaSrcState st s3 i))) } := by
  simp [tlaAluFloatStateStep?, tlaAluFloatFun]

end IntelGpu
