-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.VectorAddLoopBody
public meta import Std.Tactic.BVDecide.Reflect

@[expose] public section

/-!
# The loop vector add's first continuation predicate

The five instructions at PCs 12-16 combine low/high comparisons into the
64-bit `id < globalSize` guard. This module proves that composition from the
packed register halves.
-/

namespace IntelGpu

noncomputable section

/-- The five guard instructions after the initial pack. -/
def vaGuardBlock : List RInstr :=
  [ .cmpLtReg 32 1 ⟨64, 0, 0, 1, 1, 0⟩ ⟨65, 0, 0, 0, 1, 0⟩,
    .cmpEqReg 32 2 ⟨63, 0, 0, 1, 1, 0⟩ ⟨49, 0, 1, 0, 1, 0⟩,
    .predAnd 32 2 2 1,
    .cmpLtReg 32 3 ⟨66, 0, 0, 1, 1, 0⟩ ⟨65, 0, 1, 0, 1, 0⟩,
    .predOr 32 3 3 2 ]

/-- Lexicographic 32-bit comparison used by the assembly. -/
def vaGuard32 (lo hi sizeLo sizeHi : Word) : Bool :=
  decide (hi < sizeHi) || (decide (hi = sizeHi) && decide (lo < sizeLo))

/-- The packed size's low word is the low half of its value and its high word is
the high half. -/
theorem vaLoopSize_toNat (lo hi : Word) :
    (vaLoopSize lo hi).toNat = hi.toNat <<< 32 ||| lo.toNat := by
  simpa [vaLoopSize] using packWords_toNat lo hi

theorem vaLoopSize_eq_append (lo hi : Word) : vaLoopSize lo hi = hi ++ lo := by
  simpa [vaLoopSize] using packWords_eq_append lo hi

/-- Comparing two packed 32-bit halves is lexicographic: the high words decide
first, then the low words break ties. -/
theorem or_shift_lt (a b c d : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (b <<< 32 ||| a < d <<< 32 ||| c) ↔ b < d ∨ b = d ∧ a < c := by
  have hb : b <<< 32 ||| a = b * 2 ^ 32 + a := by
    calc
      b <<< 32 ||| a = (2 ^ 32 * b) ||| a := by
        rw [Nat.shiftLeft_eq, Nat.mul_comm]
      _ = 2 ^ 32 * b + a := (Nat.two_pow_add_eq_or_of_lt ha b).symm
      _ = b * 2 ^ 32 + a := by rw [Nat.mul_comm]
  have hd : d <<< 32 ||| c = d * 2 ^ 32 + c := by
    calc
      d <<< 32 ||| c = (2 ^ 32 * d) ||| c := by
        rw [Nat.shiftLeft_eq, Nat.mul_comm]
      _ = 2 ^ 32 * d + c := (Nat.two_pow_add_eq_or_of_lt hc d).symm
      _ = d * 2 ^ 32 + c := by rw [Nat.mul_comm]
  rw [hb, hd]
  constructor
  · intro h
    rcases Nat.lt_trichotomy b d with hbd | hbd | hdb
    · exact Or.inl hbd
    · right
      subst hbd
      exact ⟨rfl, Nat.lt_of_add_lt_add_left h⟩
    · exfalso
      have hdK : (d + 1) * 2 ^ 32 ≤ b * 2 ^ 32 :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdb)
      have hcK : d * 2 ^ 32 + c < (d + 1) * 2 ^ 32 := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left hc (d * 2 ^ 32)
      have hle : d * 2 ^ 32 + c ≤ b * 2 ^ 32 :=
        Nat.le_trans (Nat.le_of_lt hcK) hdK
      have hle2 : d * 2 ^ 32 + c ≤ b * 2 ^ 32 + a :=
        Nat.le_trans hle (Nat.le_add_right _ _)
      exact (Nat.not_lt_of_ge hle2) h
  · rintro (hbd | ⟨hbd, hac⟩)
    · have hbK : b * 2 ^ 32 + a < (b + 1) * 2 ^ 32 := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left ha (b * 2 ^ 32)
      have hle : (b + 1) * 2 ^ 32 ≤ d * 2 ^ 32 :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hbd)
      exact Nat.lt_of_lt_of_le hbK (Nat.le_trans hle (Nat.le_add_right _ _))
    · subst hbd
      exact Nat.add_lt_add_left hac (b * 2 ^ 32)

theorem vaLoopP3 (s : RealState) (lane : Nat) (lo hi sizeLo sizeHi : Word)
    (hl : lane < 32)
    (hlo : low32 (s.regs 62 lane) = lo)
    (hhi : low32 (s.regs 63 lane) = hi)
    (hslo : low32 (s.regs 49 0) = sizeLo)
    (hshi : low32 (s.regs 49 1) = sizeHi) :
    (runVAL s vaGuardBlock).preds 3 lane = vaGuard32 lo hi sizeLo sizeHi := by
  unfold vaGuardBlock runVAL stepVAL
  have h32 : (32 : Exec).size = 32 := rfl
  simp [runRealWith, stepWith, h32, hl, readRegWith, readSrcWith, srcIndex,
    vaLoopAlias, vaGuard32, hlo, hhi, hslo, hshi]

theorem vaGuard32_eq (lo hi sizeLo sizeHi : Word) :
    vaGuard32 lo hi sizeLo sizeHi =
      vaLoopGuard (vaLoopSize lo hi) (vaLoopSize sizeLo sizeHi) := by
  unfold vaGuard32 vaLoopGuard
  rw [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide]
  simp only [BitVec.lt_def]
  rw [← BitVec.toNat_inj]
  rw [vaLoopSize_toNat lo hi, vaLoopSize_toNat sizeLo sizeHi]
  rw [or_shift_lt lo.toNat hi.toNat sizeLo.toNat sizeHi.toNat]
  · exact lo.isLt
  · exact sizeLo.isLt

theorem vaLoopP3_guard (s : RealState) (lane : Nat) (lo hi sizeLo sizeHi : Word)
    (hl : lane < 32)
    (hlo : low32 (s.regs 62 lane) = lo)
    (hhi : low32 (s.regs 63 lane) = hi)
    (hslo : low32 (s.regs 49 0) = sizeLo)
    (hshi : low32 (s.regs 49 1) = sizeHi) :
    (runVAL s vaGuardBlock).preds 3 lane =
      vaLoopGuard (vaLoopSize lo hi) (vaLoopSize sizeLo sizeHi) := by
  rw [vaLoopP3 s lane lo hi sizeLo sizeHi hl hlo hhi hslo hshi, vaGuard32_eq]

/-- The five guard instructions after the second pack. -/
def vaGuardBlock2 : List RInstr :=
  [ .cmpLtReg 32 4 ⟨77, 0, 0, 1, 1, 0⟩ ⟨65, 0, 0, 0, 1, 0⟩,
    .cmpEqReg 32 5 ⟨76, 0, 0, 1, 1, 0⟩ ⟨49, 0, 1, 0, 1, 0⟩,
    .predAnd 32 5 5 4,
    .cmpLtReg 32 6 ⟨78, 0, 0, 1, 1, 0⟩ ⟨65, 0, 1, 0, 1, 0⟩,
    .predOr 32 6 6 5 ]

theorem vaLoopP6 (s : RealState) (lane : Nat) (lo hi sizeLo sizeHi : Word)
    (hl : lane < 32)
    (hlo : low32 (s.regs 75 lane) = lo)
    (hhi : low32 (s.regs 76 lane) = hi)
    (hslo : low32 (s.regs 49 0) = sizeLo)
    (hshi : low32 (s.regs 49 1) = sizeHi) :
    (runVAL s vaGuardBlock2).preds 6 lane = vaGuard32 lo hi sizeLo sizeHi := by
  unfold vaGuardBlock2 runVAL stepVAL
  have h32 : (32 : Exec).size = 32 := rfl
  simp [runRealWith, stepWith, h32, hl, readRegWith, readSrcWith, srcIndex,
    vaLoopAlias, vaGuard32, hlo, hhi, hslo, hshi]

theorem vaLoopP6_guard (s : RealState) (lane : Nat) (lo hi sizeLo sizeHi : Word)
    (hl : lane < 32)
    (hlo : low32 (s.regs 75 lane) = lo)
    (hhi : low32 (s.regs 76 lane) = hi)
    (hslo : low32 (s.regs 49 0) = sizeLo)
    (hshi : low32 (s.regs 49 1) = sizeHi) :
    (runVAL s vaGuardBlock2).preds 6 lane =
      vaLoopGuard (vaLoopSize lo hi) (vaLoopSize sizeLo sizeHi) := by
  rw [vaLoopP6 s lane lo hi sizeLo sizeHi hl hlo hhi hslo hshi, vaGuard32_eq]

end
end IntelGpu
