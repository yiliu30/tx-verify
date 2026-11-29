-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLoopCount

@[expose] public section

/-!
# The KV loop counter sequence

Stage 321 counts the loop bodies. This module turns the count into the
actual tile sequence: repeating the PC 1675 increment `n` times adds `n` to
the counter `r1.10`.

* `loopIncStep`/`loopIncN`: the increment (with its `Option` defaulted to
  the unchanged state) and its `n`-fold iteration.
* `loopIncN_value`: the counter after `n` iterations is the initial counter
  plus `BitVec.ofNat 32 n` (the ALU word is 32-bit).
* `loopIncN_toNat`: without 32-bit wrap the Nat counter is `init + n`.
* `kvTiles_in_range`: when `init < bound`, every visited iteration
  `i < kvBodyCount init bound` maps to a KV tile `init + i` that is inside
  the range.
-/

namespace IntelGpu

set_option maxRecDepth 1000000

def loopIncStep (st : TlaState) : TlaState :=
  (tlaAluStateStep? st fmhaLoopInc).getD st

theorem loopIncStep_value (st : TlaState) :
    (loopIncStep st).regs 1 10 = st.regs 1 10 + 1 := by
  obtain ⟨s', hs', hv⟩ := fmhaLoopInc_value st
  unfold loopIncStep
  rw [hs']
  exact hv

def loopIncN : Nat → TlaState → TlaState
  | 0, st => st
  | n + 1, st => loopIncN n (loopIncStep st)

theorem loopIncN_value (n : Nat) (st : TlaState) :
    (loopIncN n st).regs 1 10 = st.regs 1 10 + BitVec.ofNat 32 n := by
  induction n generalizing st with
  | zero => simp [loopIncN]
  | succ n ih =>
      simp only [loopIncN]
      rw [ih, loopIncStep_value]
      rw [show (1 : Word) = BitVec.ofNat 32 1 from rfl]
      rw [BitVec.add_assoc]
      congr 1
      bv_omega

theorem loopIncN_toNat (n : Nat) (st : TlaState)
    (hno : (st.regs 1 10).toNat + n < 2 ^ 32) :
    ((loopIncN n st).regs 1 10).toNat = (st.regs 1 10).toNat + n := by
  rw [loopIncN_value]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem kvTiles_in_range (init bound : Nat) (h : init < bound) :
    ∀ i, i < kvBodyCount init bound → init + i < bound := by
  intro i hi
  have hcount : kvBodyCount init bound = bound - init := by
    rw [kvBodyCount_eq]
    omega
  rw [hcount] at hi
  omega

end IntelGpu
