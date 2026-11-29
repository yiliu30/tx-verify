-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaScheduler
public import Intel.FmhaLoopCounter

@[expose] public section

/-!
# Scheduler KV-tile count and the assembly loop bound

The scheduler counts KV tiles as `seq_kv / 32`. The loop tail computes the
same count as `r2.2 = r1.14 >>> 5`. This module connects the two:

* `fmhaKvTileCount_eq_div`: the count is `seq_kv / 32`;
* `fmhaKvTileCount_word`: the word shift's `toNat` is that count;
* `fmhaLoopBound_kvTileCount`: the decoded loop-bound step writes exactly the
  scheduler's KV-tile count.
-/

namespace IntelGpu

/-- The number of KV tiles in a sequence. -/
def fmhaKvTileCount (seqKv : Nat) : Nat :=
  seqKv >>> 5

/-- The scheduler count is division by the 32-element KV tile. -/
theorem fmhaKvTileCount_eq_div (seqKv : Nat) : fmhaKvTileCount seqKv = seqKv / 32 := by
  unfold fmhaKvTileCount
  rw [Nat.shiftRight_eq_div_pow]

/-- The assembler's word shift has the scheduler count as its `Nat` value. -/
theorem fmhaKvTileCount_word (seqKv : Word) :
    (seqKv >>> 5).toNat = fmhaKvTileCount seqKv.toNat := by
  rw [BitVec.toNat_ushiftRight, fmhaKvTileCount_eq_div, Nat.shiftRight_eq_div_pow]

/-- The decoded loop-bound step writes the scheduler's KV-tile count. -/
theorem fmhaLoopBound_kvTileCount (st st' : TlaState)
    (h : tlaAluStateStep? st fmhaLoopBound = some st') :
    (st'.regs 2 2).toNat = fmhaKvTileCount (st.regs 1 14).toNat := by
  have hv : st'.regs 2 2 = st.regs 1 14 >>> 5 := by
    obtain ⟨s', hs', hv'⟩ := fmhaLoopBound_value st
    rw [h] at hs'
    cases hs'
    exact hv'
  rw [hv, fmhaKvTileCount_word]

/-- The fixed non-causal shapes used by the conformance runs. -/
theorem fmhaKvTileCount_samples :
    fmhaKvTileCount 256 = 8 ∧ fmhaKvTileCount 512 = 16 ∧
      fmhaKvTileCount 1024 = 32 := by
  decide

end IntelGpu
