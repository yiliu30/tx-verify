-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaHalfUlpBits
public import Intel.TlaAluState

@[expose] public section

/-!
# The machine `add 0x8000` and the half-ulp bound

`Intel/FmhaHalfUlpBits.lean` bounds the word-level half-up conversion. This
module connects it to the machine step: `add8000Instr dst src` is the
`(16|M0) rD.0<1>:ud = rS.0<1;1,0>:ud + 0x8000:uw` form, and for every active
lane the destination word is the source word plus `0x8000`.

The high half of that destination is exactly `bf16RoundHalfUp` of the source
word, and the stage-299 two-sided bound applies to it. This is the per-add
link; composing the interleaved add/move order is separate.
-/

namespace IntelGpu

/-- The `add 0x8000` machine instruction for destination `dst` and source
`src`, both at element zero. -/
def add8000Instr (dst src : Nat) : TlaAlu :=
  ⟨.add, ⟨16, 0, true⟩, .r ⟨dst, 0, 0, 1, 1, 1⟩, .reg ⟨src, 0, 0, 1, 1, 0⟩,
   .imm 32768 .w16, none⟩

theorem tlaAluStateStep?_add (st : TlaState) (ex : Exec) (d : Grf) (s1 s2 : TlaSrc) :
    tlaAluStateStep? st ⟨.add, ex, .r d, s1, s2, none⟩ =
      some { st with regs := (writeTlaMasked st.regs d ex
        (fun i => readTlaSrcState st s1 i + readTlaSrcState st s2 i)) } := by
  simp [tlaAluStateStep?, tlaAluFun]

theorem writeTlaMasked_add8000 (rf : RegFile) (dst : Nat) (f : Nat → Word)
    (lane : Nat) (hl : lane < 16) :
    writeTlaMasked rf ⟨dst, 0, 0, 1, 1, 1⟩ ⟨16, 0, true⟩ f dst lane = f lane := by
  unfold writeTlaMasked Exec.laneActive
  simp [hl]

/-- Every active lane of the machine add is `src + 0x8000`. -/
theorem add8000_step_value (st : TlaState) (dst src lane : Nat) (hl : lane < 16) :
    (tlaAluStateStep? st (add8000Instr dst src)).map (fun s' => s'.regs dst lane) =
      some (st.regs src lane + 0x8000) := by
  unfold add8000Instr
  rw [tlaAluStateStep?_add]
  simp [readTlaSrcState, writeTlaMasked_add8000, srcIndex, hl]

/-- The high half of the add result is the half-up BF16 conversion. -/
theorem add8000_high_eq (st : TlaState) (dst src lane : Nat) (hl : lane < 16) :
    (tlaAluStateStep? st (add8000Instr dst src)).map
        (fun s' => (((s'.regs dst lane : Word) >>> 16)).truncate 16) =
      some (bf16RoundHalfUp (st.regs src lane)) := by
  change Option.map ((fun w : Word => BitVec.truncate 16 (w >>> 16)) ∘
      (fun s' => s'.regs dst lane)) (tlaAluStateStep? st (add8000Instr dst src)) =
    some (bf16RoundHalfUp (st.regs src lane))
  rw [← Option.map_map]
  rw [add8000_step_value st dst src lane hl]
  rfl

/-- The word-level half-ulp bound for the source of a machine add. -/
theorem add8000_high_bound (st : TlaState) (_dst src lane : Nat)
    (hE : ((st.regs src lane >>> 23) &&& 0xFF) ≤ (254 : Word)) :
    fp32Scaled (fpNeg (st.regs src lane)) (fpRSig (st.regs src lane))
        (fpRExp (st.regs src lane)) -
      fp32Scaled (fpNeg (st.regs src lane)) (fpSig (st.regs src lane))
        (fpExp (st.regs src lane)) ≤ (2 : Int) ^ (fpExp (st.regs src lane) + 15) ∧
    fp32Scaled (fpNeg (st.regs src lane)) (fpSig (st.regs src lane))
        (fpExp (st.regs src lane)) -
      fp32Scaled (fpNeg (st.regs src lane)) (fpRSig (st.regs src lane))
        (fpRExp (st.regs src lane)) ≤ (2 : Int) ^ (fpExp (st.regs src lane) + 15) :=
  bf16RoundHalfUp_word_halfUlp (st.regs src lane) hE

end IntelGpu
