-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaBf16Rne
public import Intel.FmhaPrefillCoverage

@[expose] public section

/-!
# Round-half-up BF16 conversion (the FMHA P path)

The FMHA prefill P conversion does **not** use ties-to-even. The dump adds
`0x8000:uw` to the FP32 dword (`add r38.0<1>:ud r37.0<1;1,0>:ud 0x8000:uw`)
and then takes the high 16-bit halves with a strided `:uw` move
(`mov r22.0<1>:uw r38.1<2;1,0>:uw`). That is `(w + 0x8000) >>> 16`, i.e.
round-half-up, which differs from `bf16Round` at exact ties.

This module models the half-up conversion and records the tie difference.
-/

namespace IntelGpu

/-- Round-half-up FP32 -> BF16: add half an ulp, then keep the high half. -/
def bf16RoundHalfUp (w : Word) : Bf16 := ((w + 0x8000) >>> 16).truncate 16

/-- The half-up result in the packed high-half layout. -/
def bf16RoundHalfUpWord (w : Word) : Word :=
  (bf16RoundHalfUp w).zeroExtend 32 <<< 16

/-- Adding `0x8000` in 32 bits is addition followed by a 32-bit wrap. -/
theorem add8000_toNat (x : Word) :
    (x + 0x8000).toNat = (x.toNat + 32768) % 2 ^ 32 := by
  rw [BitVec.toNat_add]
  have h8000 : BitVec.toNat (0x8000 : Word) = 32768 := by decide
  rw [h8000]

/-- A tie rounds up, unlike RNE. -/
theorem bf16RoundHalfUp_tie_up : bf16RoundHalfUp 0x3F808000 = 0x3F81 := by decide

/-- The RNE model keeps the tie down. -/
theorem bf16Round_tie_down_same_tie : bf16Round 0x3F808000 = 0x3F80 := by decide

/-- The two conversions differ exactly at a tie. -/
theorem bf16RoundHalfUp_ne_rne_tie :
    bf16RoundHalfUpWord 0x3F808000 ≠ bf16RoundWord 0x3F808000 := by
  decide

/-- Above half rounds up. -/
theorem bf16RoundHalfUp_above_half : bf16RoundHalfUp 0x3F80C000 = 0x3F81 := by decide

/-- Below half rounds down. -/
theorem bf16RoundHalfUp_below_half : bf16RoundHalfUp 0x3F807FFF = 0x3F80 := by decide

/-- Half-up also only truncates or adds one ulp. -/
theorem bf16RoundHalfUpWord_trunc_or_succ (w : Word) :
    bf16RoundHalfUpWord w = (w &&& 0xFFFF0000) ∨
      bf16RoundHalfUpWord w = (w &&& 0xFFFF0000) + 0x10000 := by
  let h : Bf16 := (w >>> 16).truncate 16
  have hw : bf16RoundHalfUpWord w = bf16ToWord (bf16RoundHalfUp w) := rfl
  have hmask : (w &&& 0xFFFF0000) = bf16ToWord h := (bf16ToWord_high w).symm
  have hsucc : (w &&& 0xFFFF0000) + 0x10000 = bf16ToWord (h + 1) := by
    rw [hmask, bf16ToWord_succ]
  rw [hw, hsucc, hmask]
  apply Or.imp (fun h1 => congrArg bf16ToWord h1) (fun h1 => congrArg bf16ToWord h1)
  have hX : (bf16RoundHalfUp w).toNat =
      ((w.toNat + 32768) % 2 ^ 32 / 65536) % 65536 := by
    unfold bf16RoundHalfUp
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, add8000_toNat,
      Nat.shiftRight_eq_div_pow]
  have hh : h.toNat = w.toNat / 65536 % 65536 := by
    show (((w >>> 16).truncate 16)).toNat = w.toNat / 65536 % 65536
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hh1 : (h + 1).toNat = (w.toNat / 65536 % 65536 + 1) % 65536 := by
    rw [BitVec.toNat_add, hh]
    have hone : BitVec.toNat (1 : Bf16) = 1 := by decide
    rw [hone, Nat.mod_add_mod]
  by_cases hc : ((w.toNat + 32768) % 2 ^ 32 / 65536) % 65536 =
      w.toNat / 65536 % 65536
  · left
    apply BitVec.eq_of_toNat_eq
    rw [hX, hh]
    exact hc
  · right
    apply BitVec.eq_of_toNat_eq
    rw [hX, hh1]
    omega

/-- The PC-1341 `add r38, r37, 0x8000:uw`. -/
def add8000 : TlaAlu :=
  ⟨.add, ⟨16, 0, true⟩, .r ⟨38, 0, 0, 1, 1, 1⟩,
    .reg ⟨37, 0, 0, 1, 1, 0⟩, .imm 32768 .w16, none⟩

set_option maxRecDepth 1000000 in
theorem parseAdd8000 :
    (fmhaParsedAt 1341).bind parseTlaAluInstr = some add8000 := by decide

/-- The add computes `r37 + 0x8000` at lane 0. -/
theorem add8000_value (st : TlaState) :
    ∃ st', tlaAluStateStep? st add8000 = some st' ∧
      st'.regs 38 0 = st.regs 37 0 + 0x8000 := by
  refine ⟨_, rfl, ?_⟩
  simp [add8000, readTlaSrcState, srcIndex, writeTlaMasked,
    Exec.laneActive, Grf.dstIndex]

/-- The instruction result is exactly the half-up rounding input. -/
theorem add8000_rounds (st : TlaState) (st' : TlaState)
    (h : tlaAluStateStep? st add8000 = some st') :
    bf16RoundHalfUp (st.regs 37 0) = (st'.regs 38 0 >>> 16).truncate 16 := by
  have hv : st'.regs 38 0 = st.regs 37 0 + 0x8000 := by
    obtain ⟨s', hs', hv'⟩ := add8000_value st
    rw [h] at hs'
    cases hs'
    exact hv'
  unfold bf16RoundHalfUp
  rw [hv]

end IntelGpu
