-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpChain
public import Intel.FmhaExpBlock
public import Intel.FmhaHalfUpBlock
public import Intel.TlaPRepack

@[expose] public section

/-!
# The P value chain

One P word of the repack window is produced by the recorded three-step
chain `exp -> add 0x8000 -> word move`. This module proves the general
chain law and instantiates it at the recorded `r41 -> r29 -> r30 -> r14`
chain of the transition, whose three instructions are pinned by the exp,
half-up and repack tables.
-/

namespace IntelGpu

/-- The general `exp`, `add 0x8000`, word-move chain: the moved word is the
half-up BF16 rounding of the exponential. -/
theorem pMove_add_exp_bf16 (model : MufuModel) (rf : RegFile)
    (ed es ad md : Nat) (l : Nat) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep (pExpStep model rf ed es) ad ed) ⟨md, ad⟩)
        (md * 16 + l) =
      (bf16RoundHalfUp (model.expFun (rf (es + l / 8) (l % 8)))).zeroExtend 32 := by
  have hmov : gWordAt (pMoveReg (pAddStep (pExpStep model rf ed es) ad ed) ⟨md, ad⟩)
        (md * 16 + l) =
      gWordAt (pAddStep (pExpStep model rf ed es) ad ed) (ad * 16 + (1 + 2 * l)) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf ed es) ad ed)
      ⟨md, ad⟩ l (by omega)
    simpa [show ad * 16 + (1 + 2 * l) = ad * 16 + 1 + 2 * l by omega] using h
  rw [hmov]
  have hodd :
      gWordAt (pAddStep (pExpStep model rf ed es) ad ed) (ad * 16 + (1 + 2 * l)) =
        wordAt (pAddStep (pExpStep model rf ed es) ad ed) (ad + l / 8)
          (2 * (l % 8) + 1) := by
    unfold gWordAt
    rw [show (ad * 16 + (1 + 2 * l)) / 16 = ad + l / 8 by omega,
        show (ad * 16 + (1 + 2 * l)) % 16 = 2 * (l % 8) + 1 by omega]
  rw [hodd, wordAt_odd]
  rw [pAddStep_value (pExpStep model rf ed es) ad ed l hl]
  rw [pExpStep_value model rf ed es l hl]
  unfold bf16RoundHalfUp
  exact shift16_truncate (model.expFun (rf (es + l / 8) (l % 8)) + 0x8000)

/-- The recorded `r41 -> r29 -> r30 -> r14` chain value. -/
theorem p14_value (model : MufuModel) (rf : RegFile) (l : Nat) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 29 41) 30 29) ⟨14, 30⟩)
        (14 * 16 + l) =
      (bf16RoundHalfUp (model.expFun (rf (41 + l / 8) (l % 8)))).zeroExtend 32 :=
  pMove_add_exp_bf16 model rf 29 41 30 14 l hl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The three chain instructions are the recorded ones. -/
theorem p14_recorded :
    (1318, 29, 41) ∈ expForms ∧ (1388, 30, 29) ∈ halfUpForms ∧
      (prefillPWordMoveList.map (fun m => (m.dst, m.src))).contains (14, 30) = true ∧
        prefillPWordMovePcs.contains 1394 = true := by
  decide

end IntelGpu
