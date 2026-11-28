-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackProvSpec
public import Intel.TlaPRepackA

@[expose] public section

/-!
# A global exp -> add -> repack chain

The ALU/math steps use a flat per-window register view, while the repack uses
the global `(register, dword)` view. This module defines the global P-steps
`pExpStep` and `pAddStep` (16 lanes from element zero) and proves the first
complete value chain:

`math.exp` (PC 1375) -> `add 0x8000` (PC 1378) -> repack (PC 1381).

For lane `l`, the repacked A word is
`(expFun source + 0x8000) >>> 16`, i.e. the half-up high half of the MUFU
output. The dispatcher's flat-window model is separated; the two views agree
on their respective windows.
-/

namespace IntelGpu

/-- Global 16-lane exp step from element zero. -/
def pExpStep (model : MufuModel) (rf : RegFile) (dst src : Nat) : RegFile :=
  fun r e =>
    if dst ≤ r ∧ r < dst + 2 ∧ e < 8 then
      let lane := (r - dst) * 8 + e
      model.expFun (rf (src + lane / 8) (lane % 8))
    else rf r e

/-- Global 16-lane `add 0x8000` step from element zero. -/
def pAddStep (rf : RegFile) (dst src : Nat) : RegFile :=
  fun r e =>
    if dst ≤ r ∧ r < dst + 2 ∧ e < 8 then
      let lane := (r - dst) * 8 + e
      rf (src + lane / 8) (lane % 8) + 0x8000
    else rf r e

theorem pExpStep_value (model : MufuModel) (rf : RegFile) (dst src lane : Nat)
    (hl : lane < 16) :
    pExpStep model rf dst src (dst + lane / 8) (lane % 8) =
      model.expFun (rf (src + lane / 8) (lane % 8)) := by
  unfold pExpStep
  have hcond : dst ≤ dst + lane / 8 ∧ dst + lane / 8 < dst + 2 ∧ lane % 8 < 8 := by
    omega
  rw [if_pos hcond]
  simp only []
  have hlen : (dst + lane / 8 - dst) * 8 + lane % 8 = lane := by
    rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.div_add_mod]
  rw [hlen]

theorem pAddStep_value (rf : RegFile) (dst src lane : Nat) (hl : lane < 16) :
    pAddStep rf dst src (dst + lane / 8) (lane % 8) =
      rf (src + lane / 8) (lane % 8) + 0x8000 := by
  unfold pAddStep
  have hcond : dst ≤ dst + lane / 8 ∧ dst + lane / 8 < dst + 2 ∧ lane % 8 < 8 := by
    omega
  rw [if_pos hcond]
  simp only []
  have hlen : (dst + lane / 8 - dst) * 8 + lane % 8 = lane := by
    rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.div_add_mod]
  rw [hlen]

set_option maxRecDepth 1000000 in
/-- The exp(1375) -> add(1378) -> repack(1381) value chain for lane `l`. -/
theorem exp1375_add1378_mov1381 (model : MufuModel) (rf : RegFile) (l : Nat)
    (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + l) =
      (model.expFun (rf (7 + l / 8) (l % 8)) + 0x8000) >>> 16 := by
  have hmov : gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩)
        (17 * 16 + l) =
      gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (7 * 16 + (1 + 2 * l)) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩ l
      (by omega)
    simpa [show 7 * 16 + (1 + 2 * l) = 7 * 16 + 1 + 2 * l by omega] using h
  rw [hmov]
  have hodd : gWordAt (pAddStep (pExpStep model rf 7 7) 7 7) (7 * 16 + (1 + 2 * l)) =
      wordAt (pAddStep (pExpStep model rf 7 7) 7 7) (7 + l / 8) (2 * (l % 8) + 1) := by
    unfold gWordAt
    rw [show (7 * 16 + (1 + 2 * l)) / 16 = 7 + l / 8 by omega,
        show (7 * 16 + (1 + 2 * l)) % 16 = 2 * (l % 8) + 1 by omega]
  rw [hodd, wordAt_odd]
  rw [pAddStep_value (pExpStep model rf 7 7) 7 7 l hl]
  rw [pExpStep_value model rf 7 7 l hl]


theorem shift16_truncate (w : Word) :
    BitVec.ushiftRight w 16 =
      BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.ushiftRight w 16)) := by
  bv_decide

/-- The chain expressed with `bf16RoundHalfUp`. -/
theorem exp1375_add1378_mov1381_bf16 (model : MufuModel) (rf : RegFile) (l : Nat)
    (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep (pExpStep model rf 7 7) 7 7) ⟨17, 7⟩) (17 * 16 + l) =
      (bf16RoundHalfUp (model.expFun (rf (7 + l / 8) (l % 8)))).zeroExtend 32 := by
  rw [exp1375_add1378_mov1381 model rf l hl]
  unfold bf16RoundHalfUp
  exact shift16_truncate (model.expFun (rf (7 + l / 8) (l % 8)) + 0x8000)

end IntelGpu

