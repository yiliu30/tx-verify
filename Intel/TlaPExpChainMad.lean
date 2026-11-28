-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpChainCensus

@[expose] public section

/-!
# The mad value chain

The PC 1313 mad is `r49 = -r4.7 * r49 + r9.2` (broadcast sources). Its 16
lanes feed the second half of the add at PC 1387 (`r40 <- r48`), which the
move at PC 1393 repacks into `r27`. This module proves the value form for the
eight mad-sourced lanes:

`( -rf(4,7) * rf(49+lane) + rf(9,2) + 0x8000 ) >>> 16`.
-/

namespace IntelGpu

/-- Global mad step for the PC 1313 form: `-r4.7 * r49 + r9.2`. -/
def pMad1313 (rf : RegFile) : RegFile :=
  fun r e =>
    if 49 ≤ r ∧ r < 49 + 2 ∧ e < 8 then
      (let lane := (r - 49) * 8 + e;
       -(rf 4 7) * rf (49 + lane / 8) (lane % 8) + rf 9 2)
    else rf r e

theorem pMad1313_value (rf : RegFile) (lane : Nat) (hl : lane < 16) :
    pMad1313 rf (49 + lane / 8) (lane % 8) =
      -(rf 4 7) * rf (49 + lane / 8) (lane % 8) + rf 9 2 := by
  unfold pMad1313
  have hcond : 49 ≤ 49 + lane / 8 ∧ 49 + lane / 8 < 49 + 2 ∧ lane % 8 < 8 := by
    omega
  rw [if_pos hcond]
  simp only []
  have hlen : (49 + lane / 8 - 49) * 8 + lane % 8 = lane := by
    rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.div_add_mod]
  rw [hlen]

set_option maxRecDepth 1000000 in
/-- The mad(1313) -> add(1387) -> repack(1393) chain, lanes 8..15 of the add. -/
theorem mad1313_add1387_mov1393 (rf : RegFile) (j : Nat) (hj : j < 8) :
    gWordAt (pMoveReg (pAddStep (pMad1313 rf) 40 48) ⟨27, 40⟩) (27 * 16 + (8 + j)) =
      ((-(rf 4 7) * rf (49 + j / 8) (j % 8) + rf 9 2) + 0x8000) >>> 16 := by
  have hmov : gWordAt (pMoveReg (pAddStep (pMad1313 rf) 40 48) ⟨27, 40⟩)
        (27 * 16 + (8 + j)) =
      gWordAt (pAddStep (pMad1313 rf) 40 48) (40 * 16 + (1 + 2 * (8 + j))) := by
    have h := gWordAt_pMoveReg_dst (pAddStep (pMad1313 rf) 40 48) ⟨27, 40⟩ (8 + j)
      (by omega)
    simpa [show 40 * 16 + (1 + 2 * (8 + j)) = 40 * 16 + 1 + 2 * (8 + j) by omega] using h
  rw [hmov]
  have hodd : gWordAt (pAddStep (pMad1313 rf) 40 48) (40 * 16 + (1 + 2 * (8 + j))) =
      wordAt (pAddStep (pMad1313 rf) 40 48) (40 + (8 + j) / 8) (2 * ((8 + j) % 8) + 1) := by
    unfold gWordAt
    rw [show (40 * 16 + (1 + 2 * (8 + j))) / 16 = 40 + (8 + j) / 8 by omega,
        show (40 * 16 + (1 + 2 * (8 + j))) % 16 = 2 * ((8 + j) % 8) + 1 by omega]
  rw [hodd, wordAt_odd]
  rw [pAddStep_value (pMad1313 rf) 40 48 (8 + j) (by omega)]
  rw [show (8 + j) % 8 = j by omega,
      show (48 + (8 + j) / 8) = 49 by omega]
  have hval : pMad1313 rf 49 j = -(rf 4 7) * rf 49 j + rf 9 2 := by
    have h := pMad1313_value rf j (by omega)
    simpa [show 49 + j / 8 = 49 by omega, show j % 8 = j by omega] using h
  rw [hval]
  rw [show 49 + j / 8 = 49 by omega, show j % 8 = j by omega]

end IntelGpu
