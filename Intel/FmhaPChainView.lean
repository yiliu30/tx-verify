-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPChain
public import Intel.FmhaLayoutView

@[expose] public section

/-!
# The P chain in the flat view

The repack chain is word-level: the moved word is the high half of a
source dword. This module identifies that word with the flat view of the
source lane, so the chain law becomes a statement about flat lanes: the
high half of flat lane `l` of the added exponential is the half-up BF16
rounding of the exponential.
-/

namespace IntelGpu

/-- The moved word is the high half of the flat source lane. -/
theorem gWordAt_pMoveReg_flatView (X : RegFile) (m : PWordMove) (l : Nat)
    (hl : l < 16) :
    gWordAt (pMoveReg X m) (m.dst * 16 + l) = flatView X m.src l >>> 16 := by
  rw [gWordAt_pMoveReg_dst X m l (by omega)]
  unfold gWordAt
  rw [show (m.src * 16 + 1 + 2 * l) / 16 = m.src + l / 8 by omega,
      show (m.src * 16 + 1 + 2 * l) % 16 = 2 * (l % 8) + 1 by omega]
  rw [wordAt_odd, flatView_lane X m.src l hl]

/-- The P chain as a flat-lane statement: the high half of the added
exponential's flat lane is the half-up BF16 rounding. -/
theorem pChain_flatView (model : MufuModel) (rf : RegFile)
    (ed es ad md : Nat) (l : Nat) (hl : l < 16) :
    flatView (pAddStep (pExpStep model rf ed es) ad ed) ad l >>> 16 =
      (bf16RoundHalfUp (model.expFun (rf (es + l / 8) (l % 8)))).zeroExtend 32 := by
  rw [← gWordAt_pMoveReg_flatView (pAddStep (pExpStep model rf ed es) ad ed)
    ⟨md, ad⟩ l hl]
  exact pMove_add_exp_bf16 model rf ed es ad md l hl

end IntelGpu
