-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLayoutFlat
public import Intel.FmhaLayoutWindows

@[expose] public section

/-!
# The flat view of the split encoding

The flat encoding of the epilogue muls and the split encoding of the
exp/add steps are two views of the same 16 lanes. `flatView` turns a
split register file into a flat one: element `e < 8` of register `r` is
`rf r e`, and element `8 + e` is `rf (r + 1) e`. Under this view the
split lane laws and the flat `writeTlaMasked` lane laws coincide, so the
epilogue chain and the exp/repack chain describe the same words.
-/

namespace IntelGpu

/-- The flat 16-element view of a split register file. -/
def flatView (rf : RegFile) : RegFile :=
  fun r e => if e < 8 then rf r e else rf (r + 1) (e - 8)

theorem flatView_lane (rf : RegFile) (d k : Nat) (hk : k < 16) :
    flatView rf d k = rf (d + k / 8) (k % 8) := by
  unfold flatView
  by_cases h : k < 8
  · have h0 : k / 8 = 0 := Nat.div_eq_of_lt h
    have h1 : k % 8 = k := Nat.mod_eq_of_lt h
    rw [ite_eq_left h, h0, h1, Nat.add_zero]
  · have h0 : k / 8 = 1 := by omega
    have h1 : k % 8 = k - 8 := by omega
    rw [ite_eq_right (by omega : ¬ k < 8), h1, h0]

theorem pExpStep_flatView (model : MufuModel) (rf : RegFile) (d s k : Nat)
    (hk : k < 16) :
    flatView (pExpStep model rf d s) d k = model.expFun (flatView rf s k) := by
  rw [flatView_lane _ d k hk, flatView_lane rf s k hk]
  exact pExpStep_flatLane model rf d s k hk

theorem pAddStep_flatView (rf : RegFile) (d s k : Nat) (hk : k < 16) :
    flatView (pAddStep rf d s) d k = flatView rf s k + 0x8000 := by
  rw [flatView_lane _ d k hk, flatView_lane rf s k hk]
  exact pAddStep_flatLane rf d s k hk

/-- The split mul viewed flat is the flat lane scale. -/
theorem splitMul_flatView (rf : RegFile) (d s j k : Nat) (hk : k < 16) :
    flatView (splitMul rf d s j) d k = fp32Mul (flatView rf s k) (rf 4 j) := by
  rw [flatView_lane _ d k hk, flatView_lane rf s k hk]
  unfold splitMul
  rw [ite_eq_left]
  · have hr : s + (d + k / 8 - d) = s + k / 8 := by omega
    rw [hr]
  · omega

/-- The flat `writeTlaMasked` lane law on the flat view. -/
theorem flatStep_flatView (rf : RegFile) (d s j k : Nat) (hk : k < 16) :
    writeTlaMasked (flatView rf) ⟨d, 0, 0, 1, 1, 1⟩ ⟨16, 0, true⟩
        (fun i => fp32Mul (flatView rf s i) (rf 4 j)) d k =
      fp32Mul (flatView rf s k) (rf 4 j) := by
  rw [writeTlaMasked_lane16 _ d _ hk]

/-- The two encodings agree on every lane of a window step. -/
theorem split_flat_agree (rf : RegFile) (d s j k : Nat) (hk : k < 16) :
    flatView (splitMul rf d s j) d k =
      writeTlaMasked (flatView rf) ⟨d, 0, 0, 1, 1, 1⟩ ⟨16, 0, true⟩
        (fun i => fp32Mul (flatView rf s i) (rf 4 j)) d k := by
  rw [splitMul_flatView rf d s j k hk, flatStep_flatView rf d s j k hk]

end IntelGpu
