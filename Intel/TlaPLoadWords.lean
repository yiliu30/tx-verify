-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExp1308

@[expose] public section

/-!
# The last eight words: the PC 1367 spill reloads

`awindow_classified` leaves exactly eight A-window words outside the
value-covered and exp-sourced classes: `r14` 5, `r16` 2, `r25` 4-7 and
`r30` 10-11. All eight have `prefillAProv = other 1367`, the block2d load
from the 0xF800 scratch slot that PC 566 spilled into.

`gWordAt_writeWindow2` gives their value shape once the load is modelled as
a two-register `writeWindow`: for a 16-lane load into `rbase:2`, word
`base*16 + w` is the low half of `f (w/2)` for even `w` and the high half
for odd `w`, where `f` is the loaded lane function. Stage 316's
`load1367_store566_roundtrip` identifies `f` with the spilled pre-block
values.

`loadWords_residual` pins the eight indices and `loadWords_prov` proves
every one of them is the PC 1367 load.
-/

namespace IntelGpu

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

/-- The word-level value of a 16-lane load into a two-register window. -/
theorem gWordAt_writeWindow2 (rf : RegFile) (base : Nat) (e : Exec) (f : Nat → Word)
    (hact : ∀ i, i < 16 → e.elementActive i = true) (w : Nat) (hw : w < 16) :
    gWordAt (writeWindow rf ⟨base, 2⟩ e f) (base * 16 + w) =
      (if w % 2 = 0 then f (w / 2) &&& 0xFFFF else f (w / 2) >>> 16) := by
  unfold gWordAt
  rw [show (base * 16 + w) / 16 = base by omega,
      show (base * 16 + w) % 16 = w by omega]
  unfold wordAt
  have hidx : (⟨base, 2⟩ : TlaWindow).index base (w / 2) = some (w / 2) := by
    unfold TlaWindow.index
    have h : base ≤ base ∧ base < base + 2 ∧ w / 2 < 8 := by omega
    rw [ite_eq_left h]
    congr 1
    rw [Nat.sub_self, Nat.zero_mul, Nat.zero_add]
  rw [writeWindow_active rf ⟨base, 2⟩ e f base (w / 2) (w / 2) hidx
    (hact (w / 2) (by omega))]

/-- The eight words that are neither value-covered nor exp-sourced. -/
def loadWords : List Nat :=
  [5, 2 * 16 + 2, 11 * 16 + 4, 11 * 16 + 5, 11 * 16 + 6, 11 * 16 + 7,
   16 * 16 + 10, 16 * 16 + 11]

set_option maxRecDepth 1000000 in
/-- Exactly these eight words are the depth-0 load class. -/
theorem loadWords_residual :
    (List.range 272).filter (fun i => addDepth i == 0) = loadWords := by
  decide

set_option maxRecDepth 1000000 in
/-- Every one of the eight is the PC 1367 load. -/
theorem loadWords_prov :
    loadWords.all (fun i =>
      match prefillAProv.getD i (.init 0 0) with
      | .other pc => pc == 1367
      | _ => false) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- They match the depth-0 census. -/
theorem loadWords_depth : loadWords.all (fun i => addDepth i == 0) = true := by
  decide

end IntelGpu
