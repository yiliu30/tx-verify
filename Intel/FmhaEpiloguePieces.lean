-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueFullRange
public import Intel.FmhaEpilogueErase

@[expose] public section

/-!
# Piece-level state-only censuses

The state-only census of a flattened piece list reduces to per-piece
censuses (`flatten_all`). Every mul block, housekeeping group and store PC
is state-only, giving cheap compositional censuses for the epilogue prefix
without parsing the whole list.
-/

namespace IntelGpu

theorem flatten_all (pieces : List (List Nat)) (f : Nat → Bool) :
    pieces.flatten.all f = pieces.all (fun p => p.all f) := by
  induction pieces with
  | nil => rfl
  | cons p rest ih =>
      rw [List.flatten_cons, List.all_append, ih]
      rfl


set_option maxRecDepth 1000000 in
theorem w1Prefix_stateOnly : w1Prefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem secondPrefix_stateOnly : secondPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirdPrefix_stateOnly : thirdPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourthPrefix_stateOnly : fourthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifthPrefix_stateOnly : fifthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixthPrefix_stateOnly : sixthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem seventhPrefix_stateOnly : seventhPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eighthPrefix_stateOnly : eighthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem ninthPrefix_stateOnly : ninthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem tenthPrefix_stateOnly : tenthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eleventhPrefix_stateOnly : eleventhPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem twelfthPrefix_stateOnly : twelfthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirteenthPrefix_stateOnly : thirteenthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourteenthPrefix_stateOnly : fourteenthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifteenthPrefix_stateOnly : fifteenthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixteenthPrefix_stateOnly : sixteenthPrefix.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem secondHk_stateOnly : secondHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirdHk_stateOnly : thirdHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourthHk_stateOnly : fourthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifthHk_stateOnly : fifthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixthHk_stateOnly : sixthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem seventhHk_stateOnly : seventhHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eighthHk_stateOnly : eighthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem ninthHk_stateOnly : ninthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem tenthHk_stateOnly : tenthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eleventhHk_stateOnly : eleventhHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem twelfthHk_stateOnly : twelfthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirteenthHk_stateOnly : thirteenthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourteenthHk_stateOnly : fourteenthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifteenthHk_stateOnly : fifteenthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixteenthHk_stateOnly : sixteenthHk.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1787_isStore : fmhaIsStorePc 1787 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1798_isStore : fmhaIsStorePc 1798 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1809_isStore : fmhaIsStorePc 1809 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1821_isStore : fmhaIsStorePc 1821 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1832_isStore : fmhaIsStorePc 1832 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1844_isStore : fmhaIsStorePc 1844 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1855_isStore : fmhaIsStorePc 1855 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1867_isStore : fmhaIsStorePc 1867 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1878_isStore : fmhaIsStorePc 1878 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1890_isStore : fmhaIsStorePc 1890 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1901_isStore : fmhaIsStorePc 1901 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1913_isStore : fmhaIsStorePc 1913 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1924_isStore : fmhaIsStorePc 1924 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1936_isStore : fmhaIsStorePc 1936 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1947_isStore : fmhaIsStorePc 1947 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1956_isStore : fmhaIsStorePc 1956 = true := by
  decide


end IntelGpu
