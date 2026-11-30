-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpiloguePieces

@[expose] public section

/-!
# Insertion and filter machinery for the true prefix

`insertAt` inserts a store PC into the store-erased prefix. Filtering the
store PCs back out returns the erased list (`filter_insertAt`), and the
state-only census is preserved (`all_insertAt`). The piece not-store
censuses show the erased pieces contain no store PCs.
-/

namespace IntelGpu

def insertAt : Nat → Nat → List Nat → List Nat
  | pc, 0, l => pc :: l
  | pc, n + 1, [] => [pc]
  | pc, n + 1, x :: xs => x :: insertAt pc n xs

theorem filter_insertAt (pc pos : Nat) (l : List Nat)
    (hpc : fmhaIsStorePc pc = true) :
    (insertAt pc pos l).filter (fun q => !fmhaIsStorePc q) =
      l.filter (fun q => !fmhaIsStorePc q) := by
  induction pos generalizing l with
  | zero => simp [insertAt, hpc]
  | succ n ih =>
      cases l with
      | nil => simp [insertAt, hpc]
      | cons x xs =>
          unfold insertAt
          rw [List.filter_cons, List.filter_cons]
          by_cases hx : (!fmhaIsStorePc x) = true <;> simp [hx, ih xs]


set_option maxRecDepth 1000000 in
theorem w1Prefix_notStore : w1Prefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem secondPrefix_notStore : secondPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirdPrefix_notStore : thirdPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourthPrefix_notStore : fourthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifthPrefix_notStore : fifthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixthPrefix_notStore : sixthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem seventhPrefix_notStore : seventhPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eighthPrefix_notStore : eighthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem ninthPrefix_notStore : ninthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem tenthPrefix_notStore : tenthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eleventhPrefix_notStore : eleventhPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem twelfthPrefix_notStore : twelfthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirteenthPrefix_notStore : thirteenthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourteenthPrefix_notStore : fourteenthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifteenthPrefix_notStore : fifteenthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixteenthPrefix_notStore : sixteenthPrefix.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem secondHk_notStore : secondHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirdHk_notStore : thirdHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourthHk_notStore : fourthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifthHk_notStore : fifthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixthHk_notStore : sixthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem seventhHk_notStore : seventhHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eighthHk_notStore : eighthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem ninthHk_notStore : ninthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem tenthHk_notStore : tenthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eleventhHk_notStore : eleventhHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem twelfthHk_notStore : twelfthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirteenthHk_notStore : thirteenthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourteenthHk_notStore : fourteenthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifteenthHk_notStore : fifteenthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixteenthHk_notStore : sixteenthHk.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide



theorem all_insertAt (pc pos : Nat) (l : List Nat) (f : Nat → Bool)
    (hpc : f pc = true) :
    (insertAt pc pos l).all f = l.all f := by
  induction pos generalizing l with
  | zero => simp [insertAt, hpc]
  | succ n ih =>
      cases l with
      | nil => simp [insertAt, hpc]
      | cons x xs =>
          unfold insertAt
          rw [List.all_cons, List.all_cons, ih xs]

theorem filter_flatten (pieces : List (List Nat)) (f : Nat → Bool) :
    pieces.flatten.filter f = (pieces.map (fun p => p.filter f)).flatten := by
  induction pieces with
  | nil => rfl
  | cons p rest ih =>
      simp [List.flatten_cons, List.filter_append, ih]

theorem filter_eq_self_of_all (l : List Nat) (f : Nat → Bool)
    (h : l.all f = true) : l.filter f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hx, hxs⟩ := h
      rw [List.filter_cons, hx]
      simp [ih hxs]



end IntelGpu
