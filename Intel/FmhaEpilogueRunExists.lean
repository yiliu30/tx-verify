-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueRangeTotal
public import Intel.FmhaEpilogueTruePrefix

@[expose] public section

/-!
# Run existence for the true-prefix window stores

Every true prefix executes from any machine: the per-PC total predicate is
census-checked per piece, preserved by store insertion, and lifted by
`runPcs_totalB`.
-/

namespace IntelGpu


def fmhaStepTotalB (pc : Nat) : Bool :=
  match parseTlaAluPlain (fmhaInstrAt pc) with
  | some _ => true
  | none =>
      match parseTlaBlock2dPlainStore (fmhaInstrAt pc) with
      | some b => (parseTlaAddr b.addr).isSome
      | none =>
          match classifyFmha (fmhaInstrAt pc) with
          | .mov _ => true
          | .alu _ => true
          | .send _ => true
          | .label => true
          | .sync => true
          | _ => false

theorem fmhaStepTotalB_to_prop (pc : Nat) (h : fmhaStepTotalB pc = true) :
    FmhaStepTotal pc := by
  unfold FmhaStepTotal
  unfold fmhaStepTotalB at h
  cases ha : parseTlaAluPlain (fmhaInstrAt pc) with
  | some a => simp [ha]
  | none =>
      cases hb : parseTlaBlock2dPlainStore (fmhaInstrAt pc) with
      | some b =>
          rw [ha, hb] at h
          exact h
      | none =>
          cases hc : classifyFmha (fmhaInstrAt pc) with
          | mov mv => simp [ha, hb, hc]
          | alu a => simp [ha, hb, hc]
          | send s => simp [ha, hb, hc]
          | label => simp [ha, hb, hc]
          | sync => simp [ha, hb, hc]
          | wordMov wm => rw [ha, hb, hc] at h; cases h
          | dpas d => rw [ha, hb, hc] at h; cases h
          | b2d b => rw [ha, hb, hc] at h; cases h
          | cmp c => rw [ha, hb, hc] at h; cases h
          | sel s => rw [ha, hb, hc] at h; cases h
          | bfn b => rw [ha, hb, hc] at h; cases h
          | jmp j => rw [ha, hb, hc] at h; cases h
          | syncAllwr s => rw [ha, hb, hc] at h; cases h
          | math mt => rw [ha, hb, hc] at h; cases h
          | fmhaDpas d => rw [ha, hb, hc] at h; cases h
          | other => rw [ha, hb, hc] at h; cases h

theorem runPcs_totalB (m : TlaFullMachine) (pcs : List Nat)
    (hall : pcs.all fmhaStepTotalB = true) :
    ∃ m', runPcs m pcs = some m' := by
  apply runPcs_total
  intro pc hpc
  exact fmhaStepTotalB_to_prop pc ((List.all_eq_true.mp hall) pc hpc)


set_option maxRecDepth 1000000

theorem w1Prefix_totalB : w1Prefix.all fmhaStepTotalB = true := by decide

theorem secondPrefix_totalB : secondPrefix.all fmhaStepTotalB = true := by decide

theorem thirdPrefix_totalB : thirdPrefix.all fmhaStepTotalB = true := by decide

theorem fourthPrefix_totalB : fourthPrefix.all fmhaStepTotalB = true := by decide

theorem fifthPrefix_totalB : fifthPrefix.all fmhaStepTotalB = true := by decide

theorem sixthPrefix_totalB : sixthPrefix.all fmhaStepTotalB = true := by decide

theorem seventhPrefix_totalB : seventhPrefix.all fmhaStepTotalB = true := by decide

theorem eighthPrefix_totalB : eighthPrefix.all fmhaStepTotalB = true := by decide

theorem ninthPrefix_totalB : ninthPrefix.all fmhaStepTotalB = true := by decide

theorem tenthPrefix_totalB : tenthPrefix.all fmhaStepTotalB = true := by decide

theorem eleventhPrefix_totalB : eleventhPrefix.all fmhaStepTotalB = true := by decide

theorem twelfthPrefix_totalB : twelfthPrefix.all fmhaStepTotalB = true := by decide

theorem thirteenthPrefix_totalB : thirteenthPrefix.all fmhaStepTotalB = true := by decide

theorem fourteenthPrefix_totalB : fourteenthPrefix.all fmhaStepTotalB = true := by decide

theorem fifteenthPrefix_totalB : fifteenthPrefix.all fmhaStepTotalB = true := by decide

theorem sixteenthPrefix_totalB : sixteenthPrefix.all fmhaStepTotalB = true := by decide

theorem secondHk_totalB : secondHk.all fmhaStepTotalB = true := by decide

theorem thirdHk_totalB : thirdHk.all fmhaStepTotalB = true := by decide

theorem fourthHk_totalB : fourthHk.all fmhaStepTotalB = true := by decide

theorem fifthHk_totalB : fifthHk.all fmhaStepTotalB = true := by decide

theorem sixthHk_totalB : sixthHk.all fmhaStepTotalB = true := by decide

theorem seventhHk_totalB : seventhHk.all fmhaStepTotalB = true := by decide

theorem eighthHk_totalB : eighthHk.all fmhaStepTotalB = true := by decide

theorem ninthHk_totalB : ninthHk.all fmhaStepTotalB = true := by decide

theorem tenthHk_totalB : tenthHk.all fmhaStepTotalB = true := by decide

theorem eleventhHk_totalB : eleventhHk.all fmhaStepTotalB = true := by decide

theorem twelfthHk_totalB : twelfthHk.all fmhaStepTotalB = true := by decide

theorem thirteenthHk_totalB : thirteenthHk.all fmhaStepTotalB = true := by decide

theorem fourteenthHk_totalB : fourteenthHk.all fmhaStepTotalB = true := by decide

theorem fifteenthHk_totalB : fifteenthHk.all fmhaStepTotalB = true := by decide

theorem sixteenthHk_totalB : sixteenthHk.all fmhaStepTotalB = true := by decide

theorem secondInter_totalB : secondInter.all fmhaStepTotalB = true := by decide

theorem thirdInter_totalB : thirdInter.all fmhaStepTotalB = true := by decide

theorem fourthInter_totalB : fourthInter.all fmhaStepTotalB = true := by decide

theorem fifthInter_totalB : fifthInter.all fmhaStepTotalB = true := by decide

theorem sixthInter_totalB : sixthInter.all fmhaStepTotalB = true := by decide

theorem seventhInter_totalB : seventhInter.all fmhaStepTotalB = true := by decide

theorem eighthInter_totalB : eighthInter.all fmhaStepTotalB = true := by decide

theorem ninthInter_totalB : ninthInter.all fmhaStepTotalB = true := by decide

theorem tenthInter_totalB : tenthInter.all fmhaStepTotalB = true := by decide

theorem eleventhInter_totalB : eleventhInter.all fmhaStepTotalB = true := by decide

theorem twelfthInter_totalB : twelfthInter.all fmhaStepTotalB = true := by decide

theorem thirteenthInter_totalB : thirteenthInter.all fmhaStepTotalB = true := by decide

theorem fourteenthInter_totalB : fourteenthInter.all fmhaStepTotalB = true := by decide

theorem fifteenthInter_totalB : fifteenthInter.all fmhaStepTotalB = true := by decide

theorem sixteenthInter_totalB : sixteenthInter.all fmhaStepTotalB = true := by decide

theorem store1787_totalB : fmhaStepTotalB 1787 = true := by decide

theorem store1798_totalB : fmhaStepTotalB 1798 = true := by decide

theorem store1809_totalB : fmhaStepTotalB 1809 = true := by decide

theorem store1821_totalB : fmhaStepTotalB 1821 = true := by decide

theorem store1832_totalB : fmhaStepTotalB 1832 = true := by decide

theorem store1844_totalB : fmhaStepTotalB 1844 = true := by decide

theorem store1855_totalB : fmhaStepTotalB 1855 = true := by decide

theorem store1867_totalB : fmhaStepTotalB 1867 = true := by decide

theorem store1878_totalB : fmhaStepTotalB 1878 = true := by decide

theorem store1890_totalB : fmhaStepTotalB 1890 = true := by decide

theorem store1901_totalB : fmhaStepTotalB 1901 = true := by decide

theorem store1913_totalB : fmhaStepTotalB 1913 = true := by decide

theorem store1924_totalB : fmhaStepTotalB 1924 = true := by decide

theorem store1936_totalB : fmhaStepTotalB 1936 = true := by decide

theorem store1947_totalB : fmhaStepTotalB 1947 = true := by decide

theorem store1956_totalB : fmhaStepTotalB 1956 = true := by decide

def firstTruePrefix : List Nat := w1Prefix ++ w1Inter

theorem w1Inter_totalB : w1Inter.all fmhaStepTotalB = true := by decide

theorem firstTruePrefix_totalB : firstTruePrefix.all fmhaStepTotalB = true := by
  rw [firstTruePrefix, List.all_append, w1Prefix_totalB, w1Inter_totalB]
  rfl

theorem firstTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m firstTruePrefix = some m' :=
  runPcs_totalB m _ firstTruePrefix_totalB

theorem secondFullPrefix_totalB : secondFullPrefix.all fmhaStepTotalB = true := by
  rw [show secondFullPrefix = [w1Prefix, secondPrefix, secondInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondInter_totalB]

theorem thirdFullPrefix_totalB : thirdFullPrefix.all fmhaStepTotalB = true := by
  rw [show thirdFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdInter_totalB]

theorem fourthFullPrefix_totalB : fourthFullPrefix.all fmhaStepTotalB = true := by
  rw [show fourthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthInter_totalB]

theorem fifthFullPrefix_totalB : fifthFullPrefix.all fmhaStepTotalB = true := by
  rw [show fifthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthInter_totalB]

theorem sixthFullPrefix_totalB : sixthFullPrefix.all fmhaStepTotalB = true := by
  rw [show sixthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthInter_totalB]

theorem seventhFullPrefix_totalB : seventhFullPrefix.all fmhaStepTotalB = true := by
  rw [show seventhFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhInter_totalB]

theorem eighthFullPrefix_totalB : eighthFullPrefix.all fmhaStepTotalB = true := by
  rw [show eighthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhHk_totalB, eighthPrefix_totalB, eighthInter_totalB]

theorem ninthFullPrefix_totalB : ninthFullPrefix.all fmhaStepTotalB = true := by
  rw [show ninthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhHk_totalB, eighthPrefix_totalB, eighthHk_totalB, ninthPrefix_totalB, ninthInter_totalB]

theorem tenthFullPrefix_totalB : tenthFullPrefix.all fmhaStepTotalB = true := by
  rw [show tenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhHk_totalB, eighthPrefix_totalB, eighthHk_totalB, ninthPrefix_totalB, ninthHk_totalB, tenthPrefix_totalB, tenthInter_totalB]

theorem eleventhFullPrefix_totalB : eleventhFullPrefix.all fmhaStepTotalB = true := by
  rw [show eleventhFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhHk_totalB, eighthPrefix_totalB, eighthHk_totalB, ninthPrefix_totalB, ninthHk_totalB, tenthPrefix_totalB, tenthHk_totalB, eleventhPrefix_totalB, eleventhInter_totalB]

theorem twelfthFullPrefix_totalB : twelfthFullPrefix.all fmhaStepTotalB = true := by
  rw [show twelfthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhHk_totalB, eighthPrefix_totalB, eighthHk_totalB, ninthPrefix_totalB, ninthHk_totalB, tenthPrefix_totalB, tenthHk_totalB, eleventhPrefix_totalB, eleventhHk_totalB, twelfthPrefix_totalB, twelfthInter_totalB]

theorem thirteenthFullPrefix_totalB : thirteenthFullPrefix.all fmhaStepTotalB = true := by
  rw [show thirteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhHk_totalB, eighthPrefix_totalB, eighthHk_totalB, ninthPrefix_totalB, ninthHk_totalB, tenthPrefix_totalB, tenthHk_totalB, eleventhPrefix_totalB, eleventhHk_totalB, twelfthPrefix_totalB, twelfthHk_totalB, thirteenthPrefix_totalB, thirteenthInter_totalB]

theorem fourteenthFullPrefix_totalB : fourteenthFullPrefix.all fmhaStepTotalB = true := by
  rw [show fourteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhHk_totalB, eighthPrefix_totalB, eighthHk_totalB, ninthPrefix_totalB, ninthHk_totalB, tenthPrefix_totalB, tenthHk_totalB, eleventhPrefix_totalB, eleventhHk_totalB, twelfthPrefix_totalB, twelfthHk_totalB, thirteenthPrefix_totalB, thirteenthHk_totalB, fourteenthPrefix_totalB, fourteenthInter_totalB]

theorem fifteenthFullPrefix_totalB : fifteenthFullPrefix.all fmhaStepTotalB = true := by
  rw [show fifteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhHk_totalB, eighthPrefix_totalB, eighthHk_totalB, ninthPrefix_totalB, ninthHk_totalB, tenthPrefix_totalB, tenthHk_totalB, eleventhPrefix_totalB, eleventhHk_totalB, twelfthPrefix_totalB, twelfthHk_totalB, thirteenthPrefix_totalB, thirteenthHk_totalB, fourteenthPrefix_totalB, fourteenthHk_totalB, fifteenthPrefix_totalB, fifteenthInter_totalB]

theorem sixteenthFullPrefix_totalB : sixteenthFullPrefix.all fmhaStepTotalB = true := by
  rw [show sixteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk, sixteenthPrefix, sixteenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_totalB, secondPrefix_totalB, secondHk_totalB, thirdPrefix_totalB, thirdHk_totalB, fourthPrefix_totalB, fourthHk_totalB, fifthPrefix_totalB, fifthHk_totalB, sixthPrefix_totalB, sixthHk_totalB, seventhPrefix_totalB, seventhHk_totalB, eighthPrefix_totalB, eighthHk_totalB, ninthPrefix_totalB, ninthHk_totalB, tenthPrefix_totalB, tenthHk_totalB, eleventhPrefix_totalB, eleventhHk_totalB, twelfthPrefix_totalB, twelfthHk_totalB, thirteenthPrefix_totalB, thirteenthHk_totalB, fourteenthPrefix_totalB, fourteenthHk_totalB, fifteenthPrefix_totalB, fifteenthHk_totalB, sixteenthPrefix_totalB, sixteenthInter_totalB]

theorem secondTruePrefix_totalB : secondTruePrefix.all fmhaStepTotalB = true := by
  simp only [secondTruePrefix]
  rw [all_insertAt 1787 10 _ _ store1787_totalB]
  exact secondFullPrefix_totalB

theorem secondTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m secondTruePrefix = some m' :=
  runPcs_totalB m _ secondTruePrefix_totalB

theorem thirdTruePrefix_totalB : thirdTruePrefix.all fmhaStepTotalB = true := by
  simp only [thirdTruePrefix]
  rw [all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact thirdFullPrefix_totalB

theorem thirdTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m thirdTruePrefix = some m' :=
  runPcs_totalB m _ thirdTruePrefix_totalB

theorem fourthTruePrefix_totalB : fourthTruePrefix.all fmhaStepTotalB = true := by
  simp only [fourthTruePrefix]
  rw [all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact fourthFullPrefix_totalB

theorem fourthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m fourthTruePrefix = some m' :=
  runPcs_totalB m _ fourthTruePrefix_totalB

theorem fifthTruePrefix_totalB : fifthTruePrefix.all fmhaStepTotalB = true := by
  simp only [fifthTruePrefix]
  rw [all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact fifthFullPrefix_totalB

theorem fifthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m fifthTruePrefix = some m' :=
  runPcs_totalB m _ fifthTruePrefix_totalB

theorem sixthTruePrefix_totalB : sixthTruePrefix.all fmhaStepTotalB = true := by
  simp only [sixthTruePrefix]
  rw [all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact sixthFullPrefix_totalB

theorem sixthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m sixthTruePrefix = some m' :=
  runPcs_totalB m _ sixthTruePrefix_totalB

theorem seventhTruePrefix_totalB : seventhTruePrefix.all fmhaStepTotalB = true := by
  simp only [seventhTruePrefix]
  rw [all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact seventhFullPrefix_totalB

theorem seventhTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m seventhTruePrefix = some m' :=
  runPcs_totalB m _ seventhTruePrefix_totalB

theorem eighthTruePrefix_totalB : eighthTruePrefix.all fmhaStepTotalB = true := by
  simp only [eighthTruePrefix]
  rw [all_insertAt 1855 78 _ _ store1855_totalB, all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact eighthFullPrefix_totalB

theorem eighthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m eighthTruePrefix = some m' :=
  runPcs_totalB m _ eighthTruePrefix_totalB

theorem ninthTruePrefix_totalB : ninthTruePrefix.all fmhaStepTotalB = true := by
  simp only [ninthTruePrefix]
  rw [all_insertAt 1867 90 _ _ store1867_totalB, all_insertAt 1855 78 _ _ store1855_totalB, all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact ninthFullPrefix_totalB

theorem ninthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m ninthTruePrefix = some m' :=
  runPcs_totalB m _ ninthTruePrefix_totalB

theorem tenthTruePrefix_totalB : tenthTruePrefix.all fmhaStepTotalB = true := by
  simp only [tenthTruePrefix]
  rw [all_insertAt 1878 101 _ _ store1878_totalB, all_insertAt 1867 90 _ _ store1867_totalB, all_insertAt 1855 78 _ _ store1855_totalB, all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact tenthFullPrefix_totalB

theorem tenthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m tenthTruePrefix = some m' :=
  runPcs_totalB m _ tenthTruePrefix_totalB

theorem eleventhTruePrefix_totalB : eleventhTruePrefix.all fmhaStepTotalB = true := by
  simp only [eleventhTruePrefix]
  rw [all_insertAt 1890 113 _ _ store1890_totalB, all_insertAt 1878 101 _ _ store1878_totalB, all_insertAt 1867 90 _ _ store1867_totalB, all_insertAt 1855 78 _ _ store1855_totalB, all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact eleventhFullPrefix_totalB

theorem eleventhTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m eleventhTruePrefix = some m' :=
  runPcs_totalB m _ eleventhTruePrefix_totalB

theorem twelfthTruePrefix_totalB : twelfthTruePrefix.all fmhaStepTotalB = true := by
  simp only [twelfthTruePrefix]
  rw [all_insertAt 1901 124 _ _ store1901_totalB, all_insertAt 1890 113 _ _ store1890_totalB, all_insertAt 1878 101 _ _ store1878_totalB, all_insertAt 1867 90 _ _ store1867_totalB, all_insertAt 1855 78 _ _ store1855_totalB, all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact twelfthFullPrefix_totalB

theorem twelfthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m twelfthTruePrefix = some m' :=
  runPcs_totalB m _ twelfthTruePrefix_totalB

theorem thirteenthTruePrefix_totalB : thirteenthTruePrefix.all fmhaStepTotalB = true := by
  simp only [thirteenthTruePrefix]
  rw [all_insertAt 1913 136 _ _ store1913_totalB, all_insertAt 1901 124 _ _ store1901_totalB, all_insertAt 1890 113 _ _ store1890_totalB, all_insertAt 1878 101 _ _ store1878_totalB, all_insertAt 1867 90 _ _ store1867_totalB, all_insertAt 1855 78 _ _ store1855_totalB, all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact thirteenthFullPrefix_totalB

theorem thirteenthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m thirteenthTruePrefix = some m' :=
  runPcs_totalB m _ thirteenthTruePrefix_totalB

theorem fourteenthTruePrefix_totalB : fourteenthTruePrefix.all fmhaStepTotalB = true := by
  simp only [fourteenthTruePrefix]
  rw [all_insertAt 1924 147 _ _ store1924_totalB, all_insertAt 1913 136 _ _ store1913_totalB, all_insertAt 1901 124 _ _ store1901_totalB, all_insertAt 1890 113 _ _ store1890_totalB, all_insertAt 1878 101 _ _ store1878_totalB, all_insertAt 1867 90 _ _ store1867_totalB, all_insertAt 1855 78 _ _ store1855_totalB, all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact fourteenthFullPrefix_totalB

theorem fourteenthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m fourteenthTruePrefix = some m' :=
  runPcs_totalB m _ fourteenthTruePrefix_totalB

theorem fifteenthTruePrefix_totalB : fifteenthTruePrefix.all fmhaStepTotalB = true := by
  simp only [fifteenthTruePrefix]
  rw [all_insertAt 1936 159 _ _ store1936_totalB, all_insertAt 1924 147 _ _ store1924_totalB, all_insertAt 1913 136 _ _ store1913_totalB, all_insertAt 1901 124 _ _ store1901_totalB, all_insertAt 1890 113 _ _ store1890_totalB, all_insertAt 1878 101 _ _ store1878_totalB, all_insertAt 1867 90 _ _ store1867_totalB, all_insertAt 1855 78 _ _ store1855_totalB, all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact fifteenthFullPrefix_totalB

theorem fifteenthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m fifteenthTruePrefix = some m' :=
  runPcs_totalB m _ fifteenthTruePrefix_totalB

theorem sixteenthTruePrefix_totalB : sixteenthTruePrefix.all fmhaStepTotalB = true := by
  simp only [sixteenthTruePrefix]
  rw [all_insertAt 1947 170 _ _ store1947_totalB, all_insertAt 1936 159 _ _ store1936_totalB, all_insertAt 1924 147 _ _ store1924_totalB, all_insertAt 1913 136 _ _ store1913_totalB, all_insertAt 1901 124 _ _ store1901_totalB, all_insertAt 1890 113 _ _ store1890_totalB, all_insertAt 1878 101 _ _ store1878_totalB, all_insertAt 1867 90 _ _ store1867_totalB, all_insertAt 1855 78 _ _ store1855_totalB, all_insertAt 1844 67 _ _ store1844_totalB, all_insertAt 1832 55 _ _ store1832_totalB, all_insertAt 1821 44 _ _ store1821_totalB, all_insertAt 1809 32 _ _ store1809_totalB, all_insertAt 1798 21 _ _ store1798_totalB, all_insertAt 1787 10 _ _ store1787_totalB]
  exact sixteenthFullPrefix_totalB

theorem sixteenthTrueRunExists (m : TlaFullMachine) :
    ∃ m', runPcs m sixteenthTruePrefix = some m' :=
  runPcs_totalB m _ sixteenthTruePrefix_totalB

end IntelGpu
