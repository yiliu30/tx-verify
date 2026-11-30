-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueStep

@[expose] public section

/-!
# The PC-ordered epilogue runner

`runPcs` executes a list of PCs through `fmhaEpilogueStep`. The store
steps leave the register state unchanged, which is the key fact for
reordering the software-pipelined epilogue into a mul block followed
by the stores. Each of the sixteen store PCs is discharged here.
-/

namespace IntelGpu

theorem fmhaEpilogueStep_store_state (m m1 : TlaFullMachine) (i : TlaInstr)
    (b : TlaBlock2d) (w : TlaWindow) (ctl : TlaCtl)
    (ha : parseTlaAluPlain i = none) (hs : parseTlaBlock2dPlainStore i = some b)
    (hw : b.window? = some w) (hl : b.isLoadAny = false)
    (h : fmhaEpilogueStep m i = some (m1, ctl)) : m1.state = m.state := by
  rw [fmhaEpilogueStep_store m i b ha hs] at h
  simp only [TlaBlock2d.loadStoreStep, hw, hl] at h
  cases hws : tlaBlock2dStoreW? m.state m.mem m.bti w b with
  | none => simp [hws] at h
  | some p =>
      simp [hws] at h
      obtain ⟨rfl, rfl⟩ := h
      exact tlaBlock2dStoreW?_regs m.state m.mem m.bti w b p hws

theorem fmhaEpilogueStep_mulState (m : TlaFullMachine) (e : FmhaNormMulEntry)
    (he : e ∈ fmhaNormMulEntriesAll) (st': TlaState) :
    fmhaEpilogueStep m (fmhaInstrAt e.pc) = some ({ m with state := st' }, .next) ↔
      tlaAluFloatStateStep? fp32AluModel m.state (fmhaNormMulEntryAlu e) = some st' := by
  rw [fmhaEpilogueStep_mulPC m e he]
  cases tlaAluFloatStateStep? fp32AluModel m.state (fmhaNormMulEntryAlu e) with
  | none => simp
  | some st => simp

def runPcs (m : TlaFullMachine) : List Nat → Option TlaFullMachine
  | [] => some m
  | pc :: rest => (fmhaEpilogueStep m (fmhaInstrAt pc)).bind (fun p => runPcs p.1 rest)

theorem runPcs_append (m : TlaFullMachine) (l1 l2 : List Nat) :
    runPcs m (l1 ++ l2) = (runPcs m l1).bind (fun m1 => runPcs m1 l2) := by
  induction l1 generalizing m with
  | nil => rfl
  | cons pc rest ih =>
      simp [runPcs, ih, Option.bind_assoc]

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1787 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1787) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1787) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1787) = some store1787 := by
    decide
  have hw : store1787.window? = some ⟨218, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1787 ⟨218, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1798 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1798) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1798) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1798) = some store1798 := by
    decide
  have hw : store1798.window? = some ⟨210, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1798 ⟨210, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1809 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1809) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1809) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1809) = some store1809 := by
    decide
  have hw : store1809.window? = some ⟨202, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1809 ⟨202, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1821 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1821) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1821) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1821) = some store1821 := by
    decide
  have hw : store1821.window? = some ⟨7, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1821 ⟨7, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1832 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1832) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1832) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1832) = some store1832 := by
    decide
  have hw : store1832.window? = some ⟨15, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1832 ⟨15, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1844 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1844) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1844) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1844) = some store1844 := by
    decide
  have hw : store1844.window? = some ⟨23, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1844 ⟨23, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1855 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1855) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1855) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1855) = some store1855 := by
    decide
  have hw : store1855.window? = some ⟨31, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1855 ⟨31, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1867 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1867) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1867) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1867) = some store1867 := by
    decide
  have hw : store1867.window? = some ⟨39, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1867 ⟨39, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1878 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1878) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1878) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1878) = some store1878 := by
    decide
  have hw : store1878.window? = some ⟨47, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1878 ⟨47, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1890 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1890) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1890) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1890) = some store1890 := by
    decide
  have hw : store1890.window? = some ⟨55, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1890 ⟨55, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1901 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1901) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1901) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1901) = some store1901 := by
    decide
  have hw : store1901.window? = some ⟨63, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1901 ⟨63, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1913 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1913) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1913) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1913) = some store1913 := by
    decide
  have hw : store1913.window? = some ⟨71, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1913 ⟨71, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1924 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1924) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1924) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1924) = some store1924 := by
    decide
  have hw : store1924.window? = some ⟨79, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1924 ⟨79, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1936 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1936) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1936) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1936) = some store1936 := by
    decide
  have hw : store1936.window? = some ⟨87, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1936 ⟨87, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1947 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1947) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1947) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1947) = some store1947 := by
    decide
  have hw : store1947.window? = some ⟨95, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1947 ⟨95, 8⟩ ctl ha hs hw
    (by decide) h

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_storeState1956 (m m1 : TlaFullMachine) (ctl : TlaCtl)
    (h : fmhaEpilogueStep m (fmhaInstrAt 1956) = some (m1, ctl)) :
    m1.state = m.state := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1956) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1956) = some store1956 := by
    decide
  have hw : store1956.window? = some ⟨103, 8⟩ := by decide
  exact fmhaEpilogueStep_store_state m m1 _ store1956 ⟨103, 8⟩ ctl ha hs hw
    (by decide) h

end IntelGpu
