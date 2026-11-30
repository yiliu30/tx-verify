-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueFrames

@[expose] public section

/-!
# The float-aware epilogue step

`fmhaEpilogueStep` runs the epilogue range with the verified FP32 model:
instructions that parse as table ALU ops use `tlaAluFloatStateStep?`, plain
block2d stores use the store semantics, and everything else falls back to
the FMHA dispatcher. The bridge lemmas connect the step to every mul PC of
the normalization table, every store PC, and the housekeeping PCs.
-/

namespace IntelGpu

def fmhaEpilogueStep (m : TlaFullMachine) (i : TlaInstr) : Option (TlaFullMachine × TlaCtl) :=
  match parseTlaAluPlain i with
  | some a =>
      (tlaAluFloatStateStep? fp32AluModel m.state a).map
        (fun st => ({ m with state := st }, .next))
  | none =>
      match parseTlaBlock2dPlainStore i with
      | some b =>
          (TlaBlock2d.loadStoreStep m.state m.mem m.bti b).map
            (fun p => ({ m with state := p.1, mem := p.2 }, .next))
      | none => tlaStepFmha? m i

theorem fmhaEpilogueStep_alu (m : TlaFullMachine) (i : TlaInstr) (a : TlaAlu)
    (h : parseTlaAluPlain i = some a) :
    fmhaEpilogueStep m i =
      (tlaAluFloatStateStep? fp32AluModel m.state a).map
        (fun st => ({ m with state := st }, .next)) := by
  simp [fmhaEpilogueStep, h]

theorem fmhaEpilogueStep_store (m : TlaFullMachine) (i : TlaInstr) (b : TlaBlock2d)
    (ha : parseTlaAluPlain i = none) (h : parseTlaBlock2dPlainStore i = some b) :
    fmhaEpilogueStep m i =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti b).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  simp [fmhaEpilogueStep, ha, h]

theorem fmhaEpilogueStep_other (m : TlaFullMachine) (i : TlaInstr)
    (ha : parseTlaAluPlain i = none) (hs : parseTlaBlock2dPlainStore i = none) :
    fmhaEpilogueStep m i = tlaStepFmha? m i := by
  simp [fmhaEpilogueStep, ha, hs]

theorem fmhaInstrAt_parseAlu {pc : Nat} {a : TlaAlu}
    (h : (fmhaParsedAt pc).bind parseTlaAluPlain = some a) :
    parseTlaAluPlain (fmhaInstrAt pc) = some a := by
  cases hpd : fmhaParsedAt pc with
  | none => simp [hpd] at h
  | some i =>
      simp [hpd] at h
      simpa [fmhaInstrAt, hpd] using h

theorem fmhaEpilogueStep_mulPC (m : TlaFullMachine) (e : FmhaNormMulEntry)
    (he : e ∈ fmhaNormMulEntriesAll) :
    fmhaEpilogueStep m (fmhaInstrAt e.pc) =
      (tlaAluFloatStateStep? fp32AluModel m.state (fmhaNormMulEntryAlu e)).map
        (fun st => ({ m with state := st }, .next)) := by
  apply fmhaEpilogueStep_alu
  exact fmhaInstrAt_parseAlu (of_decide_eq_true
    ((List.all_eq_true.mp fmhaNormMulEntriesAll_alu) e he))


set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1787 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1787) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1787).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1787) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1787) = some store1787 := by
    decide
  exact fmhaEpilogueStep_store m _ store1787 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1798 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1798) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1798).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1798) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1798) = some store1798 := by
    decide
  exact fmhaEpilogueStep_store m _ store1798 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1809 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1809) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1809).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1809) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1809) = some store1809 := by
    decide
  exact fmhaEpilogueStep_store m _ store1809 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1821 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1821) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1821).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1821) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1821) = some store1821 := by
    decide
  exact fmhaEpilogueStep_store m _ store1821 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1832 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1832) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1832).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1832) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1832) = some store1832 := by
    decide
  exact fmhaEpilogueStep_store m _ store1832 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1844 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1844) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1844).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1844) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1844) = some store1844 := by
    decide
  exact fmhaEpilogueStep_store m _ store1844 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1855 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1855) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1855).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1855) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1855) = some store1855 := by
    decide
  exact fmhaEpilogueStep_store m _ store1855 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1867 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1867) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1867).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1867) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1867) = some store1867 := by
    decide
  exact fmhaEpilogueStep_store m _ store1867 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1878 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1878) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1878).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1878) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1878) = some store1878 := by
    decide
  exact fmhaEpilogueStep_store m _ store1878 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1890 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1890) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1890).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1890) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1890) = some store1890 := by
    decide
  exact fmhaEpilogueStep_store m _ store1890 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1901 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1901) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1901).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1901) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1901) = some store1901 := by
    decide
  exact fmhaEpilogueStep_store m _ store1901 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1913 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1913) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1913).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1913) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1913) = some store1913 := by
    decide
  exact fmhaEpilogueStep_store m _ store1913 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1924 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1924) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1924).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1924) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1924) = some store1924 := by
    decide
  exact fmhaEpilogueStep_store m _ store1924 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1936 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1936) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1936).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1936) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1936) = some store1936 := by
    decide
  exact fmhaEpilogueStep_store m _ store1936 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1947 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1947) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1947).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1947) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1947) = some store1947 := by
    decide
  exact fmhaEpilogueStep_store m _ store1947 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStep_store1956 (m : TlaFullMachine) :
    fmhaEpilogueStep m (fmhaInstrAt 1956) =
      (TlaBlock2d.loadStoreStep m.state m.mem m.bti store1956).map
        (fun p => ({ m with state := p.1, mem := p.2 }, .next)) := by
  have ha : parseTlaAluPlain (fmhaInstrAt 1956) = none := by decide
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt 1956) = some store1956 := by
    decide
  exact fmhaEpilogueStep_store m _ store1956 ha hs

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOther_none :
    fmhaEpilogueOtherPcs.all (fun pc =>
      (parseTlaAluPlain (fmhaInstrAt pc)).isNone &&
      (parseTlaBlock2dPlainStore (fmhaInstrAt pc)).isNone) = true := by
  decide

theorem fmhaEpilogueStep_otherPC (m : TlaFullMachine) {pc : Nat}
    (h : pc ∈ fmhaEpilogueOtherPcs) :
    fmhaEpilogueStep m (fmhaInstrAt pc) = tlaStepFmha? m (fmhaInstrAt pc) := by
  have hall := (List.all_eq_true.mp fmhaEpilogueOther_none) pc h
  have ha : parseTlaAluPlain (fmhaInstrAt pc) = none := by
    have h1 := (Bool.and_eq_true_iff.mp hall).1
    exact Option.isNone_iff_eq_none.mp h1
  have hs : parseTlaBlock2dPlainStore (fmhaInstrAt pc) = none := by
    have h2 := (Bool.and_eq_true_iff.mp hall).2
    exact Option.isNone_iff_eq_none.mp h2
  exact fmhaEpilogueStep_other m _ ha hs

end IntelGpu
