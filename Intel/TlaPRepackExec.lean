-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepack
public import Intel.TlaFmhaWindow

@[expose] public section

/-!
# Executing the P repack block

`Intel/TlaWordMove.lean` gives the register-file step of one `:uw` repack
move and `Intel/TlaDispatch.lean` classifies the form as `.wordMov`. This
module runs the sixteen real prefill instructions through the FMHA dispatcher
and proves that the resulting register file is exactly the `pRunReg` block of
`Intel/TlaPRepack.lean`, so the 256-word A-window table applies to the
machine-level execution.
-/

namespace IntelGpu

/-- The sixteen repack instructions of the prefill dump, in program order. -/
def prefillPWordInstrs : List TlaInstr :=
  (fmhaPrefillPc.filter (fun p => (parsePWordMove p.2).isSome)).map (fun p => p.2)

set_option maxRecDepth 1000000 in
theorem prefillPWordInstrs_parse :
    prefillPWordInstrs.filterMap parsePWordMove = prefillPWordMoveList := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillPWordInstrs_all :
    prefillPWordInstrs.all (fun i => (parsePWordMove i).isSome) = true := by
  decide

/-- Running a straight-line list of word moves applies `pRunReg`. -/
theorem runFmha_cons (m : TlaFullMachine) (i : TlaInstr) (is : List TlaInstr) :
    runFmha m (i :: is) =
      runFmha ((tlaStepFmha? m i).map Prod.fst |>.getD m) is := rfl

theorem runFmha_wordMoves (m : TlaFullMachine) (is : List TlaInstr) (ms : List PWordMove)
    (h : is.filterMap parsePWordMove = ms)
    (hall : ∀ i ∈ is, (parsePWordMove i).isSome) :
    (runFmha m is).state.regs = pRunReg m.state.regs ms := by
  induction is generalizing m ms with
  | nil =>
      simp at h
      subst h
      rfl
  | cons i is ih =>
      have hi : (parsePWordMove i).isSome := hall i (by simp)
      cases hp : parsePWordMove i with
      | none => simp [hp] at hi
      | some wm =>
          simp only [List.filterMap_cons, hp, Option.toList_some] at h
          subst h
          have hcls : classifyFmha i = .wordMov wm := classifyFmha_wordMov i wm hp
          have hstep := tlaStepFmha?_wordMov m i wm hcls
          have htail := ih
            (m := { m with state := { m.state with regs := pMoveReg m.state.regs wm } })
            (ms := is.filterMap parsePWordMove) rfl
            (by intro j hj; exact hall j (by simp [hj]))
          rw [runFmha_cons, hstep]
          simp only [Option.map_some, Option.getD_some]
          rw [htail]
          rfl

/-- The dispatcher run over the sixteen real instructions is the `pRunReg`
block on the register file. -/
theorem runFmha_prefillPWord (m : TlaFullMachine) :
    (runFmha m prefillPWordInstrs).state.regs =
      pRunReg m.state.regs prefillPWordMoveList :=
  runFmha_wordMoves m prefillPWordInstrs prefillPWordMoveList
    prefillPWordInstrs_parse
    (by
      intro i hi
      have := (List.all_eq_true.mp prefillPWordInstrs_all) i hi
      simpa using this)

/-- Every word of the final A window after the dispatcher run is the traced
source word. -/
theorem runFmha_prefillPvA (m : TlaFullMachine) (i : Nat) (hi : i < 272) :
    gWordAt (runFmha m prefillPWordInstrs).state.regs (14 * 16 + i) =
      gWordAt m.state.regs (prefillPvATrace.getD i 0) := by
  rw [runFmha_prefillPWord, gWordAt_pRunReg, prefillPvATrace_getD i hi]

end IntelGpu
