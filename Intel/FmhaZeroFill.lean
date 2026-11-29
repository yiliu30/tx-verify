-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPreLoop
public import Intel.FmhaPrefillCoverage

@[expose] public section

/-!
# The accumulator zero-fill census

The mainloop prologue contains `mov (16|M0) rX.0 = 0` statements that clear
the O accumulator (`r170`-`r201`) and the softmax sum fragment (`r162`-`r167`).
This module records the census and the zero-move value law.
-/

namespace IntelGpu

/-- The destination register of a 16-lane zero move, if the statement is one. -/
def fmhaZeroMoveReg (i : TlaInstr) : Option Nat :=
  let parsed := match parseTlaMovInstr i with
    | some m => some m
    | none => parseTlaMovPlain i
  match parsed with
  | some m =>
      match m.exec, m.dst, m.src with
      | ⟨16, 0, true⟩, .reg g, .imm 0 _ => some g.num
      | _, _, _ => none
  | none => none

/-- The destination registers of the zero moves in a PC range. -/
def fmhaZeroFillMoves (lo hi : Nat) : List Nat :=
  (fmhaPrefillPc.filter (fun p => lo ≤ p.1 ∧ p.1 ≤ hi)).filterMap
    (fun p => fmhaZeroMoveReg p.2)

/-- The sorted distinct zero-fill registers in PC 773-959. -/
def fmhaZeroFillRegs : List Nat :=
  (List.range 202).filter (fun r => (fmhaZeroFillMoves 773 959).contains r)

set_option maxRecDepth 1000000 in
/-- The prologue has 144 zero moves. -/
theorem fmhaZeroFill_count : (fmhaZeroFillMoves 773 959).length = 144 := by
  decide

set_option maxRecDepth 1000000 in
/-- They target `r4` and the full `r74`-`r201` accumulator fragment. -/
theorem fmhaZeroFill_regs :
    fmhaZeroFillRegs = 4 :: (List.range 128).map (fun i => 74 + i) := by
  decide

set_option maxRecDepth 1000000 in
/-- The full `r74`-`r201` accumulator fragment is covered. -/
theorem fmhaZeroFill_accCovered :
    (List.range 128).all (fun i => fmhaZeroFillRegs.contains (74 + i)) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- PC 776 is the representative `mov (16|M0) r4.0 = 0`. -/
theorem parseFmhaZeroMov :
    (fmhaParsedAt 776).bind parseTlaMovPlain =
      some ⟨⟨16, 0, true⟩, .reg ⟨4, 0, 0, 1, 1, 1⟩, .imm 0 .ud⟩ := by
  decide

/-- An active unit-stride zero move writes zero. -/
theorem tlaMovStep_zero (rf : RegFile) (e : Exec) (g : Grf) (j : Nat)
    (hs : g.hstride = 1) (hb : g.row * 8 + g.col ≤ j)
    (ha : e.laneActive (if e.noMask then j - (g.row * 8 + g.col)
      else e.offset + (j - (g.row * 8 + g.col))) = true) :
    tlaMovStep rf ⟨e, .reg g, .imm 0 .ud⟩ g.num j = 0#32 := by
  rw [tlaMovStep_active rf e g (.imm 0 .ud) j hb hs ha]
  rfl

/-- A 16-lane zero move writes zero to each covered element. -/
theorem tlaMovStep_zero16 (rf : RegFile) (g : Grf) (j : Nat)
    (hs : g.hstride = 1) (hb : g.row * 8 + g.col ≤ j)
    (hj : j < g.row * 8 + g.col + 16) :
    tlaMovStep rf ⟨⟨16, 0, true⟩, .reg g, .imm 0 .ud⟩ g.num j = 0#32 := by
  apply tlaMovStep_zero rf ⟨16, 0, true⟩ g j hs hb
  have hlt : j - (g.row * 8 + g.col) < 16 := by omega
  simp [Exec.laneActive, hlt]

end IntelGpu
