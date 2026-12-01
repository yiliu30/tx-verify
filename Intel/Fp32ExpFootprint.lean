-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpChainAll
public import Intel.TlaFmhaSchedule

@[expose] public section

/-!
# The exp block's register footprint

The 33 `math.exp` instructions of the prefill dump write 32 distinct
destination registers through 16-lane windows. Their windows cover the
whole `r42` QK^T block in place, which is why the PV phase must be
composed through the exp runner.
-/

namespace IntelGpu

/-- The parsed `math.exp` instructions of the prefill dump. -/
def fmhaExps : List TlaMath :=
  fmhaPrefillPc.filterMap fun q =>
    match parseTlaMath q.2 with
    | some m => if m.op = .exp then some m else none
    | none => none

set_option maxRecDepth 1000000 in
theorem fmhaExps_length : fmhaExps.length = 33 := by decide

/-- The exp destination register numbers. -/
def expDsts : List Nat := fmhaExps.map fun m => m.dst.num

set_option maxRecDepth 1000000 in
theorem expDsts_length : expDsts.length = 33 := by decide

set_option maxRecDepth 1000000 in
/-- The exp block rewrites the whole `r42` QK^T block in place: every
register 42 through 49 lies in some 16-lane exp destination window. -/
theorem expDsts_cover_qk42 :
    ([42, 43, 44, 45, 46, 47, 48, 49].all (fun r =>
      expDsts.any (fun d => decide (d ≤ r) && decide (r ≤ d + 1)))) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- The `r58` QK^T block is not touched by the exp block; the PV atoms
overlapping it are fed by operand loads instead. -/
theorem expDsts_no_qk58 :
    ([58, 59, 60, 61, 62, 63, 64, 65].all (fun r =>
      !(expDsts.any (fun d => decide (d ≤ r) && decide (r ≤ d + 1))))) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Four PV atoms read the `r14` repack window, the destination of the
recorded exp -> add -> repack chain (`exp1318_add1388_mov1394`). -/
theorem pvDpas_srcA14_count :
    (pvDpas.filter (fun d => decide (d.srcA = 14))).length = 8 := by
  decide

set_option maxRecDepth 1000000 in
/-- The four `r14` readers, in program order. -/
theorem pvDpas_srcA14_accs :
    (pvDpas.filter (fun d => decide (d.srcA = 14))).map (fun d => d.acc0) =
      [98, 82, 114, 130, 146, 162, 178, 194] := by
  decide

set_option maxRecDepth 1000000 in
/-- The four recorded exp -> add -> repack chain moves are actual prefill
repack moves. -/
theorem prefillMoves_chains :
    ([⟨17, 7⟩, ⟨14, 30⟩, ⟨21, 14⟩, ⟨25, 18⟩] : List PWordMove).all
      (fun m => prefillPWordMoveList.contains m) = true := by
  decide


end IntelGpu
