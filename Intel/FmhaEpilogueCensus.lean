-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaOStorePcs

@[expose] public section

/-!
# The epilogue PC-range census

PCs 1777-1964 of the prefill dump hold 188 instructions: 128
normalization muls, 16 O-stores, 42 housekeeping operations and 2
labels. `fmhaEpilogueAluPcs_eq` pins the ALU subset to the
normalization table PCs and `fmhaEpilogueStorePcs_eq` pins the store
subset to the stage-443 list. The remaining instructions write only
`r1.5`, `r1.6`, `r1.10`, `r1.11`, `r240` and `null`, all outside the
data windows `r7..r110` and `r202..r225`.
-/

namespace IntelGpu

def fmhaEpilogueRangePcs : List Nat :=
  (fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1964)).map (fun p => p.1)

def fmhaEpilogueAluPcs : List Nat :=
  (fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1964)).filterMap
    (fun p => (parseTlaAluPlain p.2).map (fun _ => p.1))

def fmhaEpilogueStorePcs : List Nat :=
  (fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1964)).filterMap
    (fun p => (parseTlaBlock2dPlainStore p.2).map (fun _ => p.1))

def fmhaEpilogueOtherPcs : List Nat :=
  (fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1964)).filterMap
    (fun p =>
      if (parseTlaAluPlain p.2).isSome ||
          (parseTlaBlock2dPlainStore p.2).isSome then none
      else some p.1)

def fmhaEpilogueOtherInstrs : List TlaInstr :=
  (fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1964)).filterMap
    (fun p =>
      if (parseTlaAluPlain p.2).isSome ||
          (parseTlaBlock2dPlainStore p.2).isSome then none
      else some p.2)

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueRangePcs_length : fmhaEpilogueRangePcs.length = 188 := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueRangePcs_nodup : fmhaEpilogueRangePcs.Nodup := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueAluPcs_eq : fmhaEpilogueAluPcs = fmhaNormPcsAll := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueStorePcs_eq : fmhaEpilogueStorePcs = fmhaOStorePcs := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOtherPcs_eq :
    fmhaEpilogueOtherPcs =
      [1794, 1795, 1805, 1806, 1816, 1817,
       1818, 1828, 1829, 1839, 1840, 1841,
       1851, 1852, 1862, 1863, 1864, 1874,
       1875, 1885, 1886, 1887, 1897, 1898,
       1908, 1909, 1910, 1920, 1921, 1931,
       1932, 1933, 1943, 1944, 1954, 1955,
       1957, 1958, 1959, 1960, 1961, 1962,
       1963, 1964] := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOtherPcs_length : fmhaEpilogueOtherPcs.length = 44 := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueCoverage :
    fmhaEpilogueRangePcs.all (fun p =>
      fmhaEpilogueAluPcs.contains p || fmhaEpilogueStorePcs.contains p ||
      fmhaEpilogueOtherPcs.contains p) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpiloguePartition_nodup :
    (fmhaEpilogueAluPcs ++ fmhaEpilogueStorePcs ++
      fmhaEpilogueOtherPcs).Nodup := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOther_labels :
    (fmhaEpilogueOtherInstrs.filter (fun i =>
      match i with
      | .label _ => true
      | _ => false)).length = 2 := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOther_movs :
    (fmhaEpilogueOtherInstrs.filter (fun i =>
      match i with
      | .predicated op _ => op = "(W) mov"
      | _ => false)).length = 35 := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOther_ors :
    (fmhaEpilogueOtherInstrs.filter (fun i =>
      match i with
      | .predicated op _ => op = "(W) or"
      | _ => false)).length = 6 := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOther_sends :
    (fmhaEpilogueOtherInstrs.filter (fun i =>
      match i with
      | .predicated op _ => op = "(W) send.gtwy"
      | _ => false)).length = 1 := by
  decide

def fmhaEpilogueOtherDsts : List String :=
  fmhaEpilogueOtherInstrs.filterMap (fun i =>
    match i with
    | .predicated _ (_ :: dst :: _) => some dst
    | _ => none)

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOtherDsts_eq :
    fmhaEpilogueOtherDsts.eraseDups =
      ["r1.5<1>:d", "r1.6<1>:d", "r1.11<1>:d", "r1.10<1>:d",
       "r240.0<1>:f", "null", "null<1>:ud"] := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaEpilogueOtherDsts_length : fmhaEpilogueOtherDsts.length = 42 := by
  decide

/-- Destination register number of an operand string, if any. -/
def fmhaDstRegNum (s : String) : Option Nat :=
  match numRuns s with
  | n :: _ => some n
  | _ => none

set_option maxRecDepth 1000000 in
/-- Housekeeping destinations stay outside the data windows. -/
theorem fmhaEpilogueOtherDstRegs :
    (fmhaEpilogueOtherDsts.filterMap fmhaDstRegNum).all (fun r =>
      decide (r < 7 ∨ (110 < r ∧ r < 202) ∨ 225 < r)) = true := by
  decide

end IntelGpu
