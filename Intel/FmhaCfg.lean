-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPrefillCoverage

@[expose] public section

/-!
# FMHA prefill control-flow census

The prefill dump has 19 labels and 11 `jmpi` instructions (7 predicated,
4 unconditional). This module records the census and proves that every jump
target names a label in the same program.
-/

namespace IntelGpu

/-- The decoded jumps of the prefill dump. -/
def fmhaJmps : List TlaJmp :=
  fmhaPrefillPc.filterMap (fun p => parseTlaJmpInstr p.2)

/-- The labels of the prefill dump. -/
def fmhaLabels : List String :=
  fmhaPrefillPc.filterMap (fun p => match p.2 with
    | .label n => some n
    | _ => none)

set_option maxRecDepth 1000000 in
theorem fmhaJmps_length : fmhaJmps.length = 11 := by decide

set_option maxRecDepth 1000000 in
theorem fmhaLabels_length : fmhaLabels.length = 19 := by decide

set_option maxRecDepth 1000000 in
/-- 7 jumps are predicated. -/
theorem fmhaJmps_predicated :
    (fmhaJmps.filter (fun j => j.predicate ≠ "(W) jmpi")).length = 7 := by
  decide

set_option maxRecDepth 1000000 in
/-- Every jump target is a label of the program. -/
theorem fmhaJmp_targets_valid :
    fmhaJmps.all (fun j => fmhaLabels.contains j.target) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- The labels are distinct. -/
theorem fmhaLabels_nodup : fmhaLabels.Nodup := by decide

end IntelGpu
