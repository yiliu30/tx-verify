-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaLseCoverage
public import Intel.FmhaPrefillCoverage
public import Intel.TlaDispatch

@[expose] public section

/-!
# `join` reconvergence

The LSE prefill dump has 16 plain `join` instructions
(`join (16|M0) Lxxxxx`). The abstract machine models the reconvergence point
as an identity step (the `.sync` class); the divergence itself is the
`Parked` model of `Intel/Divergence.lean`, not the sequential dispatcher.
-/

namespace IntelGpu

/-- Decode a plain `join`. -/
def parseTlaJoin : TlaInstr → Option (List String)
  | .plain "join" ops => some ops
  | _ => none

/-- The joins of the LSE dump. -/
def lseJoins : List (List String) :=
  lsePc.filterMap (fun p => parseTlaJoin p.2)

set_option maxRecDepth 1000000 in
theorem lseJoins_length : lseJoins.length = 16 := by decide

set_option maxRecDepth 1000000 in
/-- PC 1981 is the first `join`. -/
theorem lseJoin_first :
    (lsePc.find? (fun p => parseTlaJoin p.2 |>.isSome)).map
      (fun p => (p.1, parseTlaJoin p.2)) =
      some (1981, some ["(16|M0)", "L25248"]) := by decide

set_option maxRecDepth 1000000 in
/-- The plain prefill dump has no `join`; reconvergence is LSE-only. -/
theorem fmhaJoin_count :
    (fmhaPrefillPc.filter (fun p => (parseTlaJoin p.2).isSome)).length = 0 := by
  decide

/-- The generic dispatcher treats `join` as an identity step. -/
theorem tlaStep?_join (m : TlaFullMachine) (ops : List String) :
    tlaStep? m (.plain "join" ops) = some (m, .next) := by
  exact tlaStep?_sync m (.plain "join" ops) rfl

end IntelGpu
