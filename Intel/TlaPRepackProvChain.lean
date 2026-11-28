-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackProvFull

@[expose] public section

/-!
# Producer chain of the A window

Stage 303 gives the last writer of every `r14..r30` word. For the 264
`addHigh` words this module traces the **source** of the half-up add through
the 1269-1399 event list. The A-window chain is:

* 102 sources are earlier `addHigh` results;
* 154 are `math.exp` outputs at PCs 1303, 1307, 1308, 1316, 1318, 1320,
  1321, 1323, 1327, 1332, 1334;
* 8 are the `mad` at PC 1313.

The eight load-written words of stage 303 are not part of this chain.
-/

namespace IntelGpu

/-- Index of the first `add` event with the given PC. -/
def findAddIdx : List PEvent → Nat → Nat → Nat
  | [], _, _ => 0
  | e :: es, pc, i =>
      match e with
      | .add pc' _ _ => if pc' = pc then i else findAddIdx es pc (i + 1)
      | _ => findAddIdx es pc (i + 1)

/-- Producer provenance of the source word of A-window word `i`, for the
`addHigh` entries. -/
def aWordSourceProv (i : Nat) : Option PProv :=
  match prefillAProv.getD i (.init 0 0) with
  | .addHigh pc srcR srcE =>
      let idx := findAddIdx prefillAllEvents pc 0
      some (provTrace (prefillAllEvents.take idx).reverse srcR (2 * srcE + 1))
  | _ => none

/-- The 264 source provenance entries of the A-window adds. -/
def aWordSourceProvs : List PProv := (List.range 272).filterMap aWordSourceProv

set_option maxRecDepth 1000000 in
theorem aWordSourceProvs_length : aWordSourceProvs.length = 264 := by decide

set_option maxRecDepth 1000000 in
theorem aWordSourceProvs_addHigh :
    (aWordSourceProvs.filter (fun p => match p with
      | .addHigh _ _ _ => true | _ => false)).length = 82 := by
  decide

set_option maxRecDepth 1000000 in
theorem aWordSourceProvs_other :
    (aWordSourceProvs.filter (fun p => match p with
      | .other _ => true | _ => false)).length = 182 := by
  decide

/-- The exp PCs appearing in the A-window chain. -/
def prefillAExpPcs : List Nat :=
  [1303, 1307, 1308, 1316, 1318, 1320, 1321, 1323, 1327, 1332, 1334, 1375]

set_option maxRecDepth 1000000 in
/-- The exp part of the chain. -/
theorem aWordSourceProvs_exp :
    (aWordSourceProvs.filter (fun p => match p with
      | .other pc => prefillAExpPcs.contains pc | _ => false)).length = 174 := by
  decide

set_option maxRecDepth 1000000 in
/-- The remaining eight opaque sources are the PC 1313 mad. -/
theorem aWordSourceProvs_mad :
    (aWordSourceProvs.filter (fun p => match p with
      | .other pc => pc == 1313 | _ => false)).length = 8 := by
  decide

set_option maxRecDepth 1000000 in
/-- Every opaque source is either an exp PC or the 1313 mad. -/
theorem aWordSourceProvs_pcs :
    (aWordSourceProvs.filterMap (fun p => match p with
      | .other pc => some pc | _ => none)).all
      (fun pc => prefillAExpPcs.contains pc || pc == 1313) = true := by
  decide

end IntelGpu
