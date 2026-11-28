-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackProv

@[expose] public section

/-!
# Sources of the 32 half-up adds

For each of the 32 `add 0x8000` instructions and each of their 16 lanes, the
high word of the source dword is traced back through the events before that
add. The census is:

* 356 words are initial state (produced before PC 1336);
* 140 are earlier half-up results (`addHigh`);
* 16 are the `math.exp` at PC 1375, all feeding the add at PC 1378.

So the only in-slice MUFU producer feeding the half-up block is the PC 1375
exponential; the other sources come from the state at slice entry or from
earlier adds in the block.
-/

namespace IntelGpu

/-- Indices of the 32 add events in `prefillPEvents`. -/
def prefillAddIndices : List Nat :=
  [0, 2, 3, 5, 8, 9, 10, 12, 13, 14, 16, 17, 19, 20, 22, 23, 24, 26, 27,
   34, 37, 38, 40, 42, 43, 44, 46, 47, 48, 50, 51, 52]

set_option maxRecDepth 1000000 in
theorem prefillAddIndices_eq :
    prefillAddIndices =
      (List.range prefillPEvents.length).filter (fun i => match prefillPEvents.getD i (.none 0) with
        | .add _ _ _ => true | _ => false) := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillAddIndices_length : prefillAddIndices.length = 32 := by decide

/-- Provenance of the high source word of lane `lane` of the add at event
index `idx`. -/
def addSourceKind (idx lane : Nat) : PProv :=
  match prefillPEvents.getD idx (.none 0) with
  | .add _ _ src =>
      provTrace (prefillPEvents.take idx).reverse (src + lane / 8) (2 * (lane % 8) + 1)
  | _ => .init 0 0

/-- The 512 source words of the 32 half-up adds. -/
def prefillAddSourceProvs : List PProv :=
  prefillAddIndices.flatMap (fun idx =>
    (List.range 16).map (fun lane => addSourceKind idx lane))

set_option maxRecDepth 1000000 in
theorem prefillAddSourceProvs_length : prefillAddSourceProvs.length = 512 := by decide

set_option maxRecDepth 1000000 in
theorem prefillAddSourceProvs_init :
    (prefillAddSourceProvs.filter (fun p => match p with
      | .init _ _ => true | _ => false)).length = 356 := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillAddSourceProvs_addHigh :
    (prefillAddSourceProvs.filter (fun p => match p with
      | .addHigh _ _ _ => true | _ => false)).length = 140 := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillAddSourceProvs_other :
    (prefillAddSourceProvs.filter (fun p => match p with
      | .other _ => true | _ => false)).length = 16 := by
  decide

set_option maxRecDepth 1000000 in
/-- Every non-add, non-init source is the PC 1375 exponential. -/
theorem prefillAddSourceProvs_other_pc :
    (prefillAddSourceProvs.filterMap (fun p => match p with
      | .other pc => some pc | _ => none)).all (fun pc => pc == 1375) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- All 16 lanes of the add at PC 1378 (event index 42) read the PC 1375
exponential. -/
theorem add1378_source :
    ((List.range 16).map (fun lane => addSourceKind 42 lane)) =
      List.replicate 16 (.other 1375) := by
  decide

end IntelGpu
