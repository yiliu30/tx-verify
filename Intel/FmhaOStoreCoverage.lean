-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueAllFloat

@[expose] public section

/-!
# Epilogue O-store normalization coverage

The 76 normalization muls target `r7..r58` and `r202..r225`. The 16 O-store
windows cover 128 register rows, so the current table covers only 76 of them:

* 9 full windows (`r218`, `r210`, `r202`, `r7`, `r15`, `r23`, `r31`,
  `r39`, `r47`);
* `r55:8` is half covered (rows `r55..r58`);
* `r63`, `r71`, `r79`, `r87`, `r95`, `r103` are not covered.

This is a gap census, not a full 16-store claim. The generic
`storeWindow_fp32_value` applies exactly to the 76 covered rows.
-/

namespace IntelGpu

def fmhaOStoreBases : List Nat :=
  [218, 210, 202, 7, 15, 23, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103]

def storeCovered (base : Nat) : Nat :=
  (List.range 8).filter (fun r => fmhaNormDsts.contains (base + r)) |>.length

set_option maxRecDepth 1000000 in
theorem fmhaOStoreCoverage :
    fmhaOStoreBases.map (fun b => (b, storeCovered b)) =
      [(218, 8), (210, 8), (202, 8), (7, 8), (15, 8), (23, 8), (31, 8),
       (39, 8), (47, 8), (55, 4), (63, 0), (71, 0), (79, 0), (87, 0),
       (95, 0), (103, 0)] := by decide

set_option maxRecDepth 1000000 in
theorem fmhaOStoreCoverage_total :
    (fmhaOStoreBases.map storeCovered).sum = 76 := by decide

set_option maxRecDepth 1000000 in
theorem fmhaOStoreCoverage_full :
    (fmhaOStoreBases.filter (fun b => storeCovered b = 8)).length = 9 := by decide

set_option maxRecDepth 1000000 in
theorem fmhaOStoreCoverage_missing :
    (fmhaOStoreBases.map (fun b => 8 - storeCovered b)).sum = 52 := by decide

end IntelGpu
