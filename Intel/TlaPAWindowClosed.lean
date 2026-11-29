-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpFrags
public import Intel.TlaPExp1332
public import Intel.TlaPExp1308
public import Intel.TlaPLoadWords

@[expose] public section

/-!
# Closed value coverage of the A window

Stages 342-344 value the eighteen residual A-window words. This module
records the resulting closure:

* `residualValueWords` is the explicit eighteen-word residual set;
* `residualValueWords_eq` identifies it with the census residual;
* `valueCoveredClosed` adds those words to the value-covered set;
* `valueCoveredClosed_count`: 264 of 272 words have a value theorem;
* `awindow_value_or_load_closed`: every word is valued or one of the eight
  PC 1367 load words.
-/

namespace IntelGpu

/-- The eighteen residual words, now covered by the exp-fragment theorems. -/
def residualValueWords : List Nat :=
  [4, 6, 7, 32, 33, 35, 240, 241, 244, 245, 246, 247, 264, 265,
    268, 269, 270, 271]

set_option maxRecDepth 1000000 in
/-- The explicit list is the census residual. -/
theorem residualValueWords_eq : residualValueWords = awindowResidual := by
  decide

/-- Value coverage including the exp-residual theorems. -/
def valueCoveredClosed (i : Nat) : Bool :=
  valueCovered i || residualValueWords.contains i

set_option maxRecDepth 1000000 in
/-- 264 of 272 A-window words now have a value theorem. -/
theorem valueCoveredClosed_count :
    ((List.range 272).filter valueCoveredClosed).length = 264 := by
  decide

set_option maxRecDepth 1000000 in
/-- Every A-window word is valued or one of the eight load words. -/
theorem awindow_value_or_load_closed :
    (List.range 272).all (fun i =>
      valueCoveredClosed i || decide (addDepth i == 0)) = true := by
  decide

end IntelGpu
