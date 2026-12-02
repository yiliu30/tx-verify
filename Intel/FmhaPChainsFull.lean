-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaPChains
public import Intel.FmhaPChainView

@[expose] public section

/-!
# The P chains with their registers

The sixteen recorded `exp -> add -> move` chains carry their exp/add/move
program counters and the three register fields. By the stage-543 view,
every chain's moved word is the high half of the flat lane of its added
exponential.
-/

namespace IntelGpu

/-- A recorded P chain with its registers. -/
structure PFullChain where
  expPc : Nat
  addPc : Nat
  movePc : Nat
  moveDst : Nat
  addDst : Nat
  expDst : Nat
  expSrc : Nat
  deriving Repr, DecidableEq

/-- The sixteen recorded chains, with registers. -/
def pChainsFull : List PFullChain :=
  expForms.flatMap fun e =>
    (halfUpForms.filter (fun a => a.2.2 = e.2.1 && e.1 < a.1)).flatMap fun a =>
      (moveForms.filter (fun m => m.2.2 = a.2.1 && a.1 < m.1)).map fun m =>
        ⟨e.1, a.1, m.1, m.2.1, a.2.1, e.2.1, e.2.2⟩

set_option maxRecDepth 1000000 in
theorem pChainsFull_length : pChainsFull.length = 16 := by
  decide

set_option maxRecDepth 1000000 in
/-- The exact chain table with registers. -/
theorem pChainsFull_eq :
    pChainsFull =
      [⟨1278, 1374, 1391, 29, 22, 22, 35⟩,
       ⟨1280, 1383, 1392, 26, 42, 42, 33⟩,
       ⟨1292, 1349, 1395, 18, 34, 33, 32⟩,
       ⟨1296, 1346, 1364, 24, 20, 46, 17⟩,
       ⟨1302, 1338, 1361, 28, 24, 47, 18⟩,
       ⟨1305, 1384, 1396, 19, 32, 32, 24⟩,
       ⟨1307, 1387, 1393, 27, 40, 48, 26⟩,
       ⟨1308, 1379, 1390, 25, 18, 45, 10⟩,
       ⟨1312, 1356, 1365, 20, 16, 16, 16⟩,
       ⟨1314, 1341, 1397, 22, 38, 37, 31⟩,
       ⟨1318, 1388, 1394, 14, 30, 29, 41⟩,
       ⟨1323, 1376, 1389, 21, 14, 44, 8⟩,
       ⟨1327, 1386, 1398, 23, 36, 36, 25⟩,
       ⟨1329, 1358, 1399, 15, 12, 28, 23⟩,
       ⟨1332, 1363, 1366, 16, 10, 27, 15⟩,
       ⟨1375, 1378, 1381, 17, 7, 7, 7⟩] := by
  decide

set_option maxRecDepth 1000000 in
/-- Every chain runs exp, then add, then move in program order. -/
theorem pChainsFull_ordered :
    (pChainsFull.all fun c => c.expPc < c.addPc && c.addPc < c.movePc) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- The chain move destinations cover the P window `r14..r29`. -/
theorem pChainsFull_cover :
    (List.range 16).all (fun i =>
      (pChainsFull.map (fun c => c.moveDst)).contains (14 + i)) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Every chain's moved word is the BF16 rounding of its exponential, on
every flat lane. -/
theorem pChainsFull_value (model : MufuModel) (rf : RegFile)
    (c : PFullChain) (_hc : c ∈ pChainsFull) (l : Nat) (hl : l < 16) :
    flatView (pAddStep (pExpStep model rf c.expDst c.expSrc) c.addDst c.expDst)
        c.addDst l >>> 16 =
      (bf16RoundHalfUp (model.expFun (rf (c.expSrc + l / 8) (l % 8)))).zeroExtend 32 :=
  pChain_flatView model rf c.expDst c.expSrc c.addDst c.moveDst l hl

end IntelGpu
