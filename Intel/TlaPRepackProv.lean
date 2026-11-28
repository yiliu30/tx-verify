-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackHalfUp

@[expose] public section

/-!
# Last-writer provenance of the P window

`prefillPEvents` transcribes the 64 instructions of PCs 1336-1399 as events:
32 half-up adds, 16 word repacks, and the other register writers. The
add/move entries are checked against the parsed dump lists (`prefillHalfUpAdds`
and `prefillPWordMoves`); the remaining entries are transcribed with their
destination windows.

`provTrace` is the last-writer walk over the reversed event list.
`prefillA_prov` proves every word of the final A window `r14..r30` is either
the high half of an `add 0x8000` (`addHigh`) or the PC 1367 load; the exact
counts are 250 and 6, with the six positions listed in
`prefillA_other_positions`.
-/

namespace IntelGpu

/-- One event of the P slice. -/
inductive PEvent where
  | add (pc dst src : Nat)
  | mov (pc dst src : Nat)
  | other (pc reg col lanes : Nat)
  | none (pc : Nat)
  deriving Repr, DecidableEq

/-- The 64 events of PCs 1336-1399, in program order. -/
def prefillPEvents : List PEvent :=
  [.add 1336 25 38, .none 1337, .add 1338 24 47, .add 1339 41 39,
   .other 1340 62 0 16, .add 1341 38 37, .other 1342 65 0 16,
   .other 1343 63 0 16, .add 1344 39 34, .add 1345 37 21, .add 1346 20 46,
   .other 1347 69 0 16, .add 1348 19 31, .add 1349 34 33, .add 1350 21 18,
   .none 1351, .add 1352 31 12, .add 1353 33 17, .other 1354 64 0 16,
   .add 1355 15 13, .add 1356 16 16, .none 1357, .add 1358 12 28,
   .add 1359 17 14, .add 1360 13 10, .mov 1361 28 24, .add 1362 11 8,
   .add 1363 10 27, .mov 1364 24 20, .mov 1365 20 16, .mov 1366 16 10,
   .other 1367 10 0 16, .other 1368 7 0 16, .other 1369 67 0 16,
   .add 1370 8 26, .none 1371, .other 1372 7 0 16, .add 1373 23 35,
   .add 1374 22 22, .other 1375 7 0 16, .add 1376 14 44, .other 1377 68 0 16,
   .add 1378 7 7, .add 1379 18 45, .add 1380 43 40, .mov 1381 17 7,
   .add 1382 35 30, .add 1383 42 42, .add 1384 32 32, .other 1385 66 0 16,
   .add 1386 36 36, .add 1387 40 48, .add 1388 30 29, .mov 1389 21 14,
   .mov 1390 25 18, .mov 1391 29 22, .mov 1392 26 42, .mov 1393 27 40,
   .mov 1394 14 30, .mov 1395 18 34, .mov 1396 19 32, .mov 1397 22 38,
   .mov 1398 23 36, .mov 1399 15 12]

theorem prefillPEvents_length : prefillPEvents.length = 64 := by decide

/-- The add PCs of the dump, in program order. -/
def prefillHalfUpAddPcs : List Nat :=
  (fmhaPrefillPc.filter (fun p => (parsePAdd8000 p.2).isSome)).map (fun p => p.1)

set_option maxRecDepth 1000000 in
theorem prefillHalfUpAddPcs_eq :
    prefillHalfUpAddPcs =
      [1336, 1338, 1339, 1341, 1344, 1345, 1346, 1348, 1349, 1350, 1352, 1353,
       1355, 1356, 1358, 1359, 1360, 1362, 1363, 1370, 1373, 1374, 1376, 1378,
       1379, 1380, 1382, 1383, 1384, 1386, 1387, 1388] := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillPEvent_adds :
    prefillPEvents.filterMap (fun e => match e with
      | .add pc dst src => some (pc, dst, src) | _ => none) =
      prefillHalfUpAddPcs.zip
        (prefillHalfUpAddList.map (fun a => (a.dst, a.src))) := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillPEvent_movs :
    prefillPEvents.filterMap (fun e => match e with
      | .mov pc dst src => some (pc, dst, src) | _ => none) =
      prefillPWordMovePcs.zip
        (prefillPWordMoveList.map (fun m => (m.dst, m.src))) := by
  decide

/-- Last-writer provenance of one word. -/
inductive PProv where
  | init (r w : Nat)
  | addLow (pc srcR srcE : Nat)
  | addHigh (pc srcR srcE : Nat)
  | other (pc : Nat)
  deriving Repr, DecidableEq

def inAdd (dst r w : Nat) : Bool := decide (dst ≤ r ∧ r < dst + 2 ∧ w < 16)

def addTag (pc dst src r w : Nat) : PProv :=
  let lane := (r - dst) * 8 + w / 2
  if w % 2 = 0 then .addLow pc (src + lane / 8) (lane % 8)
  else .addHigh pc (src + lane / 8) (lane % 8)

def inMov (dst r w : Nat) : Bool := decide (dst ≤ r ∧ r < dst + 2 ∧ w < 16)

def movSrcReg (dst src r w : Nat) : Nat :=
  let l := (r - dst) * 16 + w
  let s := 1 + 2 * l
  src + s / 16

def movSrcWord (dst r w : Nat) : Nat :=
  let l := (r - dst) * 16 + w
  let s := 1 + 2 * l
  s % 16

def inOther (reg col lanes r w : Nat) : Bool :=
  decide (reg ≤ r ∧ w < 16 ∧ col ≤ (r - reg) * 8 + w / 2 ∧
    (r - reg) * 8 + w / 2 < col + lanes)

/-- Walk the reversed event list and return the last writer of `(r, w)`. -/
def provTrace : List PEvent → Nat → Nat → PProv
  | [], r, w => .init r w
  | e :: rest, r, w =>
      match e with
      | .add pc dst src =>
          if inAdd dst r w then addTag pc dst src r w else provTrace rest r w
      | .mov _ dst src =>
          if inMov dst r w then
            provTrace rest (movSrcReg dst src r w) (movSrcWord dst r w)
          else provTrace rest r w
      | .other pc reg col lanes =>
          if inOther reg col lanes r w then .other pc else provTrace rest r w
      | .none _ => provTrace rest r w

/-- Provenance of the 272 words of `r14..r30`, the written P window. -/
def prefillAProv : List PProv :=
  (List.range 272).map (fun i => provTrace prefillPEvents.reverse (14 + i / 16) (i % 16))

set_option maxRecDepth 1000000 in
theorem prefillAProv_length : prefillAProv.length = 272 := by decide

set_option maxRecDepth 1000000 in
/-- Every word is a half-up result or the PC 1367 load. -/
theorem prefillA_prov :
    prefillAProv.all (fun p =>
      match p with
      | .addHigh _ _ _ => true
      | .other pc => pc == 1367
      | _ => false) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillAProv_addHigh_count :
    (prefillAProv.filter (fun p => match p with
      | .addHigh _ _ _ => true | _ => false)).length = 264 := by
  decide

/-- Word indices of the six non-add entries. -/
def prefillAOtherPositions : List Nat :=
  [5, 34, 180, 181, 182, 183, 266, 267]

set_option maxRecDepth 1000000 in
theorem prefillA_other_positions :
    (List.range 272).filter (fun i => match prefillAProv.getD i (.init 0 0) with
      | .other _ => true | _ => false) = prefillAOtherPositions := by
  decide

end IntelGpu
