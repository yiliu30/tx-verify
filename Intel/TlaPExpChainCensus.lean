-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPExpChainAll

@[expose] public section

/-!
# Census of the simple exp chains

A simple chain is an A-window `addHigh` word whose:
* producer is one of the recorded exp specs;
* add source equals the exp destination;
* the last move writing the word reads the add destination.

`simpleExpChainParams` computes `(expDst, expSrc, addDst, moveDst)` for such a
word. `simpleExpChainCount` proves there are 56; `simpleExpChain_value` gives
the generic value form for each. The 8 mad-sourced simple chains are separate.
-/

namespace IntelGpu

/-- The last move writing A-window word `(r, w)`, if any. -/
def lastMoveOf (r w : Nat) : Option (Nat × Nat × Nat) :=
  prefillPEvents.reverse.findSome? (fun e => match e with
    | .mov pc dst src =>
        if dst ≤ r ∧ r < dst + 2 ∧ w < 16 then some (pc, dst, src) else none
    | _ => none)

/-- The add event with the given PC. -/
def addEventOf (pc : Nat) : Option (Nat × Nat) :=
  prefillPEvents.findSome? (fun e => match e with
    | .add pc' dst src => if pc' = pc then some (dst, src) else none
    | _ => none)

/-- Parameters `(expDst, expSrc, addDst, moveDst)` of a simple exp chain at
A-window word `i`. -/
def simpleExpChainParams (i : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match prefillAProv.getD i (.init 0 0) with
  | .addHigh pc _ _ =>
      match lastMoveOf (14 + i / 16) (i % 16), addEventOf pc, aWordSourceProv i with
      | some (_, mDst, mSrc), some (aDst, aSrc), some (.other pPc) =>
          match prefillAExpSpecs.findSome? (fun s =>
              if s.pc = pPc then some s else none) with
          | some s =>
              if mSrc = aDst ∧ aSrc = s.dst then some (s.dst, s.src, aDst, mDst)
              else none
          | none => none
      | _, _, _ => none
  | _ => none

set_option maxRecDepth 1000000 in
/-- There are 56 simple exp chains. -/
theorem simpleExpChainCount :
    ((List.range 272).filterMap simpleExpChainParams).length = 56 := by
  decide

set_option maxRecDepth 1000000 in
/-- Every simple exp chain has the generic value form. -/
theorem simpleExpChain_value (model : MufuModel) (rf : RegFile) (i : Nat)
    (eDst eSrc aDst mDst l : Nat)
    (h : simpleExpChainParams i = some (eDst, eSrc, aDst, mDst)) (hl : l < 16) :
    gWordAt (pMoveReg (pAddStep (pExpStep model rf eDst eSrc) aDst eDst) ⟨mDst, aDst⟩)
        (mDst * 16 + l) =
      (model.expFun (rf (eSrc + l / 8) (l % 8)) + 0x8000) >>> 16 :=
  exp_add_move_chain model rf eDst eSrc aDst mDst l hl


/-- A simple chain whose producer is the PC 1313 mad. -/
def simpleMadChain? (i : Nat) : Bool :=
  match prefillAProv.getD i (.init 0 0) with
  | .addHigh pc _ _ =>
      match lastMoveOf (14 + i / 16) (i % 16), addEventOf pc, aWordSourceProv i with
      | some (_, mDst, mSrc), some (aDst, _), some (.other 1313) => mSrc == aDst
      | _, _, _ => false
  | _ => false

set_option maxRecDepth 1000000 in
/-- There are 8 simple mad chains, completing 64 simple chains in total. -/
theorem simpleMadChainCount :
    ((List.range 272).filter simpleMadChain?).length = 8 := by
  decide

end IntelGpu
