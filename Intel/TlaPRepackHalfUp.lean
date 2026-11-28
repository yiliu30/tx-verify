-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepack
public import Intel.TlaBf16HalfUp

@[expose] public section

/-!
# Half-up provenance of the repack sources

Every word read by the P repack is an odd word (a high half) of a register,
and every such register is covered by the 16-dword destination window of one
of the 32 `add 0x8000:uw` instructions. Together with the half-up semantics of
`Intel/TlaBf16HalfUp.lean`, this identifies the A-window words as half-up
rounding candidates.

The census is static: the interleaved add/move order still has to be composed
to show that each read happens after the corresponding add.
-/

namespace IntelGpu

/-- One `(W) add (16|M0) rD.0<1>:ud rS.0<1;1,0>:ud 0x8000:uw`. -/
structure PAdd8000 where
  dst : Nat
  src : Nat
  deriving Repr, DecidableEq

/-- Decode the half-up add form. -/
def parsePAdd8000 : TlaInstr → Option PAdd8000
  | .predicated "(W) add" (e :: d :: s :: imm :: _) =>
      if e == "(16|M0)" && imm == "0x8000:uw" then
        match parseTlaDst d, parseTlaSrc s with
        | some (.reg gd), some (.reg gs) => some ⟨gd.num, gs.num⟩
        | _, _ => none
      else none
  | _ => none

theorem parsePAdd8000_first :
    parsePAdd8000 (.predicated "(W) add"
      ["(16|M0)", "r25.0<1>:ud", "r38.0<1;1,0>:ud", "0x8000:uw"]) = some ⟨25, 38⟩ := by
  decide

/-- The half-up adds of the prefill dump. -/
def prefillHalfUpAdds : List PAdd8000 :=
  fmhaPrefillPc.filterMap (fun p => parsePAdd8000 p.2)

/-- The adds in program order. -/
def prefillHalfUpAddList : List PAdd8000 :=
  [⟨25, 38⟩, ⟨24, 47⟩, ⟨41, 39⟩, ⟨38, 37⟩, ⟨39, 34⟩, ⟨37, 21⟩, ⟨20, 46⟩,
   ⟨19, 31⟩, ⟨34, 33⟩, ⟨21, 18⟩, ⟨31, 12⟩, ⟨33, 17⟩, ⟨15, 13⟩, ⟨16, 16⟩,
   ⟨12, 28⟩, ⟨17, 14⟩, ⟨13, 10⟩, ⟨11, 8⟩, ⟨10, 27⟩, ⟨8, 26⟩, ⟨23, 35⟩,
   ⟨22, 22⟩, ⟨14, 44⟩, ⟨7, 7⟩, ⟨18, 45⟩, ⟨43, 40⟩, ⟨35, 30⟩, ⟨42, 42⟩,
   ⟨32, 32⟩, ⟨36, 36⟩, ⟨40, 48⟩, ⟨30, 29⟩]

set_option maxRecDepth 1000000 in
theorem prefillHalfUpAdds_eq : prefillHalfUpAdds = prefillHalfUpAddList := by
  decide

theorem prefillHalfUpAddList_length : prefillHalfUpAddList.length = 32 := by
  decide

theorem prefillHalfUpAdds_length : prefillHalfUpAdds.length = 32 := by
  rw [prefillHalfUpAdds_eq, prefillHalfUpAddList_length]

/-- A register is covered when some add destination window `[d, d+1]`
contains it. -/
def pAddCovers (adds : List PAdd8000) (r : Nat) : Bool :=
  adds.any (fun a => a.dst ≤ r && r ≤ a.dst + 1)

set_option maxRecDepth 1000000 in
/-- Every register of the written block `r7..r26` and `r30..r44` is covered. -/
theorem prefillHalfUpAdds_cover :
    (List.range 45).all (fun r =>
      7 ≤ r && r ≤ 44 && (!(27 ≤ r) || 30 ≤ r) → pAddCovers prefillHalfUpAddList r) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Every word read by the repack comes from a half-up add destination
window. -/
theorem prefillPvATrace_halfUp :
    prefillPvATrace.all (fun g => pAddCovers prefillHalfUpAddList (g / 16)) = true := by
  decide

end IntelGpu
