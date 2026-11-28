-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackProvChain

@[expose] public section

/-!
# Parsed exp producers of the A window

The A-window chain uses twelve `math.exp` instructions. This module records
their `(pc, dst, src)` and proves that the decoded instructions parse exactly
to the `(16|M0) math.exp rD.0<1>:f rS.0<1;1,0>:f` form. The generic
`TlaMath.value_exp` lemma then gives the MUFU value at a lane.
-/

namespace IntelGpu

/-- A `math.exp` producer: program counter, destination and source register. -/
structure PExpSpec where
  pc : Nat
  dst : Nat
  src : Nat
  deriving Repr, DecidableEq

/-- The twelve exp producers feeding the A window. -/
def prefillAExpSpecs : List PExpSpec :=
  [⟨1303, 34, 29⟩, ⟨1307, 48, 26⟩, ⟨1308, 45, 10⟩, ⟨1316, 18, 13⟩,
   ⟨1318, 29, 41⟩, ⟨1320, 21, 21⟩, ⟨1321, 10, 19⟩, ⟨1323, 44, 8⟩,
   ⟨1327, 36, 25⟩, ⟨1332, 27, 15⟩, ⟨1334, 8, 11⟩, ⟨1375, 7, 7⟩]

/-- The `(16|M0)` exp form for a destination/source pair. -/
def mkExp (dst src : Nat) : TlaMath :=
  ⟨.exp, ⟨16, 0, true⟩, ⟨dst, 0, 0, 1, 1, 1⟩, .reg ⟨src, 0, 0, 1, 1, 0⟩⟩

set_option maxRecDepth 1000000 in
/-- Every recorded producer parses to its exp form. -/
theorem prefillAExpSpecs_parse :
    prefillAExpSpecs.all (fun s =>
      ((fmhaParsedAt s.pc).bind parseTlaMath) == some (mkExp s.dst s.src)) = true := by
  decide

theorem prefillAExpSpecs_length : prefillAExpSpecs.length = 12 := by decide

set_option maxRecDepth 1000000 in
/-- The recorded PCs are exactly the stage-307 exp PC list. -/
theorem prefillAExpSpecs_pcs :
    prefillAExpSpecs.map (fun s => s.pc) = prefillAExpPcs := by
  decide

/-- The MUFU value of an exp instruction at a lane. -/
theorem TlaMath.value_exp (model : MufuModel) (rf : RegFile) (e : Exec)
    (dst : Grf) (src : TlaSrc) (i : Nat) :
    TlaMath.value model rf ⟨.exp, e, dst, src⟩ i = model.expFun (readTlaSrc rf src i) := rfl

end IntelGpu
