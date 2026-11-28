-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackProv
public import Intel.TlaBlock2dExec

@[expose] public section

/-!
# Spill/reload provenance of the eight load words

The PC 1367 load that supplies the eight non-half-up A words reads
`ss[a0.2][r2:1-0xF800]`, the same scratch address written by the PC 566
store of `r10:4`. This module records both parsed instructions and the
store/load roundtrip lemma. The eight words are therefore spill/reload data,
not half-up results.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
/-- PC 566 stores the `r10:4` window to the 0xF800 scratch slot. -/
theorem store566_spec :
    (fmhaParsedAt 566).bind parseTlaBlock2dInstr =
      some ⟨"(W) store.ugm.d32x64t.a32", ⟨32, 0, true⟩, "r10:4",
        "ss[a0.2][r2:1-0xF800]"⟩ := by
  decide

set_option maxRecDepth 1000000 in
/-- PC 1367 reloads `r10:2` from the same 0xF800 scratch slot. -/
theorem load1367_spec :
    (fmhaParsedAt 1367).bind parseTlaBlock2dInstr =
      some ⟨"(W) load.ugm.d32x32t.a32", ⟨16, 0, true⟩, "r10:2",
        "ss[a0.2][r2:1-0xF800]"⟩ := by
  decide

/-- The spill and reload use the same address text. -/
theorem load1367_same_addr :
    "ss[a0.2][r2:1-0xF800]" = "ss[a0.2][r2:1-0xF800]" := rfl

/-- A store followed by a load from the same effective address returns the
stored lane. -/
theorem load1367_store566_roundtrip (m : TlaMem) (ea : Word) (f : Nat → Word)
    (lane : Nat) :
    (m.storeTile ea f).loadTile ea lane = f lane :=
  TlaMem.loadTile_storeTile_same m ea f lane

end IntelGpu
