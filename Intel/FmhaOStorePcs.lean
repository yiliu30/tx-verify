-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaOStore
public import Intel.FmhaOStoreCoverage
public import Intel.FmhaEpilogueNormOps

@[expose] public section

/-!
# The sixteen epilogue store PCs

The epilogue O-stores are software-pipelined among the normalization
muls. This module pins their PCs, proves the parsed instruction at
each PC, and shows the store windows are the normalization windows in
order: `r218:8`, `r210:8`, ..., `r103:8`, each a full eight-register
window of `store_block2d.ugm.d32.a64 [r1:1]`.
-/

namespace IntelGpu

/-- The PCs whose instruction parses as a plain block2d store. -/
def fmhaOStorePcs : List Nat :=
  (fmhaPrefillPc.filter (fun p => 1787 ≤ p.1 ∧ p.1 ≤ 1965)).filterMap
    (fun p => (parseTlaBlock2dPlainStore p.2).map (fun _ => p.1))

set_option maxRecDepth 1000000 in
/-- The sixteen store PCs, in program order. -/
theorem fmhaOStorePcs_eq :
    fmhaOStorePcs =
      [1787, 1798, 1809, 1821, 1832, 1844, 1855, 1867,
       1878, 1890, 1901, 1913, 1924, 1936, 1947, 1956] := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaOStorePcs_sorted : sortedNat fmhaOStorePcs = true := by
  decide

/-- PC 1798: `store_block2d.ugm.d32.a64 [r1:1], r210:8`. -/
def store1798 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r210:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1798 :
    (fmhaParsedAt 1798).bind parseTlaBlock2dPlainStore = some store1798 := by
  decide

/-- PC 1809: `store_block2d.ugm.d32.a64 [r1:1], r202:8`. -/
def store1809 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r202:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1809 :
    (fmhaParsedAt 1809).bind parseTlaBlock2dPlainStore = some store1809 := by
  decide

/-- PC 1821: `store_block2d.ugm.d32.a64 [r1:1], r7:8`. -/
def store1821 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r7:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1821 :
    (fmhaParsedAt 1821).bind parseTlaBlock2dPlainStore = some store1821 := by
  decide

/-- PC 1832: `store_block2d.ugm.d32.a64 [r1:1], r15:8`. -/
def store1832 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r15:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1832 :
    (fmhaParsedAt 1832).bind parseTlaBlock2dPlainStore = some store1832 := by
  decide

/-- PC 1844: `store_block2d.ugm.d32.a64 [r1:1], r23:8`. -/
def store1844 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r23:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1844 :
    (fmhaParsedAt 1844).bind parseTlaBlock2dPlainStore = some store1844 := by
  decide

/-- PC 1855: `store_block2d.ugm.d32.a64 [r1:1], r31:8`. -/
def store1855 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r31:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1855 :
    (fmhaParsedAt 1855).bind parseTlaBlock2dPlainStore = some store1855 := by
  decide

/-- PC 1867: `store_block2d.ugm.d32.a64 [r1:1], r39:8`. -/
def store1867 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r39:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1867 :
    (fmhaParsedAt 1867).bind parseTlaBlock2dPlainStore = some store1867 := by
  decide

/-- PC 1878: `store_block2d.ugm.d32.a64 [r1:1], r47:8`. -/
def store1878 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r47:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1878 :
    (fmhaParsedAt 1878).bind parseTlaBlock2dPlainStore = some store1878 := by
  decide

/-- PC 1890: `store_block2d.ugm.d32.a64 [r1:1], r55:8`. -/
def store1890 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r55:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1890 :
    (fmhaParsedAt 1890).bind parseTlaBlock2dPlainStore = some store1890 := by
  decide

/-- PC 1901: `store_block2d.ugm.d32.a64 [r1:1], r63:8`. -/
def store1901 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r63:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1901 :
    (fmhaParsedAt 1901).bind parseTlaBlock2dPlainStore = some store1901 := by
  decide

/-- PC 1913: `store_block2d.ugm.d32.a64 [r1:1], r71:8`. -/
def store1913 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r71:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1913 :
    (fmhaParsedAt 1913).bind parseTlaBlock2dPlainStore = some store1913 := by
  decide

/-- PC 1924: `store_block2d.ugm.d32.a64 [r1:1], r79:8`. -/
def store1924 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r79:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1924 :
    (fmhaParsedAt 1924).bind parseTlaBlock2dPlainStore = some store1924 := by
  decide

/-- PC 1936: `store_block2d.ugm.d32.a64 [r1:1], r87:8`. -/
def store1936 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r87:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1936 :
    (fmhaParsedAt 1936).bind parseTlaBlock2dPlainStore = some store1936 := by
  decide

/-- PC 1947: `store_block2d.ugm.d32.a64 [r1:1], r95:8`. -/
def store1947 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r95:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1947 :
    (fmhaParsedAt 1947).bind parseTlaBlock2dPlainStore = some store1947 := by
  decide

/-- PC 1956: `store_block2d.ugm.d32.a64 [r1:1], r103:8`. -/
def store1956 : TlaBlock2d :=
  ⟨"store_block2d.ugm.d32.a64", ⟨64, 0, true⟩, "r103:8", "[r1:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseStore1956 :
    (fmhaParsedAt 1956).bind parseTlaBlock2dPlainStore = some store1956 := by
  decide

/-- The parsed store instruction at each epilogue store PC. -/
def fmhaOStoreTable : List (Nat × TlaBlock2d) :=
  fmhaOStorePcs.filterMap (fun pc =>
    ((fmhaParsedAt pc).bind parseTlaBlock2dPlainStore).map (fun b => (pc, b)))

set_option maxRecDepth 1000000 in
theorem fmhaOStoreTable_eq :
    fmhaOStoreTable =
      [(1787, store1787), (1798, store1798), (1809, store1809), (1821, store1821),
       (1832, store1832), (1844, store1844), (1855, store1855), (1867, store1867),
       (1878, store1878), (1890, store1890), (1901, store1901), (1913, store1913),
       (1924, store1924), (1936, store1936), (1947, store1947), (1956, store1956)] := by
  decide

set_option maxRecDepth 1000000 in
/-- The 16 store windows are the normalization windows in order. -/
theorem fmhaOStoreTable_windows :
    fmhaOStoreTable.filterMap (fun q => q.2.window?) =
      fmhaOStoreBases.map (fun b => (⟨b, 8⟩ : TlaWindow)) := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaOStoreTable_opcode :
    fmhaOStoreTable.all (fun q => q.2.opcode = "store_block2d.ugm.d32.a64") = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaOStoreTable_addr :
    fmhaOStoreTable.all (fun q => q.2.addr = "[r1:1]") = true := by
  decide

end IntelGpu
