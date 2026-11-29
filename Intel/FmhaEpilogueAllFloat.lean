-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Fp32AluConcrete

@[expose] public section

/-!
# FMHA epilogue normalization: all 76 muls

The normalization window PCs 1777-1880 contains 76 plain `mul` instructions.
This module records each one as `(pc, dstReg, src1Reg, src1Sub,
src2Sub)`, checks the table against the parsed prefill instructions, and proves
a generic per-lane value theorem for the concrete `fp32AluModel`.
-/

namespace IntelGpu

noncomputable section

/-- One normalization mul, with its destination and source sub-registers. -/
structure FmhaNormMulEntry where
  pc : Nat
  dstReg : Nat
  src1Reg : Nat
  src1Sub : Nat
  src2Sub : Nat
  deriving Repr, DecidableEq

/-- Every normalization mul in PCs 1777-1880. -/
def fmhaNormMulEntries : List FmhaNormMulEntry :=
  [ ⟨1777, 218, 74, 0, 0⟩,
    ⟨1778, 219, 75, 0, 1⟩,
    ⟨1779, 220, 76, 0, 2⟩,
    ⟨1780, 221, 77, 0, 3⟩,
    ⟨1781, 222, 78, 0, 4⟩,
    ⟨1782, 223, 79, 0, 5⟩,
    ⟨1783, 224, 80, 0, 6⟩,
    ⟨1784, 225, 81, 0, 7⟩,
    ⟨1785, 210, 82, 0, 8⟩,
    ⟨1786, 211, 83, 0, 9⟩,
    ⟨1788, 212, 84, 0, 10⟩,
    ⟨1789, 213, 85, 0, 11⟩,
    ⟨1790, 214, 86, 0, 12⟩,
    ⟨1791, 215, 87, 0, 13⟩,
    ⟨1792, 216, 88, 0, 14⟩,
    ⟨1793, 217, 89, 0, 15⟩,
    ⟨1796, 202, 90, 0, 0⟩,
    ⟨1797, 203, 91, 0, 1⟩,
    ⟨1799, 204, 92, 0, 2⟩,
    ⟨1800, 205, 93, 0, 3⟩,
    ⟨1801, 206, 94, 0, 4⟩,
    ⟨1802, 207, 95, 0, 5⟩,
    ⟨1803, 208, 96, 0, 6⟩,
    ⟨1804, 209, 97, 0, 7⟩,
    ⟨1807, 7, 98, 0, 8⟩,
    ⟨1808, 8, 99, 0, 9⟩,
    ⟨1810, 9, 100, 0, 10⟩,
    ⟨1811, 10, 101, 0, 11⟩,
    ⟨1812, 11, 102, 0, 12⟩,
    ⟨1813, 12, 103, 0, 13⟩,
    ⟨1814, 13, 104, 0, 14⟩,
    ⟨1815, 14, 105, 0, 15⟩,
    ⟨1819, 15, 106, 0, 0⟩,
    ⟨1820, 16, 107, 0, 1⟩,
    ⟨1822, 17, 108, 0, 2⟩,
    ⟨1823, 18, 109, 0, 3⟩,
    ⟨1824, 19, 110, 0, 4⟩,
    ⟨1825, 20, 111, 0, 5⟩,
    ⟨1826, 21, 112, 0, 6⟩,
    ⟨1827, 22, 113, 0, 7⟩,
    ⟨1830, 23, 114, 0, 8⟩,
    ⟨1831, 24, 115, 0, 9⟩,
    ⟨1833, 25, 116, 0, 10⟩,
    ⟨1834, 26, 117, 0, 11⟩,
    ⟨1835, 27, 118, 0, 12⟩,
    ⟨1836, 28, 119, 0, 13⟩,
    ⟨1837, 29, 120, 0, 14⟩,
    ⟨1838, 30, 121, 0, 15⟩,
    ⟨1842, 31, 122, 0, 0⟩,
    ⟨1843, 32, 123, 0, 1⟩,
    ⟨1845, 33, 124, 0, 2⟩,
    ⟨1846, 34, 125, 0, 3⟩,
    ⟨1847, 35, 126, 0, 4⟩,
    ⟨1848, 36, 127, 0, 5⟩,
    ⟨1849, 37, 128, 0, 6⟩,
    ⟨1850, 38, 129, 0, 7⟩,
    ⟨1853, 39, 130, 0, 8⟩,
    ⟨1854, 40, 131, 0, 9⟩,
    ⟨1856, 41, 132, 0, 10⟩,
    ⟨1857, 42, 133, 0, 11⟩,
    ⟨1858, 43, 134, 0, 12⟩,
    ⟨1859, 44, 135, 0, 13⟩,
    ⟨1860, 45, 136, 0, 14⟩,
    ⟨1861, 46, 137, 0, 15⟩,
    ⟨1865, 47, 138, 0, 0⟩,
    ⟨1866, 48, 139, 0, 1⟩,
    ⟨1868, 49, 140, 0, 2⟩,
    ⟨1869, 50, 141, 0, 3⟩,
    ⟨1870, 51, 142, 0, 4⟩,
    ⟨1871, 52, 143, 0, 5⟩,
    ⟨1872, 53, 144, 0, 6⟩,
    ⟨1873, 54, 145, 0, 7⟩,
    ⟨1876, 55, 146, 0, 8⟩,
    ⟨1877, 56, 147, 0, 9⟩,
    ⟨1879, 57, 148, 0, 10⟩,
    ⟨1880, 58, 149, 0, 11⟩ ]

/-- Extract the normalization tuple from one parsed statement. -/
def fmhaNormMulEntryAt (p : Nat × TlaInstr) : Option FmhaNormMulEntry :=
  match parseTlaAluPlain p.2 with
  | some a =>
      match a.op, a.dst, a.src1, a.src2 with
      | .mul, .r g, .reg g1, .reg g2 =>
          if g2.num = 4 ∧ g2.vstride = 0 then
            some ⟨p.1, g.num, g1.num, g1.col, g2.col⟩
          else none
      | _, _, _, _ => none
  | none => none

/-- The parser-derived normalization table. -/
def fmhaNormMulEntriesExtracted : List FmhaNormMulEntry :=
  (fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1880)).filterMap
    fmhaNormMulEntryAt

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- The literal table is exactly the parser-derived table. -/
theorem fmhaNormMulEntries_eq_extracted :
    fmhaNormMulEntries = fmhaNormMulEntriesExtracted := by
  decide

set_option maxRecDepth 1000000 in
/-- The normalization window has 76 muls. -/
theorem fmhaNormMulEntries_length : fmhaNormMulEntries.length = 76 := by
  decide

/-- Check that the parsed instruction at an entry's PC has the recorded shape. -/
def fmhaNormMulEntryMatches (e : FmhaNormMulEntry) : Bool :=
  match (fmhaParsedAt e.pc).bind parseTlaAluPlain with
  | some a =>
      decide (a.op = .mul) &&
      decide (a.src3 = none) &&
      (match a.dst with
        | .r g => decide (g.num = e.dstReg) && decide (g.hstride = 1)
        | _ => false) &&
      (match a.src1 with
        | .reg g => decide (g.num = e.src1Reg) && decide (g.col = e.src1Sub) &&
            decide (g.vstride = 1)
        | _ => false) &&
      (match a.src2 with
        | .reg g => decide (g.num = 4) && decide (g.col = e.src2Sub) &&
            decide (g.vstride = 0)
        | _ => false)
  | none => false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Every entry parses as its recorded `mul`, with second source `r4.j`. -/
theorem fmhaNormMulEntries_parse :
    fmhaNormMulEntries.all fmhaNormMulEntryMatches = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Every reciprocal source sub-register is one of `r4.0` through `r4.15`. -/
theorem fmhaNormMulEntries_src2Sub_lt :
    fmhaNormMulEntries.all (fun e => e.src2Sub < 16) = true := by
  decide

/-- A float multiply writes the active unit-stride destination lane and carries
the concrete FP32 multiply's half-ulp budget. -/
theorem fp32AluMul_lane_value (st : TlaState) (a : TlaAlu)
    (g g1 g2 : Grf) (i : Nat)
    (hop : a.op = .mul) (hdst : a.dst = .r g)
    (hs1 : a.src1 = .reg g1) (hs2 : a.src2 = .reg g2)
    (hs3 : a.src3 = none) (hun : g.hstride = 1)
    (hactive : a.exec.laneActive
      (if a.exec.noMask then i else a.exec.offset + i) = true)
    (hok : f32MulOk (st.regs g1.num (srcIndex g1 i))
      (st.regs g2.num (srcIndex g2 i))) :
    ∃ st', tlaAluFloatStateStep? fp32AluModel st a = some st' ∧
      st'.regs g.num (g.dstIndex i) =
        fp32Mul (st.regs g1.num (srcIndex g1 i))
          (st.regs g2.num (srcIndex g2 i)) ∧
      (f32SignedValue (st'.regs g.num (g.dstIndex i)) -
        f32SignedValue (st.regs g1.num (srcIndex g1 i)) *
          f32SignedValue (st.regs g2.num (srcIndex g2 i))).abs ≤
        f32HalfUlp (fp32Mul (st.regs g1.num (srcIndex g1 i))
          (st.regs g2.num (srcIndex g2 i))) := by
  rcases a with ⟨op, ex, dst, s1, s2, s3⟩
  simp only at hop hdst hs1 hs2 hs3
  subst hop
  subst hdst
  subst hs1
  subst hs2
  subst hs3
  let st' : TlaState :=
    { st with regs := (writeTlaMasked st.regs g ex
      (fun i => fp32AluModel.mul (readTlaSrcState st (.reg g1) i)
        (readTlaSrcState st (.reg g2) i))) }
  have hstep : tlaAluFloatStateStep? fp32AluModel st
      ⟨.mul, ex, .r g, .reg g1, .reg g2, none⟩ = some st' :=
    tlaAluFloatStateStep?_mul fp32AluModel st ex g (.reg g1) (.reg g2)
  have hdest : st'.regs g.num (g.dstIndex i) =
      fp32Mul (st.regs g1.num (srcIndex g1 i))
        (st.regs g2.num (srcIndex g2 i)) := by
    simp [st', writeTlaMasked, Grf.dstIndex, readTlaSrcState, hun, hactive,
      fp32AluModel]
  refine ⟨st', hstep, hdest, ?_⟩
  rw [hdest]
  exact fp32AluModel.mul_value _ _ hok

end

end IntelGpu
