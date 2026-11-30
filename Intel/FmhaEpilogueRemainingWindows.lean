-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueSecondWindow

@[expose] public section

/-!
# The remaining epilogue windows, end to end

Windows 3-16 of the epilogue normalization (PCs 1796-1953) execute in
PC order, eight muls each. Every window is anchored to its eight-entry
slice of the parser-derived table, and each run proves the `fp32Mul`
values of the destination registers across all 16 lanes.
-/

namespace IntelGpu

def thirdNormEntries : List FmhaNormMulEntry :=
  [⟨1796, 202, 90, 0, 0⟩, ⟨1797, 203, 91, 0, 1⟩,
   ⟨1799, 204, 92, 0, 2⟩, ⟨1800, 205, 93, 0, 3⟩,
   ⟨1801, 206, 94, 0, 4⟩, ⟨1802, 207, 95, 0, 5⟩,
   ⟨1803, 208, 96, 0, 6⟩, ⟨1804, 209, 97, 0, 7⟩]

set_option maxRecDepth 1000000 in
theorem thirdNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 16).take 8 = thirdNormEntries := by
  decide

def thirdNormOps : List LseOp :=
  thirdNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem thirdRun (st : TlaState) :
    ∃ st', runLseOps st thirdNormOps = some st' ∧
      (∀ k < 16, st'.regs 202 k = fp32Mul (st.regs 90 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 203 k = fp32Mul (st.regs 91 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 204 k = fp32Mul (st.regs 92 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 205 k = fp32Mul (st.regs 93 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 206 k = fp32Mul (st.regs 94 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 207 k = fp32Mul (st.regs 95 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 208 k = fp32Mul (st.regs 96 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 209 k = fp32Mul (st.regs 97 k) (st.regs 4 7)) := by
  simp [runLseOps, thirdNormOps, thirdNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def fourthNormEntries : List FmhaNormMulEntry :=
  [⟨1807, 7, 98, 0, 8⟩, ⟨1808, 8, 99, 0, 9⟩,
   ⟨1810, 9, 100, 0, 10⟩, ⟨1811, 10, 101, 0, 11⟩,
   ⟨1812, 11, 102, 0, 12⟩, ⟨1813, 12, 103, 0, 13⟩,
   ⟨1814, 13, 104, 0, 14⟩, ⟨1815, 14, 105, 0, 15⟩]

set_option maxRecDepth 1000000 in
theorem fourthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 24).take 8 = fourthNormEntries := by
  decide

def fourthNormOps : List LseOp :=
  fourthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem fourthRun (st : TlaState) :
    ∃ st', runLseOps st fourthNormOps = some st' ∧
      (∀ k < 16, st'.regs 7 k = fp32Mul (st.regs 98 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 8 k = fp32Mul (st.regs 99 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 9 k = fp32Mul (st.regs 100 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 10 k = fp32Mul (st.regs 101 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 11 k = fp32Mul (st.regs 102 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 12 k = fp32Mul (st.regs 103 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 13 k = fp32Mul (st.regs 104 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 14 k = fp32Mul (st.regs 105 k) (st.regs 4 15)) := by
  simp [runLseOps, fourthNormOps, fourthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def fifthNormEntries : List FmhaNormMulEntry :=
  [⟨1819, 15, 106, 0, 0⟩, ⟨1820, 16, 107, 0, 1⟩,
   ⟨1822, 17, 108, 0, 2⟩, ⟨1823, 18, 109, 0, 3⟩,
   ⟨1824, 19, 110, 0, 4⟩, ⟨1825, 20, 111, 0, 5⟩,
   ⟨1826, 21, 112, 0, 6⟩, ⟨1827, 22, 113, 0, 7⟩]

set_option maxRecDepth 1000000 in
theorem fifthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 32).take 8 = fifthNormEntries := by
  decide

def fifthNormOps : List LseOp :=
  fifthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem fifthRun (st : TlaState) :
    ∃ st', runLseOps st fifthNormOps = some st' ∧
      (∀ k < 16, st'.regs 15 k = fp32Mul (st.regs 106 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 16 k = fp32Mul (st.regs 107 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 17 k = fp32Mul (st.regs 108 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 18 k = fp32Mul (st.regs 109 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 19 k = fp32Mul (st.regs 110 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 20 k = fp32Mul (st.regs 111 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 21 k = fp32Mul (st.regs 112 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 22 k = fp32Mul (st.regs 113 k) (st.regs 4 7)) := by
  simp [runLseOps, fifthNormOps, fifthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def sixthNormEntries : List FmhaNormMulEntry :=
  [⟨1830, 23, 114, 0, 8⟩, ⟨1831, 24, 115, 0, 9⟩,
   ⟨1833, 25, 116, 0, 10⟩, ⟨1834, 26, 117, 0, 11⟩,
   ⟨1835, 27, 118, 0, 12⟩, ⟨1836, 28, 119, 0, 13⟩,
   ⟨1837, 29, 120, 0, 14⟩, ⟨1838, 30, 121, 0, 15⟩]

set_option maxRecDepth 1000000 in
theorem sixthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 40).take 8 = sixthNormEntries := by
  decide

def sixthNormOps : List LseOp :=
  sixthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem sixthRun (st : TlaState) :
    ∃ st', runLseOps st sixthNormOps = some st' ∧
      (∀ k < 16, st'.regs 23 k = fp32Mul (st.regs 114 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 24 k = fp32Mul (st.regs 115 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 25 k = fp32Mul (st.regs 116 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 26 k = fp32Mul (st.regs 117 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 27 k = fp32Mul (st.regs 118 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 28 k = fp32Mul (st.regs 119 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 29 k = fp32Mul (st.regs 120 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 30 k = fp32Mul (st.regs 121 k) (st.regs 4 15)) := by
  simp [runLseOps, sixthNormOps, sixthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def seventhNormEntries : List FmhaNormMulEntry :=
  [⟨1842, 31, 122, 0, 0⟩, ⟨1843, 32, 123, 0, 1⟩,
   ⟨1845, 33, 124, 0, 2⟩, ⟨1846, 34, 125, 0, 3⟩,
   ⟨1847, 35, 126, 0, 4⟩, ⟨1848, 36, 127, 0, 5⟩,
   ⟨1849, 37, 128, 0, 6⟩, ⟨1850, 38, 129, 0, 7⟩]

set_option maxRecDepth 1000000 in
theorem seventhNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 48).take 8 = seventhNormEntries := by
  decide

def seventhNormOps : List LseOp :=
  seventhNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem seventhRun (st : TlaState) :
    ∃ st', runLseOps st seventhNormOps = some st' ∧
      (∀ k < 16, st'.regs 31 k = fp32Mul (st.regs 122 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 32 k = fp32Mul (st.regs 123 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 33 k = fp32Mul (st.regs 124 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 34 k = fp32Mul (st.regs 125 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 35 k = fp32Mul (st.regs 126 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 36 k = fp32Mul (st.regs 127 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 37 k = fp32Mul (st.regs 128 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 38 k = fp32Mul (st.regs 129 k) (st.regs 4 7)) := by
  simp [runLseOps, seventhNormOps, seventhNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def eighthNormEntries : List FmhaNormMulEntry :=
  [⟨1853, 39, 130, 0, 8⟩, ⟨1854, 40, 131, 0, 9⟩,
   ⟨1856, 41, 132, 0, 10⟩, ⟨1857, 42, 133, 0, 11⟩,
   ⟨1858, 43, 134, 0, 12⟩, ⟨1859, 44, 135, 0, 13⟩,
   ⟨1860, 45, 136, 0, 14⟩, ⟨1861, 46, 137, 0, 15⟩]

set_option maxRecDepth 1000000 in
theorem eighthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 56).take 8 = eighthNormEntries := by
  decide

def eighthNormOps : List LseOp :=
  eighthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem eighthRun (st : TlaState) :
    ∃ st', runLseOps st eighthNormOps = some st' ∧
      (∀ k < 16, st'.regs 39 k = fp32Mul (st.regs 130 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 40 k = fp32Mul (st.regs 131 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 41 k = fp32Mul (st.regs 132 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 42 k = fp32Mul (st.regs 133 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 43 k = fp32Mul (st.regs 134 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 44 k = fp32Mul (st.regs 135 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 45 k = fp32Mul (st.regs 136 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 46 k = fp32Mul (st.regs 137 k) (st.regs 4 15)) := by
  simp [runLseOps, eighthNormOps, eighthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def ninthNormEntries : List FmhaNormMulEntry :=
  [⟨1865, 47, 138, 0, 0⟩, ⟨1866, 48, 139, 0, 1⟩,
   ⟨1868, 49, 140, 0, 2⟩, ⟨1869, 50, 141, 0, 3⟩,
   ⟨1870, 51, 142, 0, 4⟩, ⟨1871, 52, 143, 0, 5⟩,
   ⟨1872, 53, 144, 0, 6⟩, ⟨1873, 54, 145, 0, 7⟩]

set_option maxRecDepth 1000000 in
theorem ninthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 64).take 8 = ninthNormEntries := by
  decide

def ninthNormOps : List LseOp :=
  ninthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem ninthRun (st : TlaState) :
    ∃ st', runLseOps st ninthNormOps = some st' ∧
      (∀ k < 16, st'.regs 47 k = fp32Mul (st.regs 138 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 48 k = fp32Mul (st.regs 139 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 49 k = fp32Mul (st.regs 140 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 50 k = fp32Mul (st.regs 141 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 51 k = fp32Mul (st.regs 142 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 52 k = fp32Mul (st.regs 143 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 53 k = fp32Mul (st.regs 144 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 54 k = fp32Mul (st.regs 145 k) (st.regs 4 7)) := by
  simp [runLseOps, ninthNormOps, ninthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def tenthNormEntries : List FmhaNormMulEntry :=
  [⟨1876, 55, 146, 0, 8⟩, ⟨1877, 56, 147, 0, 9⟩,
   ⟨1879, 57, 148, 0, 10⟩, ⟨1880, 58, 149, 0, 11⟩,
   ⟨1881, 59, 150, 0, 12⟩, ⟨1882, 60, 151, 0, 13⟩,
   ⟨1883, 61, 152, 0, 14⟩, ⟨1884, 62, 153, 0, 15⟩]

set_option maxRecDepth 1000000 in
theorem tenthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 72).take 8 = tenthNormEntries := by
  decide

def tenthNormOps : List LseOp :=
  tenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem tenthRun (st : TlaState) :
    ∃ st', runLseOps st tenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 55 k = fp32Mul (st.regs 146 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 56 k = fp32Mul (st.regs 147 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 57 k = fp32Mul (st.regs 148 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 58 k = fp32Mul (st.regs 149 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 59 k = fp32Mul (st.regs 150 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 60 k = fp32Mul (st.regs 151 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 61 k = fp32Mul (st.regs 152 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 62 k = fp32Mul (st.regs 153 k) (st.regs 4 15)) := by
  simp [runLseOps, tenthNormOps, tenthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def eleventhNormEntries : List FmhaNormMulEntry :=
  [⟨1888, 63, 154, 0, 0⟩, ⟨1889, 64, 155, 0, 1⟩,
   ⟨1891, 65, 156, 0, 2⟩, ⟨1892, 66, 157, 0, 3⟩,
   ⟨1893, 67, 158, 0, 4⟩, ⟨1894, 68, 159, 0, 5⟩,
   ⟨1895, 69, 160, 0, 6⟩, ⟨1896, 70, 161, 0, 7⟩]

set_option maxRecDepth 1000000 in
theorem eleventhNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 80).take 8 = eleventhNormEntries := by
  decide

def eleventhNormOps : List LseOp :=
  eleventhNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem eleventhRun (st : TlaState) :
    ∃ st', runLseOps st eleventhNormOps = some st' ∧
      (∀ k < 16, st'.regs 63 k = fp32Mul (st.regs 154 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 64 k = fp32Mul (st.regs 155 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 65 k = fp32Mul (st.regs 156 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 66 k = fp32Mul (st.regs 157 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 67 k = fp32Mul (st.regs 158 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 68 k = fp32Mul (st.regs 159 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 69 k = fp32Mul (st.regs 160 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 70 k = fp32Mul (st.regs 161 k) (st.regs 4 7)) := by
  simp [runLseOps, eleventhNormOps, eleventhNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def twelfthNormEntries : List FmhaNormMulEntry :=
  [⟨1899, 71, 162, 0, 8⟩, ⟨1900, 72, 163, 0, 9⟩,
   ⟨1902, 73, 164, 0, 10⟩, ⟨1903, 74, 165, 0, 11⟩,
   ⟨1904, 75, 166, 0, 12⟩, ⟨1905, 76, 167, 0, 13⟩,
   ⟨1906, 77, 168, 0, 14⟩, ⟨1907, 78, 169, 0, 15⟩]

set_option maxRecDepth 1000000 in
theorem twelfthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 88).take 8 = twelfthNormEntries := by
  decide

def twelfthNormOps : List LseOp :=
  twelfthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem twelfthRun (st : TlaState) :
    ∃ st', runLseOps st twelfthNormOps = some st' ∧
      (∀ k < 16, st'.regs 71 k = fp32Mul (st.regs 162 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 72 k = fp32Mul (st.regs 163 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 73 k = fp32Mul (st.regs 164 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 74 k = fp32Mul (st.regs 165 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 75 k = fp32Mul (st.regs 166 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 76 k = fp32Mul (st.regs 167 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 77 k = fp32Mul (st.regs 168 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 78 k = fp32Mul (st.regs 169 k) (st.regs 4 15)) := by
  simp [runLseOps, twelfthNormOps, twelfthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def thirteenthNormEntries : List FmhaNormMulEntry :=
  [⟨1911, 79, 170, 0, 0⟩, ⟨1912, 80, 171, 0, 1⟩,
   ⟨1914, 81, 172, 0, 2⟩, ⟨1915, 82, 173, 0, 3⟩,
   ⟨1916, 83, 174, 0, 4⟩, ⟨1917, 84, 175, 0, 5⟩,
   ⟨1918, 85, 176, 0, 6⟩, ⟨1919, 86, 177, 0, 7⟩]

set_option maxRecDepth 1000000 in
theorem thirteenthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 96).take 8 = thirteenthNormEntries := by
  decide

def thirteenthNormOps : List LseOp :=
  thirteenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem thirteenthRun (st : TlaState) :
    ∃ st', runLseOps st thirteenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 79 k = fp32Mul (st.regs 170 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 80 k = fp32Mul (st.regs 171 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 81 k = fp32Mul (st.regs 172 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 82 k = fp32Mul (st.regs 173 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 83 k = fp32Mul (st.regs 174 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 84 k = fp32Mul (st.regs 175 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 85 k = fp32Mul (st.regs 176 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 86 k = fp32Mul (st.regs 177 k) (st.regs 4 7)) := by
  simp [runLseOps, thirteenthNormOps, thirteenthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def fourteenthNormEntries : List FmhaNormMulEntry :=
  [⟨1922, 87, 178, 0, 8⟩, ⟨1923, 88, 179, 0, 9⟩,
   ⟨1925, 89, 180, 0, 10⟩, ⟨1926, 90, 181, 0, 11⟩,
   ⟨1927, 91, 182, 0, 12⟩, ⟨1928, 92, 183, 0, 13⟩,
   ⟨1929, 93, 184, 0, 14⟩, ⟨1930, 94, 185, 0, 15⟩]

set_option maxRecDepth 1000000 in
theorem fourteenthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 104).take 8 = fourteenthNormEntries := by
  decide

def fourteenthNormOps : List LseOp :=
  fourteenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem fourteenthRun (st : TlaState) :
    ∃ st', runLseOps st fourteenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 87 k = fp32Mul (st.regs 178 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 88 k = fp32Mul (st.regs 179 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 89 k = fp32Mul (st.regs 180 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 90 k = fp32Mul (st.regs 181 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 91 k = fp32Mul (st.regs 182 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 92 k = fp32Mul (st.regs 183 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 93 k = fp32Mul (st.regs 184 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 94 k = fp32Mul (st.regs 185 k) (st.regs 4 15)) := by
  simp [runLseOps, fourteenthNormOps, fourteenthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def fifteenthNormEntries : List FmhaNormMulEntry :=
  [⟨1934, 95, 186, 0, 0⟩, ⟨1935, 96, 187, 0, 1⟩,
   ⟨1937, 97, 188, 0, 2⟩, ⟨1938, 98, 189, 0, 3⟩,
   ⟨1939, 99, 190, 0, 4⟩, ⟨1940, 100, 191, 0, 5⟩,
   ⟨1941, 101, 192, 0, 6⟩, ⟨1942, 102, 193, 0, 7⟩]

set_option maxRecDepth 1000000 in
theorem fifteenthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 112).take 8 = fifteenthNormEntries := by
  decide

def fifteenthNormOps : List LseOp :=
  fifteenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem fifteenthRun (st : TlaState) :
    ∃ st', runLseOps st fifteenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 95 k = fp32Mul (st.regs 186 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 96 k = fp32Mul (st.regs 187 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 97 k = fp32Mul (st.regs 188 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 98 k = fp32Mul (st.regs 189 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 99 k = fp32Mul (st.regs 190 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 100 k = fp32Mul (st.regs 191 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 101 k = fp32Mul (st.regs 192 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 102 k = fp32Mul (st.regs 193 k) (st.regs 4 7)) := by
  simp [runLseOps, fifteenthNormOps, fifteenthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

def sixteenthNormEntries : List FmhaNormMulEntry :=
  [⟨1945, 103, 194, 0, 8⟩, ⟨1946, 104, 195, 0, 9⟩,
   ⟨1948, 105, 196, 0, 10⟩, ⟨1949, 106, 197, 0, 11⟩,
   ⟨1950, 107, 198, 0, 12⟩, ⟨1951, 108, 199, 0, 13⟩,
   ⟨1952, 109, 200, 0, 14⟩, ⟨1953, 110, 201, 0, 15⟩]

set_option maxRecDepth 1000000 in
theorem sixteenthNormEntries_eq_table :
    (fmhaNormMulEntriesAll.drop 120).take 8 = sixteenthNormEntries := by
  decide

def sixteenthNormOps : List LseOp :=
  sixteenthNormEntries.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))

set_option maxRecDepth 1000000 in
theorem sixteenthRun (st : TlaState) :
    ∃ st', runLseOps st sixteenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 103 k = fp32Mul (st.regs 194 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 104 k = fp32Mul (st.regs 195 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 105 k = fp32Mul (st.regs 196 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 106 k = fp32Mul (st.regs 197 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 107 k = fp32Mul (st.regs 198 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 108 k = fp32Mul (st.regs 199 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 109 k = fp32Mul (st.regs 200 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 110 k = fp32Mul (st.regs 201 k) (st.regs 4 15)) := by
  simp [runLseOps, sixteenthNormOps, sixteenthNormEntries, lseOpStep,
    fmhaNormMulEntryAlu, fp32AluModel, tlaAluFloatStateStep?, tlaAluFloatFun,
    readTlaSrcState, srcIndex, writeTlaMasked, Exec.laneActive]
  repeat' apply And.intro
  all_goals (intro k hk hk16; omega)

set_option maxRecDepth 1000000 in
/-- The remaining fourteen epilogue windows run end to end. -/
structure FmhaRemainingWindowsSummary where
  third : ∀ st : TlaState,
    ∃ st', runLseOps st thirdNormOps = some st' ∧
      (∀ k < 16, st'.regs 202 k = fp32Mul (st.regs 90 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 203 k = fp32Mul (st.regs 91 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 204 k = fp32Mul (st.regs 92 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 205 k = fp32Mul (st.regs 93 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 206 k = fp32Mul (st.regs 94 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 207 k = fp32Mul (st.regs 95 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 208 k = fp32Mul (st.regs 96 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 209 k = fp32Mul (st.regs 97 k) (st.regs 4 7))
  fourth : ∀ st : TlaState,
    ∃ st', runLseOps st fourthNormOps = some st' ∧
      (∀ k < 16, st'.regs 7 k = fp32Mul (st.regs 98 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 8 k = fp32Mul (st.regs 99 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 9 k = fp32Mul (st.regs 100 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 10 k = fp32Mul (st.regs 101 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 11 k = fp32Mul (st.regs 102 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 12 k = fp32Mul (st.regs 103 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 13 k = fp32Mul (st.regs 104 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 14 k = fp32Mul (st.regs 105 k) (st.regs 4 15))
  fifth : ∀ st : TlaState,
    ∃ st', runLseOps st fifthNormOps = some st' ∧
      (∀ k < 16, st'.regs 15 k = fp32Mul (st.regs 106 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 16 k = fp32Mul (st.regs 107 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 17 k = fp32Mul (st.regs 108 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 18 k = fp32Mul (st.regs 109 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 19 k = fp32Mul (st.regs 110 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 20 k = fp32Mul (st.regs 111 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 21 k = fp32Mul (st.regs 112 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 22 k = fp32Mul (st.regs 113 k) (st.regs 4 7))
  sixth : ∀ st : TlaState,
    ∃ st', runLseOps st sixthNormOps = some st' ∧
      (∀ k < 16, st'.regs 23 k = fp32Mul (st.regs 114 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 24 k = fp32Mul (st.regs 115 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 25 k = fp32Mul (st.regs 116 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 26 k = fp32Mul (st.regs 117 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 27 k = fp32Mul (st.regs 118 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 28 k = fp32Mul (st.regs 119 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 29 k = fp32Mul (st.regs 120 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 30 k = fp32Mul (st.regs 121 k) (st.regs 4 15))
  seventh : ∀ st : TlaState,
    ∃ st', runLseOps st seventhNormOps = some st' ∧
      (∀ k < 16, st'.regs 31 k = fp32Mul (st.regs 122 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 32 k = fp32Mul (st.regs 123 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 33 k = fp32Mul (st.regs 124 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 34 k = fp32Mul (st.regs 125 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 35 k = fp32Mul (st.regs 126 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 36 k = fp32Mul (st.regs 127 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 37 k = fp32Mul (st.regs 128 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 38 k = fp32Mul (st.regs 129 k) (st.regs 4 7))
  eighth : ∀ st : TlaState,
    ∃ st', runLseOps st eighthNormOps = some st' ∧
      (∀ k < 16, st'.regs 39 k = fp32Mul (st.regs 130 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 40 k = fp32Mul (st.regs 131 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 41 k = fp32Mul (st.regs 132 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 42 k = fp32Mul (st.regs 133 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 43 k = fp32Mul (st.regs 134 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 44 k = fp32Mul (st.regs 135 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 45 k = fp32Mul (st.regs 136 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 46 k = fp32Mul (st.regs 137 k) (st.regs 4 15))
  ninth : ∀ st : TlaState,
    ∃ st', runLseOps st ninthNormOps = some st' ∧
      (∀ k < 16, st'.regs 47 k = fp32Mul (st.regs 138 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 48 k = fp32Mul (st.regs 139 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 49 k = fp32Mul (st.regs 140 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 50 k = fp32Mul (st.regs 141 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 51 k = fp32Mul (st.regs 142 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 52 k = fp32Mul (st.regs 143 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 53 k = fp32Mul (st.regs 144 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 54 k = fp32Mul (st.regs 145 k) (st.regs 4 7))
  tenth : ∀ st : TlaState,
    ∃ st', runLseOps st tenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 55 k = fp32Mul (st.regs 146 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 56 k = fp32Mul (st.regs 147 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 57 k = fp32Mul (st.regs 148 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 58 k = fp32Mul (st.regs 149 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 59 k = fp32Mul (st.regs 150 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 60 k = fp32Mul (st.regs 151 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 61 k = fp32Mul (st.regs 152 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 62 k = fp32Mul (st.regs 153 k) (st.regs 4 15))
  eleventh : ∀ st : TlaState,
    ∃ st', runLseOps st eleventhNormOps = some st' ∧
      (∀ k < 16, st'.regs 63 k = fp32Mul (st.regs 154 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 64 k = fp32Mul (st.regs 155 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 65 k = fp32Mul (st.regs 156 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 66 k = fp32Mul (st.regs 157 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 67 k = fp32Mul (st.regs 158 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 68 k = fp32Mul (st.regs 159 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 69 k = fp32Mul (st.regs 160 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 70 k = fp32Mul (st.regs 161 k) (st.regs 4 7))
  twelfth : ∀ st : TlaState,
    ∃ st', runLseOps st twelfthNormOps = some st' ∧
      (∀ k < 16, st'.regs 71 k = fp32Mul (st.regs 162 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 72 k = fp32Mul (st.regs 163 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 73 k = fp32Mul (st.regs 164 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 74 k = fp32Mul (st.regs 165 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 75 k = fp32Mul (st.regs 166 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 76 k = fp32Mul (st.regs 167 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 77 k = fp32Mul (st.regs 168 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 78 k = fp32Mul (st.regs 169 k) (st.regs 4 15))
  thirteenth : ∀ st : TlaState,
    ∃ st', runLseOps st thirteenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 79 k = fp32Mul (st.regs 170 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 80 k = fp32Mul (st.regs 171 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 81 k = fp32Mul (st.regs 172 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 82 k = fp32Mul (st.regs 173 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 83 k = fp32Mul (st.regs 174 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 84 k = fp32Mul (st.regs 175 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 85 k = fp32Mul (st.regs 176 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 86 k = fp32Mul (st.regs 177 k) (st.regs 4 7))
  fourteenth : ∀ st : TlaState,
    ∃ st', runLseOps st fourteenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 87 k = fp32Mul (st.regs 178 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 88 k = fp32Mul (st.regs 179 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 89 k = fp32Mul (st.regs 180 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 90 k = fp32Mul (st.regs 181 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 91 k = fp32Mul (st.regs 182 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 92 k = fp32Mul (st.regs 183 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 93 k = fp32Mul (st.regs 184 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 94 k = fp32Mul (st.regs 185 k) (st.regs 4 15))
  fifteenth : ∀ st : TlaState,
    ∃ st', runLseOps st fifteenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 95 k = fp32Mul (st.regs 186 k) (st.regs 4 0)) ∧
      (∀ k < 16, st'.regs 96 k = fp32Mul (st.regs 187 k) (st.regs 4 1)) ∧
      (∀ k < 16, st'.regs 97 k = fp32Mul (st.regs 188 k) (st.regs 4 2)) ∧
      (∀ k < 16, st'.regs 98 k = fp32Mul (st.regs 189 k) (st.regs 4 3)) ∧
      (∀ k < 16, st'.regs 99 k = fp32Mul (st.regs 190 k) (st.regs 4 4)) ∧
      (∀ k < 16, st'.regs 100 k = fp32Mul (st.regs 191 k) (st.regs 4 5)) ∧
      (∀ k < 16, st'.regs 101 k = fp32Mul (st.regs 192 k) (st.regs 4 6)) ∧
      (∀ k < 16, st'.regs 102 k = fp32Mul (st.regs 193 k) (st.regs 4 7))
  sixteenth : ∀ st : TlaState,
    ∃ st', runLseOps st sixteenthNormOps = some st' ∧
      (∀ k < 16, st'.regs 103 k = fp32Mul (st.regs 194 k) (st.regs 4 8)) ∧
      (∀ k < 16, st'.regs 104 k = fp32Mul (st.regs 195 k) (st.regs 4 9)) ∧
      (∀ k < 16, st'.regs 105 k = fp32Mul (st.regs 196 k) (st.regs 4 10)) ∧
      (∀ k < 16, st'.regs 106 k = fp32Mul (st.regs 197 k) (st.regs 4 11)) ∧
      (∀ k < 16, st'.regs 107 k = fp32Mul (st.regs 198 k) (st.regs 4 12)) ∧
      (∀ k < 16, st'.regs 108 k = fp32Mul (st.regs 199 k) (st.regs 4 13)) ∧
      (∀ k < 16, st'.regs 109 k = fp32Mul (st.regs 200 k) (st.regs 4 14)) ∧
      (∀ k < 16, st'.regs 110 k = fp32Mul (st.regs 201 k) (st.regs 4 15))

theorem fmha_remaining_windows_summary : FmhaRemainingWindowsSummary :=
  { third := thirdRun
    fourth := fourthRun
    fifth := fifthRun
    sixth := sixthRun
    seventh := seventhRun
    eighth := eighthRun
    ninth := ninthRun
    tenth := tenthRun
    eleventh := eleventhRun
    twelfth := twelfthRun
    thirteenth := thirteenthRun
    fourteenth := fourteenthRun
    fifteenth := fifteenthRun
    sixteenth := sixteenthRun }

end IntelGpu
