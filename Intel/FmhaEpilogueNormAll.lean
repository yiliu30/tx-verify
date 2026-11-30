-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaOStoreCoverage
public import Intel.FmhaEpilogueAllFloat

@[expose] public section

/-!
# The complete epilogue normalization table

The first table (`FmhaEpilogueAllFloat`) covered PCs 1777-1880 with 76 muls.
The full epilogue window is PCs 1777-1965 with 128 muls, exactly one per
O-store row. This module records the complete table and proves all 16
`rBASE:8` windows are fully covered.
-/

namespace IntelGpu

/-- Every epilogue normalization mul in PCs 1777-1965. -/
def fmhaNormMulEntriesAll : List FmhaNormMulEntry :=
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
    ⟨1880, 58, 149, 0, 11⟩,
    ⟨1881, 59, 150, 0, 12⟩,
    ⟨1882, 60, 151, 0, 13⟩,
    ⟨1883, 61, 152, 0, 14⟩,
    ⟨1884, 62, 153, 0, 15⟩,
    ⟨1888, 63, 154, 0, 0⟩,
    ⟨1889, 64, 155, 0, 1⟩,
    ⟨1891, 65, 156, 0, 2⟩,
    ⟨1892, 66, 157, 0, 3⟩,
    ⟨1893, 67, 158, 0, 4⟩,
    ⟨1894, 68, 159, 0, 5⟩,
    ⟨1895, 69, 160, 0, 6⟩,
    ⟨1896, 70, 161, 0, 7⟩,
    ⟨1899, 71, 162, 0, 8⟩,
    ⟨1900, 72, 163, 0, 9⟩,
    ⟨1902, 73, 164, 0, 10⟩,
    ⟨1903, 74, 165, 0, 11⟩,
    ⟨1904, 75, 166, 0, 12⟩,
    ⟨1905, 76, 167, 0, 13⟩,
    ⟨1906, 77, 168, 0, 14⟩,
    ⟨1907, 78, 169, 0, 15⟩,
    ⟨1911, 79, 170, 0, 0⟩,
    ⟨1912, 80, 171, 0, 1⟩,
    ⟨1914, 81, 172, 0, 2⟩,
    ⟨1915, 82, 173, 0, 3⟩,
    ⟨1916, 83, 174, 0, 4⟩,
    ⟨1917, 84, 175, 0, 5⟩,
    ⟨1918, 85, 176, 0, 6⟩,
    ⟨1919, 86, 177, 0, 7⟩,
    ⟨1922, 87, 178, 0, 8⟩,
    ⟨1923, 88, 179, 0, 9⟩,
    ⟨1925, 89, 180, 0, 10⟩,
    ⟨1926, 90, 181, 0, 11⟩,
    ⟨1927, 91, 182, 0, 12⟩,
    ⟨1928, 92, 183, 0, 13⟩,
    ⟨1929, 93, 184, 0, 14⟩,
    ⟨1930, 94, 185, 0, 15⟩,
    ⟨1934, 95, 186, 0, 0⟩,
    ⟨1935, 96, 187, 0, 1⟩,
    ⟨1937, 97, 188, 0, 2⟩,
    ⟨1938, 98, 189, 0, 3⟩,
    ⟨1939, 99, 190, 0, 4⟩,
    ⟨1940, 100, 191, 0, 5⟩,
    ⟨1941, 101, 192, 0, 6⟩,
    ⟨1942, 102, 193, 0, 7⟩,
    ⟨1945, 103, 194, 0, 8⟩,
    ⟨1946, 104, 195, 0, 9⟩,
    ⟨1948, 105, 196, 0, 10⟩,
    ⟨1949, 106, 197, 0, 11⟩,
    ⟨1950, 107, 198, 0, 12⟩,
    ⟨1951, 108, 199, 0, 13⟩,
    ⟨1952, 109, 200, 0, 14⟩,
    ⟨1953, 110, 201, 0, 15⟩ ]

/-- The parser-derived complete table. -/
def fmhaNormMulEntriesAllExtracted : List FmhaNormMulEntry :=
  (fmhaPrefillPc.filter (fun p => 1777 ≤ p.1 ∧ p.1 ≤ 1965)).filterMap
    fmhaNormMulEntryAt

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem fmhaNormMulEntriesAll_eq_extracted :
    fmhaNormMulEntriesAll = fmhaNormMulEntriesAllExtracted := by decide

set_option maxRecDepth 1000000 in
theorem fmhaNormMulEntriesAll_length : fmhaNormMulEntriesAll.length = 128 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem fmhaNormMulEntriesAll_parse :
    fmhaNormMulEntriesAll.all fmhaNormMulEntryMatches = true := by decide

set_option maxRecDepth 1000000 in
theorem fmhaNormMulEntriesAll_src2Sub_lt :
    fmhaNormMulEntriesAll.all (fun e => e.src2Sub < 16) = true := by decide

/-- Number of store rows covered by the complete normalization table. -/
def storeCoveredAll (base : Nat) : Nat :=
  ((List.range 8).filter (fun r =>
    (fmhaNormMulEntriesAll.map (fun e => e.dstReg)).contains (base + r))).length

set_option maxRecDepth 1000000 in
theorem fmhaOStoreCoverageAll :
    fmhaOStoreBases.map (fun b => (b, storeCoveredAll b)) =
      [(218, 8), (210, 8), (202, 8), (7, 8), (15, 8), (23, 8), (31, 8),
       (39, 8), (47, 8), (55, 8), (63, 8), (71, 8), (79, 8), (87, 8),
       (95, 8), (103, 8)] := by decide

set_option maxRecDepth 1000000 in
theorem fmhaOStoreCoverageAll_total :
    (fmhaOStoreBases.map storeCoveredAll).sum = 128 := by decide

set_option maxRecDepth 1000000 in
theorem fmhaOStoreCoverageAll_missing :
    (fmhaOStoreBases.map (fun b => 8 - storeCoveredAll b)).sum = 0 := by decide

end IntelGpu
