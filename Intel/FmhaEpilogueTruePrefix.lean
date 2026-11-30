-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueInsert

@[expose] public section

/-!
# The true-prefix window stores

Each window store is reached from the literal PC range prefix,
including the earlier stores. The true prefix is built from the
store-erased prefix by insertion; filtering the stores back out and
the store erasure identify the run states, so the full-prefix store
bounds apply to the literal range.
-/

namespace IntelGpu

set_option maxRecDepth 1000000

theorem map_filter_self (ps : List (List Nat)) (f : Nat → Bool)
    (h : ∀ p ∈ ps, p.filter f = p) : ps.map (fun p => p.filter f) = ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      rw [List.map_cons, h p (by simp), ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

set_option maxRecDepth 1000000 in
theorem store1787_stateOnly : fmhaStepStateOnly 1787 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1798_stateOnly : fmhaStepStateOnly 1798 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1809_stateOnly : fmhaStepStateOnly 1809 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1821_stateOnly : fmhaStepStateOnly 1821 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1832_stateOnly : fmhaStepStateOnly 1832 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1844_stateOnly : fmhaStepStateOnly 1844 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1855_stateOnly : fmhaStepStateOnly 1855 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1867_stateOnly : fmhaStepStateOnly 1867 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1878_stateOnly : fmhaStepStateOnly 1878 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1890_stateOnly : fmhaStepStateOnly 1890 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1901_stateOnly : fmhaStepStateOnly 1901 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1913_stateOnly : fmhaStepStateOnly 1913 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1924_stateOnly : fmhaStepStateOnly 1924 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1936_stateOnly : fmhaStepStateOnly 1936 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1947_stateOnly : fmhaStepStateOnly 1947 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem store1956_stateOnly : fmhaStepStateOnly 1956 = true := by
  decide

set_option maxRecDepth 1000000 in
theorem secondInter_stateOnly : secondInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem secondInter_notStore : secondInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirdInter_stateOnly : thirdInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirdInter_notStore : thirdInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourthInter_stateOnly : fourthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourthInter_notStore : fourthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifthInter_stateOnly : fifthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifthInter_notStore : fifthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixthInter_stateOnly : sixthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixthInter_notStore : sixthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem seventhInter_stateOnly : seventhInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem seventhInter_notStore : seventhInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eighthInter_stateOnly : eighthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eighthInter_notStore : eighthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem ninthInter_stateOnly : ninthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem ninthInter_notStore : ninthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem tenthInter_stateOnly : tenthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem tenthInter_notStore : tenthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eleventhInter_stateOnly : eleventhInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem eleventhInter_notStore : eleventhInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem twelfthInter_stateOnly : twelfthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem twelfthInter_notStore : twelfthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirteenthInter_stateOnly : thirteenthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem thirteenthInter_notStore : thirteenthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourteenthInter_stateOnly : fourteenthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fourteenthInter_notStore : fourteenthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifteenthInter_stateOnly : fifteenthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem fifteenthInter_notStore : fifteenthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixteenthInter_stateOnly : sixteenthInter.all fmhaStepStateOnly = true := by
  decide

set_option maxRecDepth 1000000 in
theorem sixteenthInter_notStore : sixteenthInter.all (fun pc => !fmhaIsStorePc pc) = true := by
  decide

def secondTruePrefix : List Nat := insertAt 1787 10 (secondFullPrefix)

set_option maxRecDepth 1000000 in
theorem secondTruePrefix_eq : secondTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797] := by decide

set_option maxRecDepth 1000000 in
theorem secondFullPrefix_filter :
    secondFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = secondFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondInter _ secondInter_notStore
  rw [show secondFullPrefix = [w1Prefix, secondPrefix, secondInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem secondFullPrefix_all : secondFullPrefix.all fmhaStepStateOnly = true := by
  rw [show secondFullPrefix = [w1Prefix, secondPrefix, secondInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem secondTruePrefix_filter :
    secondTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = secondFullPrefix := by
  simp only [secondTruePrefix]
  rw [filter_insertAt 1787 10 _ store1787_isStore]
  exact secondFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem secondTruePrefix_all : secondTruePrefix.all fmhaStepStateOnly = true := by
  simp only [secondTruePrefix]
  rw [all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact secondFullPrefix_all

def thirdTruePrefix : List Nat := insertAt 1798 21 (insertAt 1787 10 (thirdFullPrefix))

set_option maxRecDepth 1000000 in
theorem thirdTruePrefix_eq : thirdTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808] := by decide

set_option maxRecDepth 1000000 in
theorem thirdFullPrefix_filter :
    thirdFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = thirdFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdInter _ thirdInter_notStore
  rw [show thirdFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem thirdFullPrefix_all : thirdFullPrefix.all fmhaStepStateOnly = true := by
  rw [show thirdFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem thirdTruePrefix_filter :
    thirdTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = thirdFullPrefix := by
  simp only [thirdTruePrefix]
  rw [filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact thirdFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem thirdTruePrefix_all : thirdTruePrefix.all fmhaStepStateOnly = true := by
  simp only [thirdTruePrefix]
  rw [all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact thirdFullPrefix_all

def fourthTruePrefix : List Nat := insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (fourthFullPrefix)))

set_option maxRecDepth 1000000 in
theorem fourthTruePrefix_eq : fourthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820] := by decide

set_option maxRecDepth 1000000 in
theorem fourthFullPrefix_filter :
    fourthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = fourthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthInter _ fourthInter_notStore
  rw [show fourthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem fourthFullPrefix_all : fourthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show fourthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem fourthTruePrefix_filter :
    fourthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = fourthFullPrefix := by
  simp only [fourthTruePrefix]
  rw [filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact fourthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem fourthTruePrefix_all : fourthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [fourthTruePrefix]
  rw [all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact fourthFullPrefix_all

def fifthTruePrefix : List Nat := insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (fifthFullPrefix))))

set_option maxRecDepth 1000000 in
theorem fifthTruePrefix_eq : fifthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831] := by decide

set_option maxRecDepth 1000000 in
theorem fifthFullPrefix_filter :
    fifthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = fifthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthInter _ fifthInter_notStore
  rw [show fifthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem fifthFullPrefix_all : fifthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show fifthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem fifthTruePrefix_filter :
    fifthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = fifthFullPrefix := by
  simp only [fifthTruePrefix]
  rw [filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact fifthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem fifthTruePrefix_all : fifthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [fifthTruePrefix]
  rw [all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact fifthFullPrefix_all

def sixthTruePrefix : List Nat := insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (sixthFullPrefix)))))

set_option maxRecDepth 1000000 in
theorem sixthTruePrefix_eq : sixthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843] := by decide

set_option maxRecDepth 1000000 in
theorem sixthFullPrefix_filter :
    sixthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = sixthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthInter _ sixthInter_notStore
  rw [show sixthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem sixthFullPrefix_all : sixthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show sixthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem sixthTruePrefix_filter :
    sixthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = sixthFullPrefix := by
  simp only [sixthTruePrefix]
  rw [filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact sixthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem sixthTruePrefix_all : sixthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [sixthTruePrefix]
  rw [all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact sixthFullPrefix_all

def seventhTruePrefix : List Nat := insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (seventhFullPrefix))))))

set_option maxRecDepth 1000000 in
theorem seventhTruePrefix_eq : seventhTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854] := by decide

set_option maxRecDepth 1000000 in
theorem seventhFullPrefix_filter :
    seventhFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = seventhFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhInter _ seventhInter_notStore
  rw [show seventhFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem seventhFullPrefix_all : seventhFullPrefix.all fmhaStepStateOnly = true := by
  rw [show seventhFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem seventhTruePrefix_filter :
    seventhTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = seventhFullPrefix := by
  simp only [seventhTruePrefix]
  rw [filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact seventhFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem seventhTruePrefix_all : seventhTruePrefix.all fmhaStepStateOnly = true := by
  simp only [seventhTruePrefix]
  rw [all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact seventhFullPrefix_all

def eighthTruePrefix : List Nat := insertAt 1855 78 (insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (eighthFullPrefix)))))))

set_option maxRecDepth 1000000 in
theorem eighthTruePrefix_eq : eighthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866] := by decide

set_option maxRecDepth 1000000 in
theorem eighthFullPrefix_filter :
    eighthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = eighthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhHk _ seventhHk_notStore
    · exact filter_eq_self_of_all eighthPrefix _ eighthPrefix_notStore
    · exact filter_eq_self_of_all eighthInter _ eighthInter_notStore
  rw [show eighthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem eighthFullPrefix_all : eighthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show eighthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhHk_stateOnly, eighthPrefix_stateOnly, eighthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem eighthTruePrefix_filter :
    eighthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = eighthFullPrefix := by
  simp only [eighthTruePrefix]
  rw [filter_insertAt 1855 78 _ store1855_isStore, filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact eighthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem eighthTruePrefix_all : eighthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [eighthTruePrefix]
  rw [all_insertAt 1855 78 _ _ store1855_stateOnly, all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact eighthFullPrefix_all

def ninthTruePrefix : List Nat := insertAt 1867 90 (insertAt 1855 78 (insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (ninthFullPrefix))))))))

set_option maxRecDepth 1000000 in
theorem ninthTruePrefix_eq : ninthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877] := by decide

set_option maxRecDepth 1000000 in
theorem ninthFullPrefix_filter :
    ninthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = ninthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhHk _ seventhHk_notStore
    · exact filter_eq_self_of_all eighthPrefix _ eighthPrefix_notStore
    · exact filter_eq_self_of_all eighthHk _ eighthHk_notStore
    · exact filter_eq_self_of_all ninthPrefix _ ninthPrefix_notStore
    · exact filter_eq_self_of_all ninthInter _ ninthInter_notStore
  rw [show ninthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem ninthFullPrefix_all : ninthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show ninthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhHk_stateOnly, eighthPrefix_stateOnly, eighthHk_stateOnly, ninthPrefix_stateOnly, ninthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem ninthTruePrefix_filter :
    ninthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = ninthFullPrefix := by
  simp only [ninthTruePrefix]
  rw [filter_insertAt 1867 90 _ store1867_isStore, filter_insertAt 1855 78 _ store1855_isStore, filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact ninthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem ninthTruePrefix_all : ninthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [ninthTruePrefix]
  rw [all_insertAt 1867 90 _ _ store1867_stateOnly, all_insertAt 1855 78 _ _ store1855_stateOnly, all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact ninthFullPrefix_all

def tenthTruePrefix : List Nat := insertAt 1878 101 (insertAt 1867 90 (insertAt 1855 78 (insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (tenthFullPrefix)))))))))

set_option maxRecDepth 1000000 in
theorem tenthTruePrefix_eq : tenthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889] := by decide

set_option maxRecDepth 1000000 in
theorem tenthFullPrefix_filter :
    tenthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = tenthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhHk _ seventhHk_notStore
    · exact filter_eq_self_of_all eighthPrefix _ eighthPrefix_notStore
    · exact filter_eq_self_of_all eighthHk _ eighthHk_notStore
    · exact filter_eq_self_of_all ninthPrefix _ ninthPrefix_notStore
    · exact filter_eq_self_of_all ninthHk _ ninthHk_notStore
    · exact filter_eq_self_of_all tenthPrefix _ tenthPrefix_notStore
    · exact filter_eq_self_of_all tenthInter _ tenthInter_notStore
  rw [show tenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem tenthFullPrefix_all : tenthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show tenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhHk_stateOnly, eighthPrefix_stateOnly, eighthHk_stateOnly, ninthPrefix_stateOnly, ninthHk_stateOnly, tenthPrefix_stateOnly, tenthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem tenthTruePrefix_filter :
    tenthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = tenthFullPrefix := by
  simp only [tenthTruePrefix]
  rw [filter_insertAt 1878 101 _ store1878_isStore, filter_insertAt 1867 90 _ store1867_isStore, filter_insertAt 1855 78 _ store1855_isStore, filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact tenthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem tenthTruePrefix_all : tenthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [tenthTruePrefix]
  rw [all_insertAt 1878 101 _ _ store1878_stateOnly, all_insertAt 1867 90 _ _ store1867_stateOnly, all_insertAt 1855 78 _ _ store1855_stateOnly, all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact tenthFullPrefix_all

def eleventhTruePrefix : List Nat := insertAt 1890 113 (insertAt 1878 101 (insertAt 1867 90 (insertAt 1855 78 (insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (eleventhFullPrefix))))))))))

set_option maxRecDepth 1000000 in
theorem eleventhTruePrefix_eq : eleventhTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895, 1896, 1897, 1898, 1899, 1900] := by decide

set_option maxRecDepth 1000000 in
theorem eleventhFullPrefix_filter :
    eleventhFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = eleventhFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhHk _ seventhHk_notStore
    · exact filter_eq_self_of_all eighthPrefix _ eighthPrefix_notStore
    · exact filter_eq_self_of_all eighthHk _ eighthHk_notStore
    · exact filter_eq_self_of_all ninthPrefix _ ninthPrefix_notStore
    · exact filter_eq_self_of_all ninthHk _ ninthHk_notStore
    · exact filter_eq_self_of_all tenthPrefix _ tenthPrefix_notStore
    · exact filter_eq_self_of_all tenthHk _ tenthHk_notStore
    · exact filter_eq_self_of_all eleventhPrefix _ eleventhPrefix_notStore
    · exact filter_eq_self_of_all eleventhInter _ eleventhInter_notStore
  rw [show eleventhFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem eleventhFullPrefix_all : eleventhFullPrefix.all fmhaStepStateOnly = true := by
  rw [show eleventhFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhHk_stateOnly, eighthPrefix_stateOnly, eighthHk_stateOnly, ninthPrefix_stateOnly, ninthHk_stateOnly, tenthPrefix_stateOnly, tenthHk_stateOnly, eleventhPrefix_stateOnly, eleventhInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem eleventhTruePrefix_filter :
    eleventhTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = eleventhFullPrefix := by
  simp only [eleventhTruePrefix]
  rw [filter_insertAt 1890 113 _ store1890_isStore, filter_insertAt 1878 101 _ store1878_isStore, filter_insertAt 1867 90 _ store1867_isStore, filter_insertAt 1855 78 _ store1855_isStore, filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact eleventhFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem eleventhTruePrefix_all : eleventhTruePrefix.all fmhaStepStateOnly = true := by
  simp only [eleventhTruePrefix]
  rw [all_insertAt 1890 113 _ _ store1890_stateOnly, all_insertAt 1878 101 _ _ store1878_stateOnly, all_insertAt 1867 90 _ _ store1867_stateOnly, all_insertAt 1855 78 _ _ store1855_stateOnly, all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact eleventhFullPrefix_all

def twelfthTruePrefix : List Nat := insertAt 1901 124 (insertAt 1890 113 (insertAt 1878 101 (insertAt 1867 90 (insertAt 1855 78 (insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (twelfthFullPrefix)))))))))))

set_option maxRecDepth 1000000 in
theorem twelfthTruePrefix_eq : twelfthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895, 1896, 1897, 1898, 1899, 1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912] := by decide

set_option maxRecDepth 1000000 in
theorem twelfthFullPrefix_filter :
    twelfthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = twelfthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhHk _ seventhHk_notStore
    · exact filter_eq_self_of_all eighthPrefix _ eighthPrefix_notStore
    · exact filter_eq_self_of_all eighthHk _ eighthHk_notStore
    · exact filter_eq_self_of_all ninthPrefix _ ninthPrefix_notStore
    · exact filter_eq_self_of_all ninthHk _ ninthHk_notStore
    · exact filter_eq_self_of_all tenthPrefix _ tenthPrefix_notStore
    · exact filter_eq_self_of_all tenthHk _ tenthHk_notStore
    · exact filter_eq_self_of_all eleventhPrefix _ eleventhPrefix_notStore
    · exact filter_eq_self_of_all eleventhHk _ eleventhHk_notStore
    · exact filter_eq_self_of_all twelfthPrefix _ twelfthPrefix_notStore
    · exact filter_eq_self_of_all twelfthInter _ twelfthInter_notStore
  rw [show twelfthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem twelfthFullPrefix_all : twelfthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show twelfthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhHk_stateOnly, eighthPrefix_stateOnly, eighthHk_stateOnly, ninthPrefix_stateOnly, ninthHk_stateOnly, tenthPrefix_stateOnly, tenthHk_stateOnly, eleventhPrefix_stateOnly, eleventhHk_stateOnly, twelfthPrefix_stateOnly, twelfthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem twelfthTruePrefix_filter :
    twelfthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = twelfthFullPrefix := by
  simp only [twelfthTruePrefix]
  rw [filter_insertAt 1901 124 _ store1901_isStore, filter_insertAt 1890 113 _ store1890_isStore, filter_insertAt 1878 101 _ store1878_isStore, filter_insertAt 1867 90 _ store1867_isStore, filter_insertAt 1855 78 _ store1855_isStore, filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact twelfthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem twelfthTruePrefix_all : twelfthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [twelfthTruePrefix]
  rw [all_insertAt 1901 124 _ _ store1901_stateOnly, all_insertAt 1890 113 _ _ store1890_stateOnly, all_insertAt 1878 101 _ _ store1878_stateOnly, all_insertAt 1867 90 _ _ store1867_stateOnly, all_insertAt 1855 78 _ _ store1855_stateOnly, all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact twelfthFullPrefix_all

def thirteenthTruePrefix : List Nat := insertAt 1913 136 (insertAt 1901 124 (insertAt 1890 113 (insertAt 1878 101 (insertAt 1867 90 (insertAt 1855 78 (insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (thirteenthFullPrefix))))))))))))

set_option maxRecDepth 1000000 in
theorem thirteenthTruePrefix_eq : thirteenthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895, 1896, 1897, 1898, 1899, 1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912, 1913, 1914, 1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1923] := by decide

set_option maxRecDepth 1000000 in
theorem thirteenthFullPrefix_filter :
    thirteenthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = thirteenthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhHk _ seventhHk_notStore
    · exact filter_eq_self_of_all eighthPrefix _ eighthPrefix_notStore
    · exact filter_eq_self_of_all eighthHk _ eighthHk_notStore
    · exact filter_eq_self_of_all ninthPrefix _ ninthPrefix_notStore
    · exact filter_eq_self_of_all ninthHk _ ninthHk_notStore
    · exact filter_eq_self_of_all tenthPrefix _ tenthPrefix_notStore
    · exact filter_eq_self_of_all tenthHk _ tenthHk_notStore
    · exact filter_eq_self_of_all eleventhPrefix _ eleventhPrefix_notStore
    · exact filter_eq_self_of_all eleventhHk _ eleventhHk_notStore
    · exact filter_eq_self_of_all twelfthPrefix _ twelfthPrefix_notStore
    · exact filter_eq_self_of_all twelfthHk _ twelfthHk_notStore
    · exact filter_eq_self_of_all thirteenthPrefix _ thirteenthPrefix_notStore
    · exact filter_eq_self_of_all thirteenthInter _ thirteenthInter_notStore
  rw [show thirteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem thirteenthFullPrefix_all : thirteenthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show thirteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhHk_stateOnly, eighthPrefix_stateOnly, eighthHk_stateOnly, ninthPrefix_stateOnly, ninthHk_stateOnly, tenthPrefix_stateOnly, tenthHk_stateOnly, eleventhPrefix_stateOnly, eleventhHk_stateOnly, twelfthPrefix_stateOnly, twelfthHk_stateOnly, thirteenthPrefix_stateOnly, thirteenthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem thirteenthTruePrefix_filter :
    thirteenthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = thirteenthFullPrefix := by
  simp only [thirteenthTruePrefix]
  rw [filter_insertAt 1913 136 _ store1913_isStore, filter_insertAt 1901 124 _ store1901_isStore, filter_insertAt 1890 113 _ store1890_isStore, filter_insertAt 1878 101 _ store1878_isStore, filter_insertAt 1867 90 _ store1867_isStore, filter_insertAt 1855 78 _ store1855_isStore, filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact thirteenthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem thirteenthTruePrefix_all : thirteenthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [thirteenthTruePrefix]
  rw [all_insertAt 1913 136 _ _ store1913_stateOnly, all_insertAt 1901 124 _ _ store1901_stateOnly, all_insertAt 1890 113 _ _ store1890_stateOnly, all_insertAt 1878 101 _ _ store1878_stateOnly, all_insertAt 1867 90 _ _ store1867_stateOnly, all_insertAt 1855 78 _ _ store1855_stateOnly, all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact thirteenthFullPrefix_all

def fourteenthTruePrefix : List Nat := insertAt 1924 147 (insertAt 1913 136 (insertAt 1901 124 (insertAt 1890 113 (insertAt 1878 101 (insertAt 1867 90 (insertAt 1855 78 (insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (fourteenthFullPrefix)))))))))))))

set_option maxRecDepth 1000000 in
theorem fourteenthTruePrefix_eq : fourteenthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895, 1896, 1897, 1898, 1899, 1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912, 1913, 1914, 1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932, 1933, 1934, 1935] := by decide

set_option maxRecDepth 1000000 in
theorem fourteenthFullPrefix_filter :
    fourteenthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = fourteenthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhHk _ seventhHk_notStore
    · exact filter_eq_self_of_all eighthPrefix _ eighthPrefix_notStore
    · exact filter_eq_self_of_all eighthHk _ eighthHk_notStore
    · exact filter_eq_self_of_all ninthPrefix _ ninthPrefix_notStore
    · exact filter_eq_self_of_all ninthHk _ ninthHk_notStore
    · exact filter_eq_self_of_all tenthPrefix _ tenthPrefix_notStore
    · exact filter_eq_self_of_all tenthHk _ tenthHk_notStore
    · exact filter_eq_self_of_all eleventhPrefix _ eleventhPrefix_notStore
    · exact filter_eq_self_of_all eleventhHk _ eleventhHk_notStore
    · exact filter_eq_self_of_all twelfthPrefix _ twelfthPrefix_notStore
    · exact filter_eq_self_of_all twelfthHk _ twelfthHk_notStore
    · exact filter_eq_self_of_all thirteenthPrefix _ thirteenthPrefix_notStore
    · exact filter_eq_self_of_all thirteenthHk _ thirteenthHk_notStore
    · exact filter_eq_self_of_all fourteenthPrefix _ fourteenthPrefix_notStore
    · exact filter_eq_self_of_all fourteenthInter _ fourteenthInter_notStore
  rw [show fourteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem fourteenthFullPrefix_all : fourteenthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show fourteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhHk_stateOnly, eighthPrefix_stateOnly, eighthHk_stateOnly, ninthPrefix_stateOnly, ninthHk_stateOnly, tenthPrefix_stateOnly, tenthHk_stateOnly, eleventhPrefix_stateOnly, eleventhHk_stateOnly, twelfthPrefix_stateOnly, twelfthHk_stateOnly, thirteenthPrefix_stateOnly, thirteenthHk_stateOnly, fourteenthPrefix_stateOnly, fourteenthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem fourteenthTruePrefix_filter :
    fourteenthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = fourteenthFullPrefix := by
  simp only [fourteenthTruePrefix]
  rw [filter_insertAt 1924 147 _ store1924_isStore, filter_insertAt 1913 136 _ store1913_isStore, filter_insertAt 1901 124 _ store1901_isStore, filter_insertAt 1890 113 _ store1890_isStore, filter_insertAt 1878 101 _ store1878_isStore, filter_insertAt 1867 90 _ store1867_isStore, filter_insertAt 1855 78 _ store1855_isStore, filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact fourteenthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem fourteenthTruePrefix_all : fourteenthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [fourteenthTruePrefix]
  rw [all_insertAt 1924 147 _ _ store1924_stateOnly, all_insertAt 1913 136 _ _ store1913_stateOnly, all_insertAt 1901 124 _ _ store1901_stateOnly, all_insertAt 1890 113 _ _ store1890_stateOnly, all_insertAt 1878 101 _ _ store1878_stateOnly, all_insertAt 1867 90 _ _ store1867_stateOnly, all_insertAt 1855 78 _ _ store1855_stateOnly, all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact fourteenthFullPrefix_all

def fifteenthTruePrefix : List Nat := insertAt 1936 159 (insertAt 1924 147 (insertAt 1913 136 (insertAt 1901 124 (insertAt 1890 113 (insertAt 1878 101 (insertAt 1867 90 (insertAt 1855 78 (insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (fifteenthFullPrefix))))))))))))))

set_option maxRecDepth 1000000 in
theorem fifteenthTruePrefix_eq : fifteenthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895, 1896, 1897, 1898, 1899, 1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912, 1913, 1914, 1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932, 1933, 1934, 1935, 1936, 1937, 1938, 1939, 1940, 1941, 1942, 1943, 1944, 1945, 1946] := by decide

set_option maxRecDepth 1000000 in
theorem fifteenthFullPrefix_filter :
    fifteenthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = fifteenthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhHk _ seventhHk_notStore
    · exact filter_eq_self_of_all eighthPrefix _ eighthPrefix_notStore
    · exact filter_eq_self_of_all eighthHk _ eighthHk_notStore
    · exact filter_eq_self_of_all ninthPrefix _ ninthPrefix_notStore
    · exact filter_eq_self_of_all ninthHk _ ninthHk_notStore
    · exact filter_eq_self_of_all tenthPrefix _ tenthPrefix_notStore
    · exact filter_eq_self_of_all tenthHk _ tenthHk_notStore
    · exact filter_eq_self_of_all eleventhPrefix _ eleventhPrefix_notStore
    · exact filter_eq_self_of_all eleventhHk _ eleventhHk_notStore
    · exact filter_eq_self_of_all twelfthPrefix _ twelfthPrefix_notStore
    · exact filter_eq_self_of_all twelfthHk _ twelfthHk_notStore
    · exact filter_eq_self_of_all thirteenthPrefix _ thirteenthPrefix_notStore
    · exact filter_eq_self_of_all thirteenthHk _ thirteenthHk_notStore
    · exact filter_eq_self_of_all fourteenthPrefix _ fourteenthPrefix_notStore
    · exact filter_eq_self_of_all fourteenthHk _ fourteenthHk_notStore
    · exact filter_eq_self_of_all fifteenthPrefix _ fifteenthPrefix_notStore
    · exact filter_eq_self_of_all fifteenthInter _ fifteenthInter_notStore
  rw [show fifteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem fifteenthFullPrefix_all : fifteenthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show fifteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhHk_stateOnly, eighthPrefix_stateOnly, eighthHk_stateOnly, ninthPrefix_stateOnly, ninthHk_stateOnly, tenthPrefix_stateOnly, tenthHk_stateOnly, eleventhPrefix_stateOnly, eleventhHk_stateOnly, twelfthPrefix_stateOnly, twelfthHk_stateOnly, thirteenthPrefix_stateOnly, thirteenthHk_stateOnly, fourteenthPrefix_stateOnly, fourteenthHk_stateOnly, fifteenthPrefix_stateOnly, fifteenthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem fifteenthTruePrefix_filter :
    fifteenthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = fifteenthFullPrefix := by
  simp only [fifteenthTruePrefix]
  rw [filter_insertAt 1936 159 _ store1936_isStore, filter_insertAt 1924 147 _ store1924_isStore, filter_insertAt 1913 136 _ store1913_isStore, filter_insertAt 1901 124 _ store1901_isStore, filter_insertAt 1890 113 _ store1890_isStore, filter_insertAt 1878 101 _ store1878_isStore, filter_insertAt 1867 90 _ store1867_isStore, filter_insertAt 1855 78 _ store1855_isStore, filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact fifteenthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem fifteenthTruePrefix_all : fifteenthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [fifteenthTruePrefix]
  rw [all_insertAt 1936 159 _ _ store1936_stateOnly, all_insertAt 1924 147 _ _ store1924_stateOnly, all_insertAt 1913 136 _ _ store1913_stateOnly, all_insertAt 1901 124 _ _ store1901_stateOnly, all_insertAt 1890 113 _ _ store1890_stateOnly, all_insertAt 1878 101 _ _ store1878_stateOnly, all_insertAt 1867 90 _ _ store1867_stateOnly, all_insertAt 1855 78 _ _ store1855_stateOnly, all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact fifteenthFullPrefix_all

def sixteenthTruePrefix : List Nat := insertAt 1947 170 (insertAt 1936 159 (insertAt 1924 147 (insertAt 1913 136 (insertAt 1901 124 (insertAt 1890 113 (insertAt 1878 101 (insertAt 1867 90 (insertAt 1855 78 (insertAt 1844 67 (insertAt 1832 55 (insertAt 1821 44 (insertAt 1809 32 (insertAt 1798 21 (insertAt 1787 10 (sixteenthFullPrefix)))))))))))))))

set_option maxRecDepth 1000000 in
theorem sixteenthTruePrefix_eq : sixteenthTruePrefix = [1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895, 1896, 1897, 1898, 1899, 1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912, 1913, 1914, 1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932, 1933, 1934, 1935, 1936, 1937, 1938, 1939, 1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949, 1950, 1951, 1952, 1953, 1954, 1955] := by decide

set_option maxRecDepth 1000000 in
theorem sixteenthFullPrefix_filter :
    sixteenthFullPrefix.filter (fun pc => !fmhaIsStorePc pc) = sixteenthFullPrefix := by
  have hmap : [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk, sixteenthPrefix, sixteenthInter].map (fun p => p.filter (fun pc => !fmhaIsStorePc pc)) = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk, sixteenthPrefix, sixteenthInter] := by
    apply map_filter_self
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filter_eq_self_of_all w1Prefix _ w1Prefix_notStore
    · exact filter_eq_self_of_all secondPrefix _ secondPrefix_notStore
    · exact filter_eq_self_of_all secondHk _ secondHk_notStore
    · exact filter_eq_self_of_all thirdPrefix _ thirdPrefix_notStore
    · exact filter_eq_self_of_all thirdHk _ thirdHk_notStore
    · exact filter_eq_self_of_all fourthPrefix _ fourthPrefix_notStore
    · exact filter_eq_self_of_all fourthHk _ fourthHk_notStore
    · exact filter_eq_self_of_all fifthPrefix _ fifthPrefix_notStore
    · exact filter_eq_self_of_all fifthHk _ fifthHk_notStore
    · exact filter_eq_self_of_all sixthPrefix _ sixthPrefix_notStore
    · exact filter_eq_self_of_all sixthHk _ sixthHk_notStore
    · exact filter_eq_self_of_all seventhPrefix _ seventhPrefix_notStore
    · exact filter_eq_self_of_all seventhHk _ seventhHk_notStore
    · exact filter_eq_self_of_all eighthPrefix _ eighthPrefix_notStore
    · exact filter_eq_self_of_all eighthHk _ eighthHk_notStore
    · exact filter_eq_self_of_all ninthPrefix _ ninthPrefix_notStore
    · exact filter_eq_self_of_all ninthHk _ ninthHk_notStore
    · exact filter_eq_self_of_all tenthPrefix _ tenthPrefix_notStore
    · exact filter_eq_self_of_all tenthHk _ tenthHk_notStore
    · exact filter_eq_self_of_all eleventhPrefix _ eleventhPrefix_notStore
    · exact filter_eq_self_of_all eleventhHk _ eleventhHk_notStore
    · exact filter_eq_self_of_all twelfthPrefix _ twelfthPrefix_notStore
    · exact filter_eq_self_of_all twelfthHk _ twelfthHk_notStore
    · exact filter_eq_self_of_all thirteenthPrefix _ thirteenthPrefix_notStore
    · exact filter_eq_self_of_all thirteenthHk _ thirteenthHk_notStore
    · exact filter_eq_self_of_all fourteenthPrefix _ fourteenthPrefix_notStore
    · exact filter_eq_self_of_all fourteenthHk _ fourteenthHk_notStore
    · exact filter_eq_self_of_all fifteenthPrefix _ fifteenthPrefix_notStore
    · exact filter_eq_self_of_all fifteenthHk _ fifteenthHk_notStore
    · exact filter_eq_self_of_all sixteenthPrefix _ sixteenthPrefix_notStore
    · exact filter_eq_self_of_all sixteenthInter _ sixteenthInter_notStore
  rw [show sixteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk, sixteenthPrefix, sixteenthInter].flatten from rfl, filter_flatten, hmap]

set_option maxRecDepth 1000000 in
theorem sixteenthFullPrefix_all : sixteenthFullPrefix.all fmhaStepStateOnly = true := by
  rw [show sixteenthFullPrefix = [w1Prefix, secondPrefix, secondHk, thirdPrefix, thirdHk, fourthPrefix, fourthHk, fifthPrefix, fifthHk, sixthPrefix, sixthHk, seventhPrefix, seventhHk, eighthPrefix, eighthHk, ninthPrefix, ninthHk, tenthPrefix, tenthHk, eleventhPrefix, eleventhHk, twelfthPrefix, twelfthHk, thirteenthPrefix, thirteenthHk, fourteenthPrefix, fourteenthHk, fifteenthPrefix, fifteenthHk, sixteenthPrefix, sixteenthInter].flatten from rfl, flatten_all]
  simp [w1Prefix_stateOnly, secondPrefix_stateOnly, secondHk_stateOnly, thirdPrefix_stateOnly, thirdHk_stateOnly, fourthPrefix_stateOnly, fourthHk_stateOnly, fifthPrefix_stateOnly, fifthHk_stateOnly, sixthPrefix_stateOnly, sixthHk_stateOnly, seventhPrefix_stateOnly, seventhHk_stateOnly, eighthPrefix_stateOnly, eighthHk_stateOnly, ninthPrefix_stateOnly, ninthHk_stateOnly, tenthPrefix_stateOnly, tenthHk_stateOnly, eleventhPrefix_stateOnly, eleventhHk_stateOnly, twelfthPrefix_stateOnly, twelfthHk_stateOnly, thirteenthPrefix_stateOnly, thirteenthHk_stateOnly, fourteenthPrefix_stateOnly, fourteenthHk_stateOnly, fifteenthPrefix_stateOnly, fifteenthHk_stateOnly, sixteenthPrefix_stateOnly, sixteenthInter_stateOnly]

set_option maxRecDepth 1000000 in
theorem sixteenthTruePrefix_filter :
    sixteenthTruePrefix.filter (fun pc => !fmhaIsStorePc pc) = sixteenthFullPrefix := by
  simp only [sixteenthTruePrefix]
  rw [filter_insertAt 1947 170 _ store1947_isStore, filter_insertAt 1936 159 _ store1936_isStore, filter_insertAt 1924 147 _ store1924_isStore, filter_insertAt 1913 136 _ store1913_isStore, filter_insertAt 1901 124 _ store1901_isStore, filter_insertAt 1890 113 _ store1890_isStore, filter_insertAt 1878 101 _ store1878_isStore, filter_insertAt 1867 90 _ store1867_isStore, filter_insertAt 1855 78 _ store1855_isStore, filter_insertAt 1844 67 _ store1844_isStore, filter_insertAt 1832 55 _ store1832_isStore, filter_insertAt 1821 44 _ store1821_isStore, filter_insertAt 1809 32 _ store1809_isStore, filter_insertAt 1798 21 _ store1798_isStore, filter_insertAt 1787 10 _ store1787_isStore]
  exact sixteenthFullPrefix_filter

set_option maxRecDepth 1000000 in
theorem sixteenthTruePrefix_all : sixteenthTruePrefix.all fmhaStepStateOnly = true := by
  simp only [sixteenthTruePrefix]
  rw [all_insertAt 1947 170 _ _ store1947_stateOnly, all_insertAt 1936 159 _ _ store1936_stateOnly, all_insertAt 1924 147 _ _ store1924_stateOnly, all_insertAt 1913 136 _ _ store1913_stateOnly, all_insertAt 1901 124 _ _ store1901_stateOnly, all_insertAt 1890 113 _ _ store1890_stateOnly, all_insertAt 1878 101 _ _ store1878_stateOnly, all_insertAt 1867 90 _ _ store1867_stateOnly, all_insertAt 1855 78 _ _ store1855_stateOnly, all_insertAt 1844 67 _ _ store1844_stateOnly, all_insertAt 1832 55 _ _ store1832_stateOnly, all_insertAt 1821 44 _ _ store1821_stateOnly, all_insertAt 1809 32 _ _ store1809_stateOnly, all_insertAt 1798 21 _ _ store1798_stateOnly, all_insertAt 1787 10 _ _ store1787_stateOnly]
  exact sixteenthFullPrefix_all

set_option maxRecDepth 1000000 in
theorem secondTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m secondTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1798 = some p)
    (hp : parseTlaAddr store1798.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1798.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (82 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (82 + row) col) (m.state.regs 4 (8 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state secondTruePrefix m secondTruePrefix_all mT hT
  rw [secondTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1798 = some p := by
    rw [hst]
    exact hstep
  have hb := secondFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem thirdTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m thirdTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1809 = some p)
    (hp : parseTlaAddr store1809.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1809.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (90 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (90 + row) col) (m.state.regs 4 (0 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state thirdTruePrefix m thirdTruePrefix_all mT hT
  rw [thirdTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1809 = some p := by
    rw [hst]
    exact hstep
  have hb := thirdFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem fourthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m fourthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1821 = some p)
    (hp : parseTlaAddr store1821.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1821.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (98 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (98 + row) col) (m.state.regs 4 (8 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state fourthTruePrefix m fourthTruePrefix_all mT hT
  rw [fourthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1821 = some p := by
    rw [hst]
    exact hstep
  have hb := fourthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem fifthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m fifthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1832 = some p)
    (hp : parseTlaAddr store1832.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1832.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (106 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (106 + row) col) (m.state.regs 4 (0 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state fifthTruePrefix m fifthTruePrefix_all mT hT
  rw [fifthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1832 = some p := by
    rw [hst]
    exact hstep
  have hb := fifthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem sixthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m sixthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1844 = some p)
    (hp : parseTlaAddr store1844.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1844.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (114 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (114 + row) col) (m.state.regs 4 (8 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state sixthTruePrefix m sixthTruePrefix_all mT hT
  rw [sixthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1844 = some p := by
    rw [hst]
    exact hstep
  have hb := sixthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem seventhTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m seventhTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1855 = some p)
    (hp : parseTlaAddr store1855.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1855.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (122 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (122 + row) col) (m.state.regs 4 (0 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state seventhTruePrefix m seventhTruePrefix_all mT hT
  rw [seventhTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1855 = some p := by
    rw [hst]
    exact hstep
  have hb := seventhFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem eighthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m eighthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1867 = some p)
    (hp : parseTlaAddr store1867.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1867.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (130 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (130 + row) col) (m.state.regs 4 (8 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state eighthTruePrefix m eighthTruePrefix_all mT hT
  rw [eighthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1867 = some p := by
    rw [hst]
    exact hstep
  have hb := eighthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem ninthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m ninthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1878 = some p)
    (hp : parseTlaAddr store1878.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1878.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (138 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (138 + row) col) (m.state.regs 4 (0 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state ninthTruePrefix m ninthTruePrefix_all mT hT
  rw [ninthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1878 = some p := by
    rw [hst]
    exact hstep
  have hb := ninthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem tenthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m tenthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1890 = some p)
    (hp : parseTlaAddr store1890.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1890.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (146 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (146 + row) col) (m.state.regs 4 (8 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state tenthTruePrefix m tenthTruePrefix_all mT hT
  rw [tenthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1890 = some p := by
    rw [hst]
    exact hstep
  have hb := tenthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem eleventhTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m eleventhTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1901 = some p)
    (hp : parseTlaAddr store1901.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1901.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (154 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (154 + row) col) (m.state.regs 4 (0 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state eleventhTruePrefix m eleventhTruePrefix_all mT hT
  rw [eleventhTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1901 = some p := by
    rw [hst]
    exact hstep
  have hb := eleventhFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem twelfthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m twelfthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1913 = some p)
    (hp : parseTlaAddr store1913.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1913.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (162 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (162 + row) col) (m.state.regs 4 (8 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state twelfthTruePrefix m twelfthTruePrefix_all mT hT
  rw [twelfthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1913 = some p := by
    rw [hst]
    exact hstep
  have hb := twelfthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem thirteenthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m thirteenthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1924 = some p)
    (hp : parseTlaAddr store1924.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1924.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (170 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (170 + row) col) (m.state.regs 4 (0 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state thirteenthTruePrefix m thirteenthTruePrefix_all mT hT
  rw [thirteenthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1924 = some p := by
    rw [hst]
    exact hstep
  have hb := thirteenthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem fourteenthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m fourteenthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1936 = some p)
    (hp : parseTlaAddr store1936.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1936.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (178 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (178 + row) col) (m.state.regs 4 (8 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state fourteenthTruePrefix m fourteenthTruePrefix_all mT hT
  rw [fourteenthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1936 = some p := by
    rw [hst]
    exact hstep
  have hb := fourteenthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem fifteenthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m fifteenthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1947 = some p)
    (hp : parseTlaAddr store1947.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1947.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (186 + row) col) *
        f32SignedValue (m.state.regs 4 (0 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (186 + row) col) (m.state.regs 4 (0 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state fifteenthTruePrefix m fifteenthTruePrefix_all mT hT
  rw [fifteenthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1947 = some p := by
    rw [hst]
    exact hstep
  have hb := fifteenthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

set_option maxRecDepth 1000000 in
theorem sixteenthTrueProgramStore (m mT : TlaFullMachine) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (a : TlaAddr)
    (hT : runPcs m sixteenthTruePrefix = some mT)
    (hstep : TlaBlock2d.loadStoreStep mT.state mem bti store1956 = some p)
    (hp : parseTlaAddr store1956.addr = some a)
    (row col : Nat) (hr : row < 8) (hc : col < 8)
    (ha : store1956.exec.elementActive (row * 8 + col) = true)
    (hok : f32MulOk (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row))) :
    (f32SignedValue (p.2.loadTile (a.effAddr mT.state bti) (row * 8 + col)) -
      f32SignedValue (m.state.regs (194 + row) col) *
        f32SignedValue (m.state.regs 4 (8 + row))).abs ≤
      f32HalfUlp (fp32Mul (m.state.regs (194 + row) col) (m.state.regs 4 (8 + row))) := by
  obtain ⟨m'', h'', hst⟩ := runPcs_filter_store_state sixteenthTruePrefix m sixteenthTruePrefix_all mT hT
  rw [sixteenthTruePrefix_filter] at h''
  have hstep' : TlaBlock2d.loadStoreStep m''.state mem bti store1956 = some p := by
    rw [hst]
    exact hstep
  have hb := sixteenthFullProgramStore m m'' mem bti p a h'' hstep' hp row col hr hc ha hok
  rw [hst] at hb
  exact hb

end IntelGpu
