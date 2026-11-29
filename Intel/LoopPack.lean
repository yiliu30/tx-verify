-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.DwordView

@[expose] public section

/-!
# The loop vector add's 24-lane pack layout

The native IGC assembly confirms how the two 16-lane moves cover 24 active
lanes. For example the low-dword pack is

```
mov (16|M0)  r20.0<1>:d  r15.0<2;1,0>:d
mov (16|M16) r21.0<1>:d  r17.0<2;1,0>:d
```

The first writes dword 0..15 from source 0,2,...,30. The second writes dword
8..23 from source 16,18,...,46. The overlap 8..15 receives the same values, so
the combined result is `dst[j] = src[2*j]` for `j < 24`.

This module gives that layout as a pointwise dword function and proves the
corresponding writeback into a qword-per-lane register.
-/

namespace IntelGpu

/-- The two-move even-dword pack for 24 lanes. -/
def packEven24 (r : DRegs) (srcBase dstBase : Nat) : DRegs :=
  fun d =>
    if dstBase ≤ d ∧ d < dstBase + 24 then r (srcBase + 2 * (d - dstBase))
    else r d

/-- The two-move odd-dword pack for 24 lanes. -/
def packOdd24 (r : DRegs) (srcBase dstBase : Nat) : DRegs :=
  fun d =>
    if dstBase ≤ d ∧ d < dstBase + 24 then r (srcBase + 2 * (d - dstBase) + 1)
    else r d

theorem packEven24_value (r : DRegs) (srcBase dstBase j : Nat) (hj : j < 24) :
    packEven24 r srcBase dstBase (dstBase + j) = r (srcBase + 2 * j) := by
  simp [packEven24, hj]

theorem packOdd24_value (r : DRegs) (srcBase dstBase j : Nat) (hj : j < 24) :
    packOdd24 r srcBase dstBase (dstBase + j) = r (srcBase + 2 * j + 1) := by
  simp [packOdd24, hj]

/-- The native M1 window: destination dwords 0..15 from source 0,2,...,30. -/
def m1Pack (r : DRegs) (srcBase dstBase : Nat) : DRegs :=
  fun d =>
    if dstBase ≤ d ∧ d < dstBase + 16 then r (srcBase + 2 * (d - dstBase))
    else r d

/-- The native M5 window: destination dwords 8..23 from source 16,18,...,46. -/
def m5Pack (src dst : DRegs) (srcBase dstBase : Nat) : DRegs :=
  fun d =>
    if dstBase + 8 ≤ d ∧ d < dstBase + 24 then src (srcBase + 2 * (d - dstBase))
    else dst d

/-- The even M1+M5 pair has the 24-lane pack semantics; the overlap is
idempotent. -/
theorem m5_m1_even (r : DRegs) (srcBase dstBase j : Nat) (hj : j < 24) :
    m5Pack r (m1Pack r srcBase dstBase) srcBase dstBase (dstBase + j) =
      r (srcBase + 2 * j) := by
  by_cases h1 : j < 8
  · have hnot : ¬ (dstBase + 8 ≤ dstBase + j) := by omega
    have hsub : dstBase + j - dstBase = j := by omega
    have h16 : dstBase + j < dstBase + 16 := by omega
    simp [m5Pack, m1Pack, hnot, h16, hsub]
  · by_cases h2 : j < 16
    · have hlow : dstBase + 8 ≤ dstBase + j := by omega
      have hhigh : dstBase + j < dstBase + 24 := by omega
      have hsub : dstBase + j - dstBase = j := by omega
      simp [m5Pack, hlow, hhigh, hsub]
    · have hlow : dstBase + 8 ≤ dstBase + j := by omega
      have hhigh : dstBase + j < dstBase + 24 := by omega
      have hsub : dstBase + j - dstBase = j := by omega
      simp [m5Pack, hlow, hhigh, hsub]

/-- The odd M1+M5 pair for the high dwords. -/
def m1PackOdd (r : DRegs) (srcBase dstBase : Nat) : DRegs :=
  fun d =>
    if dstBase ≤ d ∧ d < dstBase + 16 then r (srcBase + 2 * (d - dstBase) + 1)
    else r d

def m5PackOdd (src dst : DRegs) (srcBase dstBase : Nat) : DRegs :=
  fun d =>
    if dstBase + 8 ≤ d ∧ d < dstBase + 24 then src (srcBase + 2 * (d - dstBase) + 1)
    else dst d

theorem m5_m1_odd (r : DRegs) (srcBase dstBase j : Nat) (hj : j < 24) :
    m5PackOdd r (m1PackOdd r srcBase dstBase) srcBase dstBase (dstBase + j) =
      r (srcBase + 2 * j + 1) := by
  by_cases h1 : j < 8
  · have hnot : ¬ (dstBase + 8 ≤ dstBase + j) := by omega
    have hsub : dstBase + j - dstBase = j := by omega
    have h16 : dstBase + j < dstBase + 16 := by omega
    simp [m5PackOdd, m1PackOdd, hnot, h16, hsub]
  · by_cases h2 : j < 16
    · have hlow : dstBase + 8 ≤ dstBase + j := by omega
      have hhigh : dstBase + j < dstBase + 24 := by omega
      have hsub : dstBase + j - dstBase = j := by omega
      simp [m5PackOdd, hlow, hhigh, hsub]
    · have hlow : dstBase + 8 ≤ dstBase + j := by omega
      have hhigh : dstBase + j < dstBase + 24 := by omega
      have hsub : dstBase + j - dstBase = j := by omega
      simp [m5PackOdd, hlow, hhigh, hsub]

/-- The dword view of a qword-per-lane ID array. -/
def idDwords (ids : Nat → Addr) : DRegs :=
  fun d =>
    if d % 2 = 0 then (ids (d / 2)).truncate 32
    else ((ids (d / 2)) >>> 32).truncate 32

theorem packLow_dword (ids : Nat → Addr) (j : Nat) (hj : j < 24) :
    packEven24 (idDwords ids) 0 0 j = (ids j).truncate 32 := by
  rw [show j = 0 + j by omega, packEven24_value _ 0 0 j hj]
  have h2 : (2 * j) % 2 = 0 := by omega
  have hd : (2 * j) / 2 = j := by omega
  simp [idDwords, h2, hd]

theorem packHigh_dword (ids : Nat → Addr) (j : Nat) (hj : j < 24) :
    packOdd24 (idDwords ids) 0 0 j = ((ids j) >>> 32).truncate 32 := by
  rw [show j = 0 + j by omega, packOdd24_value _ 0 0 j hj]
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  have hd : (2 * j + 1) / 2 = j := by omega
  simp [idDwords, h2, hd]

/-- Write 24 lanes of low/high dwords into the qword-per-lane destination. -/
def writeId24 (r : DRegs) (low high : Nat → Word) : DRegs :=
  fun d =>
    if d < 48 ∧ d % 2 = 0 then low (d / 2)
    else if d < 48 ∧ d % 2 = 1 then high (d / 2)
    else r d

theorem writeId24_qword (r : DRegs) (low high : Nat → Word) (l : Nat) (hl : l < 24) :
    qwordOf (writeId24 r low high) l =
      (low l).zeroExtend 64 ||| ((high l).zeroExtend 64 <<< 32) := by
  have h2 : 2 * l < 48 := by omega
  have h2' : 2 * l + 1 < 48 := by omega
  have he : (2 * l) % 2 = 0 := by omega
  have ho : (2 * l + 1) % 2 = 1 := by omega
  have hdiv : (2 * l + 1) / 2 = l := by omega
  simp [qwordOf, packWords, writeId24, h2, h2', he, ho, hdiv]

/-- The loop-carried index after one iteration: take the new id when the
continuation predicate is true, otherwise keep the old id. -/
def selectId (old new : Nat → Addr) (takeNew : Nat → Bool) : Nat → Addr :=
  fun l => if takeNew l then new l else old l

theorem selectId_true (old new : Nat → Addr) (takeNew : Nat → Bool) (l : Nat)
    (h : takeNew l = true) :
    selectId old new takeNew l = new l := by
  simp [selectId, h]

theorem selectId_false (old new : Nat → Addr) (takeNew : Nat → Bool) (l : Nat)
    (h : takeNew l = false) :
    selectId old new takeNew l = old l := by
  simp [selectId, h]

/-- Writing the selected low/high dwords back into the qword register
reconstructs the selected 64-bit id. -/
theorem writeId24_selected_qword (r : DRegs) (old new : Nat → Addr)
    (takeNew : Nat → Bool) (l : Nat) (hl : l < 24) :
    qwordOf (writeId24 r
      (fun l => (selectId old new takeNew l).truncate 32)
      (fun l => ((selectId old new takeNew l) >>> 32).truncate 32)) l =
      selectId old new takeNew l := by
  rw [writeId24_qword r _ _ l hl]
  exact packWords_id _

end IntelGpu
