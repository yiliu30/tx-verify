-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaOperandLoad
public import Intel.TlaFmhaLoad
public import Intel.Mainloop
public import Intel.FmhaPrefillCoverage
public import Intel.TlaFmhaDpasBase

@[expose] public section

/-!
# Physical 8x8x16 BF16 operand layout

This module follows the Xe DPAS atom traits in CUTE
(`mma_traits_xe.hpp`): the A fragment is M x K row-major with VNNI-packed K
(two BF16 per dword), the B fragment is K x N VNNI-packed, and C is
`readTileC`. Concretely, for a BF16 `dpas.8x8 (16|M0)`:

* A: `A(m,k) = half k%2 of rf (base+m) (k/2)` (8 registers, one row each);
* B: `B(k,n) = half k%2 of rf (base+n) (k/2)` (8 registers, one column each);
* C: `C(m,n) = rf (acc+m) n` (8 registers, `readTileC`).

The load bridges show that a 4-register load fills four A rows and a
16-register load fills two 8-register B tiles.
-/

namespace IntelGpu

/-- Select the low/high BF16 half of a packed dword for VNNI depth `k`. -/
def bf16Half (dw : Word) (k : Nat) : Word :=
  if k % 2 = 0 then bf16Word (bf16Lo dw) else bf16Word (bf16Hi dw)

/-- Physical A read: row per register, VNNI-packed K. -/
def readA16 (rf : RegFile) (base : Nat) (m k : Nat) : Word :=
  bf16Half (rf (base + m) (k / 2)) k

/-- Physical B read: column per register, VNNI-packed K. -/
def readB16 (rf : RegFile) (base : Nat) (k n : Nat) : Word :=
  bf16Half (rf (base + n) (k / 2)) k

/-- The physical BF16 slab of one atom. `dpasSlab` passes the depth first,
so the A read is wrapped to keep row/depth in the physical order. -/
def physSlab (rf : RegFile) (d : FmhaDpas) (m n : Nat) : Word :=
  dpasSlab 16 (fun k m' => readA16 rf d.srcA m' k)
    (fun k n' => readB16 rf d.srcB k n') m n

/-- Execute one atom with the physical layout. -/
def physStep (rf : RegFile) (d : FmhaDpas) : RegFile :=
  writeTileC rf d.acc0 (fun m n => readTileC rf d.acc0 m n + physSlab rf d m n)

theorem physStep_acc0 (rf : RegFile) (d : FmhaDpas) (m n : Nat)
    (hm : m < 8) (hn : n < 8) :
    readTileC (physStep rf d) d.acc0 m n =
      readTileC rf d.acc0 m n + physSlab rf d m n := by
  unfold physStep
  exact readTileC_writeTileC rf d.acc0 _ m n hm hn

theorem physStep_frame (rf : RegFile) (d : FmhaDpas) (r e : Nat)
    (h : ¬ inTileC d.acc0 r e) : physStep rf d r e = rf r e := by
  unfold physStep
  exact writeTileC_frame rf d.acc0 _ r e h

/-- A C block does not disturb a physical A read that is entirely below it. -/
theorem readA16_writeTileC_below (rf : RegFile) (C : Nat → Nat → Word)
    (base acc m k : Nat) (hm : m < 8) (h : base + 8 ≤ acc) :
    readA16 (writeTileC rf acc C) base m k = readA16 rf base m k := by
  unfold readA16 writeTileC inTileC bf16Half
  have hnot : ¬ (acc ≤ base + m ∧ base + m < acc + 8 ∧ k / 2 < 8) := by omega
  simp [hnot]

/-- A C block does not disturb a physical A read that is entirely above it. -/
theorem readA16_writeTileC_above (rf : RegFile) (C : Nat → Nat → Word)
    (base acc m k : Nat) (hm : m < 8) (h : acc + 8 ≤ base) :
    readA16 (writeTileC rf acc C) base m k = readA16 rf base m k := by
  unfold readA16 writeTileC inTileC bf16Half
  have hnot : ¬ (acc ≤ base + m ∧ base + m < acc + 8 ∧ k / 2 < 8) := by omega
  simp [hnot]

/-- A C block does not disturb a physical B read that is entirely below it. -/
theorem readB16_writeTileC_below (rf : RegFile) (C : Nat → Nat → Word)
    (base acc k n : Nat) (hn : n < 8) (h : base + 8 ≤ acc) :
    readB16 (writeTileC rf acc C) base k n = readB16 rf base k n := by
  unfold readB16 writeTileC inTileC bf16Half
  have hnot : ¬ (acc ≤ base + n ∧ base + n < acc + 8 ∧ k / 2 < 8) := by omega
  simp [hnot]

/-- A C block does not disturb a physical B read that is entirely above it. -/
theorem readB16_writeTileC_above (rf : RegFile) (C : Nat → Nat → Word)
    (base acc k n : Nat) (hn : n < 8) (h : acc + 8 ≤ base) :
    readB16 (writeTileC rf acc C) base k n = readB16 rf base k n := by
  unfold readB16 writeTileC inTileC bf16Half
  have hnot : ¬ (acc ≤ base + n ∧ base + n < acc + 8 ∧ k / 2 < 8) := by omega
  simp [hnot]

/-- A 4-register load fills four physical A rows. -/
theorem readA16_writeWindow (rf : RegFile) (base : Nat) (e : Exec) (f : Nat → Word)
    (m k : Nat) (hm : m < 4) (hk : k < 16)
    (ha : e.elementActive (m * 8 + k / 2) = true) :
    readA16 (writeWindow rf ⟨base, 4⟩ e f) base m k =
      bf16Half (f (m * 8 + k / 2)) k := by
  have hk8 : k / 2 < 8 := by omega
  have hdiv : (m * 8 + k / 2) / 8 = m := by
    rw [Nat.add_comm, Nat.mul_comm m 8]
    rw [Nat.add_mul_div_left (k / 2) m (y := 8) (by decide : 0 < 8), Nat.div_eq_of_lt hk8]
    omega
  have hmod : (m * 8 + k / 2) % 8 = k / 2 := by
    rw [Nat.add_comm, Nat.mul_comm m 8]
    rw [Nat.add_mul_mod_self_left (k / 2) 8 m, Nat.mod_eq_of_lt hk8]
  have hi : m * 8 + k / 2 < (⟨base, 4⟩ : TlaWindow).lanes := by
    show m * 8 + k / 2 < 32
    omega
  have hidx := TlaWindow.index_lane (⟨base, 4⟩ : TlaWindow) (m * 8 + k / 2) hi
  have hreg : (⟨base, 4⟩ : TlaWindow).laneReg (m * 8 + k / 2) = base + m := by
    unfold TlaWindow.laneReg; rw [hdiv]
  have helm : (⟨base, 4⟩ : TlaWindow).laneElem (m * 8 + k / 2) = k / 2 := by
    unfold TlaWindow.laneElem; rw [hmod]
  rw [hreg, helm] at hidx
  unfold readA16 writeWindow
  simp [hidx, ha]

/-- A 16-register load fills eight physical B columns. -/
theorem readB16_writeWindow (rf : RegFile) (base : Nat) (e : Exec) (f : Nat → Word)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : e.elementActive (n * 8 + k / 2) = true) :
    readB16 (writeWindow rf ⟨base, 16⟩ e f) base k n =
      bf16Half (f (n * 8 + k / 2)) k := by
  have hk8 : k / 2 < 8 := by omega
  have hdiv : (n * 8 + k / 2) / 8 = n := by
    rw [Nat.add_comm, Nat.mul_comm n 8]
    rw [Nat.add_mul_div_left (k / 2) n (y := 8) (by decide : 0 < 8), Nat.div_eq_of_lt hk8]
    omega
  have hmod : (n * 8 + k / 2) % 8 = k / 2 := by
    rw [Nat.add_comm, Nat.mul_comm n 8]
    rw [Nat.add_mul_mod_self_left (k / 2) 8 n, Nat.mod_eq_of_lt hk8]
  have hi : n * 8 + k / 2 < (⟨base, 16⟩ : TlaWindow).lanes := by
    show n * 8 + k / 2 < 128
    omega
  have hidx := TlaWindow.index_lane (⟨base, 16⟩ : TlaWindow) (n * 8 + k / 2) hi
  have hreg : (⟨base, 16⟩ : TlaWindow).laneReg (n * 8 + k / 2) = base + n := by
    unfold TlaWindow.laneReg; rw [hdiv]
  have helm : (⟨base, 16⟩ : TlaWindow).laneElem (n * 8 + k / 2) = k / 2 := by
    unfold TlaWindow.laneElem; rw [hmod]
  rw [hreg, helm] at hidx
  unfold readB16 writeWindow
  simp [hidx, ha]

/-- Fold the physical atom step. -/
def physRun (steps : List FmhaDpas) (rf : RegFile) : RegFile :=
  steps.foldl physStep rf

/-- A fixed-accumulator chain in the physical layout is the initial block plus
the ordered physical slab sum. -/
theorem physRun_fixed_acc (steps : List FmhaDpas) (rf : RegFile) (acc : Nat)
    (hacc : ∀ d, d ∈ steps → d.acc0 = acc)
    (hA : ∀ d, d ∈ steps → acc + 8 ≤ d.srcA ∨ d.srcA + 8 ≤ acc)
    (hB : ∀ d, d ∈ steps → acc + 8 ≤ d.srcB ∨ d.srcB + 8 ≤ acc) :
    ∀ m n, m < 8 → n < 8 →
      readTileC (physRun steps rf) acc m n =
        readTileC rf acc m n +
          (steps.map (fun d => physSlab rf d m n)).sum := by
  induction steps generalizing rf with
  | nil => intro m n _ _; simp [physRun]
  | cons d ds ih =>
      intro m n hm hn
      simp only [physRun, List.foldl_cons]
      have hd : d.acc0 = acc := hacc d (by simp)
      have hstep : readTileC (physStep rf d) acc m n =
          readTileC rf acc m n + physSlab rf d m n := by
        simpa [hd] using physStep_acc0 rf d m n hm hn
      change readTileC (physRun ds (physStep rf d)) acc m n = _
      rw [ih (physStep rf d)
        (fun e he => hacc e (by simp [he]))
        (fun e he => hA e (by simp [he]))
        (fun e he => hB e (by simp [he])) m n hm hn]
      have hmap : ds.map (fun e => physSlab (physStep rf d) e m n) =
          ds.map (fun e => physSlab rf e m n) := by
        apply List.map_congr_left
        intro e he
        unfold physSlab
        exact dpasSlab_congr 16 _ _ _ _ m n
          (fun k _ => by
            rcases hA e (by simp [he]) with h | h
            · unfold physStep
              exact readA16_writeTileC_above rf _ e.srcA d.acc0 m k hm
                (by simpa [hd] using h)
            · unfold physStep
              exact readA16_writeTileC_below rf _ e.srcA d.acc0 m k hm
                (by simpa [hd] using h))
          (fun k _ => by
            rcases hB e (by simp [he]) with h | h
            · unfold physStep
              exact readB16_writeTileC_above rf _ e.srcB d.acc0 k n hn
                (by simpa [hd] using h)
            · unfold physStep
              exact readB16_writeTileC_below rf _ e.srcB d.acc0 k n hn
                (by simpa [hd] using h))
      rw [hmap, hstep]
      simp [List.sum_cons, BitVec.add_assoc]

/-- A 16-register load also feeds a sub-base inside the window
(`base` or `base+8` for the 8-register B tiles). -/
theorem readB16_writeWindow_sub (rf : RegFile) (base b : Nat) (e : Exec) (f : Nat → Word)
    (k n : Nat) (hb0 : base ≤ b) (hb1 : b + 8 ≤ base + 16) (hn : n < 8) (hk : k < 16)
    (ha : e.elementActive ((b - base + n) * 8 + k / 2) = true) :
    readB16 (writeWindow rf ⟨base, 16⟩ e f) b k n =
      bf16Half (f ((b - base + n) * 8 + k / 2)) k := by
  have hk8 : k / 2 < 8 := by omega
  have hb' : b - base + n < 16 := by omega
  have hdiv : ((b - base + n) * 8 + k / 2) / 8 = b - base + n := by
    rw [Nat.add_comm, Nat.mul_comm (b - base + n) 8]
    rw [Nat.add_mul_div_left (k / 2) (b - base + n) (y := 8) (by decide : 0 < 8),
      Nat.div_eq_of_lt hk8]
    omega
  have hmod : ((b - base + n) * 8 + k / 2) % 8 = k / 2 := by
    rw [Nat.add_comm, Nat.mul_comm (b - base + n) 8]
    rw [Nat.add_mul_mod_self_left (k / 2) 8 (b - base + n), Nat.mod_eq_of_lt hk8]
  have hi : (b - base + n) * 8 + k / 2 < (⟨base, 16⟩ : TlaWindow).lanes := by
    show (b - base + n) * 8 + k / 2 < 128
    omega
  have hidx := TlaWindow.index_lane (⟨base, 16⟩ : TlaWindow) ((b - base + n) * 8 + k / 2) hi
  have hreg : (⟨base, 16⟩ : TlaWindow).laneReg ((b - base + n) * 8 + k / 2) = b + n := by
    unfold TlaWindow.laneReg
    rw [hdiv, ← Nat.add_assoc, Nat.add_sub_of_le hb0]
  have helm : (⟨base, 16⟩ : TlaWindow).laneElem ((b - base + n) * 8 + k / 2) = k / 2 := by
    unfold TlaWindow.laneElem; rw [hmod]
  rw [hreg, helm] at hidx
  unfold readB16 writeWindow
  simp [hidx, ha]

/-- A 4-register load also feeds a four-row slice of an 8-row A tile.
The slice is `m = (b - baseA) + r` with `r < 4`. -/
theorem readA16_writeWindow_sub (rf : RegFile) (baseA b : Nat) (e : Exec) (f : Nat → Word)
    (m r k : Nat) (hm0 : baseA ≤ b) (hm : m = b - baseA + r) (hr : r < 4) (hk : k < 16)
    (ha : e.elementActive (r * 8 + k / 2) = true) :
    readA16 (writeWindow rf ⟨b, 4⟩ e f) baseA m k =
      bf16Half (f (r * 8 + k / 2)) k := by
  have hk8 : k / 2 < 8 := by omega
  have hdiv : (r * 8 + k / 2) / 8 = r := by
    rw [Nat.add_comm, Nat.mul_comm r 8]
    rw [Nat.add_mul_div_left (k / 2) r (y := 8) (by decide : 0 < 8), Nat.div_eq_of_lt hk8]
    omega
  have hmod : (r * 8 + k / 2) % 8 = k / 2 := by
    rw [Nat.add_comm, Nat.mul_comm r 8]
    rw [Nat.add_mul_mod_self_left (k / 2) 8 r, Nat.mod_eq_of_lt hk8]
  have hi : r * 8 + k / 2 < (⟨b, 4⟩ : TlaWindow).lanes := by
    show r * 8 + k / 2 < 32
    omega
  have hidx := TlaWindow.index_lane (⟨b, 4⟩ : TlaWindow) (r * 8 + k / 2) hi
  have hb : baseA + (b - baseA) = b := Nat.add_sub_of_le hm0
  have hb' : b + r = baseA + (b - baseA + r) :=
    (congrArg (fun t => t + r) hb.symm).trans (Nat.add_assoc _ _ _)
  have hreg : (⟨b, 4⟩ : TlaWindow).laneReg (r * 8 + k / 2) = baseA + m := by
    unfold TlaWindow.laneReg
    rw [hdiv, hm]
    exact hb' 
  have helm : (⟨b, 4⟩ : TlaWindow).laneElem (r * 8 + k / 2) = k / 2 := by
    unfold TlaWindow.laneElem; rw [hmod]
  rw [hreg, helm] at hidx
  unfold readA16 writeWindow
  simp [hidx, ha]

/-- A 16-register load feeds either 8-row A base inside the window
(`b = base` or `b = base + 8`). -/
theorem readA16_writeWindow16_sub (rf : RegFile) (base b : Nat) (e : Exec) (f : Nat → Word)
    (m k : Nat) (hm0 : base ≤ b) (hm1 : b + 8 ≤ base + 16) (hm : m < 8) (hk : k < 16)
    (ha : e.elementActive ((b - base + m) * 8 + k / 2) = true) :
    readA16 (writeWindow rf ⟨base, 16⟩ e f) b m k =
      bf16Half (f ((b - base + m) * 8 + k / 2)) k := by
  have hk8 : k / 2 < 8 := by omega
  have hb' : b - base + m < 16 := by omega
  have hdiv : ((b - base + m) * 8 + k / 2) / 8 = b - base + m := by
    rw [Nat.add_comm, Nat.mul_comm (b - base + m) 8]
    rw [Nat.add_mul_div_left (k / 2) (b - base + m) (y := 8) (by decide : 0 < 8),
      Nat.div_eq_of_lt hk8]
    omega
  have hmod : ((b - base + m) * 8 + k / 2) % 8 = k / 2 := by
    rw [Nat.add_comm, Nat.mul_comm (b - base + m) 8]
    rw [Nat.add_mul_mod_self_left (k / 2) 8 (b - base + m), Nat.mod_eq_of_lt hk8]
  have hi : (b - base + m) * 8 + k / 2 < (⟨base, 16⟩ : TlaWindow).lanes := by
    show (b - base + m) * 8 + k / 2 < 128
    omega
  have hidx := TlaWindow.index_lane (⟨base, 16⟩ : TlaWindow) ((b - base + m) * 8 + k / 2) hi
  have hb : base + (b - base) = b := Nat.add_sub_of_le hm0
  have hb'eq : base + (b - base + m) = b + m := by
    rw [← Nat.add_assoc, hb]
  have hreg : (⟨base, 16⟩ : TlaWindow).laneReg ((b - base + m) * 8 + k / 2) = b + m := by
    unfold TlaWindow.laneReg
    rw [hdiv]
    exact hb'eq
  have helm : (⟨base, 16⟩ : TlaWindow).laneElem ((b - base + m) * 8 + k / 2) = k / 2 := by
    unfold TlaWindow.laneElem; rw [hmod]
  rw [hreg, helm] at hidx
  unfold readA16 writeWindow
  simp [hidx, ha]

/-- An 8-register load covers a full physical B tile. -/
theorem readB16_writeWindow8 (rf : RegFile) (base : Nat) (e : Exec) (f : Nat → Word)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : e.elementActive (n * 8 + k / 2) = true) :
    readB16 (writeWindow rf ⟨base, 8⟩ e f) base k n =
      bf16Half (f (n * 8 + k / 2)) k := by
  have hk8 : k / 2 < 8 := by omega
  have hdiv : (n * 8 + k / 2) / 8 = n := by
    rw [Nat.add_comm, Nat.mul_comm n 8]
    rw [Nat.add_mul_div_left (k / 2) n (y := 8) (by decide : 0 < 8), Nat.div_eq_of_lt hk8]
    omega
  have hmod : (n * 8 + k / 2) % 8 = k / 2 := by
    rw [Nat.add_comm, Nat.mul_comm n 8]
    rw [Nat.add_mul_mod_self_left (k / 2) 8 n, Nat.mod_eq_of_lt hk8]
  have hi : n * 8 + k / 2 < (⟨base, 8⟩ : TlaWindow).lanes := by
    show n * 8 + k / 2 < 64
    omega
  have hidx := TlaWindow.index_lane (⟨base, 8⟩ : TlaWindow) (n * 8 + k / 2) hi
  have hreg : (⟨base, 8⟩ : TlaWindow).laneReg (n * 8 + k / 2) = base + n := by
    unfold TlaWindow.laneReg; rw [hdiv]
  have helm : (⟨base, 8⟩ : TlaWindow).laneElem (n * 8 + k / 2) = k / 2 := by
    unfold TlaWindow.laneElem; rw [hmod]
  rw [hreg, helm] at hidx
  unfold readB16 writeWindow
  simp [hidx, ha]

/-- The prologue Q/K load at PC 161 (`r234:16`). -/
def load161 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16.a64", ⟨128, 0, true⟩, "r234:16", "[r26:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad161 :
    (fmhaParsedAt 125).bind parseTlaBlock2dPlain = some load161 := by decide

/-- The prologue Q/K load at PC 168 (`r218:16`). -/
def load168 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16.a64", ⟨128, 0, true⟩, "r218:16", "[r26:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad168 :
    (fmhaParsedAt 132).bind parseTlaBlock2dPlain = some load168 := by decide

/-- The prologue Q/K load at PC 175 (`r202:16`). -/
def load175 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16.a64", ⟨128, 0, true⟩, "r202:16", "[r26:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad175 :
    (fmhaParsedAt 139).bind parseTlaBlock2dPlain = some load175 := by decide

theorem load175_feeds_A202 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨202, 16⟩ load175 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load175.addr = some a)
    (m k : Nat) (hm : m < 8) (hk : k < 16)
    (ha : load175.exec.elementActive (m * 8 + k / 2) = true) :
    readA16 p.1.regs 202 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) (m * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  simpa using readA16_writeWindow16_sub st.regs 202 202 load175.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m k (by decide) (by decide) hm hk (by simpa using ha)

theorem load175_feeds_A210 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨202, 16⟩ load175 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load175.addr = some a)
    (m k : Nat) (hm : m < 8) (hk : k < 16)
    (ha : load175.exec.elementActive ((8 + m) * 8 + k / 2) = true) :
    readA16 p.1.regs 210 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) ((8 + m) * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  simpa using readA16_writeWindow16_sub st.regs 202 210 load175.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m k (by decide) (by decide) hm hk (by simpa using ha)

theorem load168_feeds_A218 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨218, 16⟩ load168 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load168.addr = some a)
    (m k : Nat) (hm : m < 8) (hk : k < 16)
    (ha : load168.exec.elementActive (m * 8 + k / 2) = true) :
    readA16 p.1.regs 218 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) (m * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  simpa using readA16_writeWindow16_sub st.regs 218 218 load168.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m k (by decide) (by decide) hm hk (by simpa using ha)

theorem load168_feeds_A226 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨218, 16⟩ load168 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load168.addr = some a)
    (m k : Nat) (hm : m < 8) (hk : k < 16)
    (ha : load168.exec.elementActive ((8 + m) * 8 + k / 2) = true) :
    readA16 p.1.regs 226 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) ((8 + m) * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  simpa using readA16_writeWindow16_sub st.regs 218 226 load168.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m k (by decide) (by decide) hm hk (by simpa using ha)

theorem load161_feeds_A234 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨234, 16⟩ load161 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load161.addr = some a)
    (m k : Nat) (hm : m < 8) (hk : k < 16)
    (ha : load161.exec.elementActive (m * 8 + k / 2) = true) :
    readA16 p.1.regs 234 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) (m * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  simpa using readA16_writeWindow16_sub st.regs 234 234 load161.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m k (by decide) (by decide) hm hk (by simpa using ha)

theorem load161_feeds_A242 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨234, 16⟩ load161 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load161.addr = some a)
    (m k : Nat) (hm : m < 8) (hk : k < 16)
    (ha : load161.exec.elementActive ((8 + m) * 8 + k / 2) = true) :
    readA16 p.1.regs 242 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) ((8 + m) * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  simpa using readA16_writeWindow16_sub st.regs 234 242 load161.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m k (by decide) (by decide) hm hk (by simpa using ha)

/-- The QK K load at PC 1034 (`r10:8`). -/
def load1034 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d32t.a64", ⟨64, 0, true⟩, "r10:8", "[r19:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1034 :
    (fmhaParsedAt 1034).bind parseTlaBlock2dPlain = some load1034 := by decide

/-- The QK K load at PC 1065 (`r30:8`). -/
def load1065 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d32t.a64", ⟨64, 0, true⟩, "r30:8", "[r20:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1065 :
    (fmhaParsedAt 1065).bind parseTlaBlock2dPlain = some load1065 := by decide

/-- The QK K load at PC 1078 (`r22:8`). -/
def load1078 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d32t.a64", ⟨64, 0, true⟩, "r22:8", "[r21:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1078 :
    (fmhaParsedAt 1078).bind parseTlaBlock2dPlain = some load1078 := by decide

theorem load1034_feeds_B10 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨10, 8⟩ load1034 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1034.addr = some a)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : load1034.exec.elementActive (n * 8 + k / 2) = true) :
    readB16 p.1.regs 10 k n =
      bf16Half (mem.loadTile (a.effAddr st bti) (n * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readB16_writeWindow8 st.regs 10 load1034.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) k n hn hk ha

theorem load1065_feeds_B30 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨30, 8⟩ load1065 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1065.addr = some a)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : load1065.exec.elementActive (n * 8 + k / 2) = true) :
    readB16 p.1.regs 30 k n =
      bf16Half (mem.loadTile (a.effAddr st bti) (n * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readB16_writeWindow8 st.regs 30 load1065.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) k n hn hk ha

theorem load1078_feeds_B22 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨22, 8⟩ load1078 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1078.addr = some a)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : load1078.exec.elementActive (n * 8 + k / 2) = true) :
    readB16 p.1.regs 22 k n =
      bf16Half (mem.loadTile (a.effAddr st bti) (n * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readB16_writeWindow8 st.regs 22 load1078.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) k n hn hk ha

/-- The Q-side A load at PC 1004 (`r10:4`). -/
def load1004 : TlaBlock2d :=
  ⟨"(W) load.ugm.d32x64t.a32", ⟨32, 0, true⟩, "r10:4", "ss[a0.2][r2:1-0x10000]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1004 :
    (fmhaParsedAt 1004).bind parseTlaBlock2dInstr = some load1004 := by
  decide

theorem load1004_active (m k : Nat) (hm : m < 4) (hk : k < 16) :
    load1004.exec.elementActive (m * 8 + k / 2) = true := by
  unfold load1004 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

/-- The Q-side A load at PC 992 (`r14:4`). -/
def load992 : TlaBlock2d :=
  ⟨"(W) load.ugm.d32x64t.a32", ⟨32, 0, true⟩, "r14:4", "ss[a0.2][r2:1-0xFF00]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad992 :
    (fmhaParsedAt 992).bind parseTlaBlock2dInstr = some load992 := by decide

/-- The Q-side A load at PC 1010 (`r22:4`). -/
def load1010 : TlaBlock2d :=
  ⟨"(W) load.ugm.d32x64t.a32", ⟨32, 0, true⟩, "r22:4", "ss[a0.2][r2:1-0xFD00]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1010 :
    (fmhaParsedAt 1010).bind parseTlaBlock2dInstr = some load1010 := by decide

/-- The Q-side A load at PC 1023 (`r18:4`). -/
def load1023 : TlaBlock2d :=
  ⟨"(W) load.ugm.d32x64t.a32", ⟨32, 0, true⟩, "r18:4", "ss[a0.2][r2:1-0xFB00]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1023 :
    (fmhaParsedAt 1023).bind parseTlaBlock2dInstr = some load1023 := by decide

/-- PC 992 fills rows 4..7 of the `r10` A tile. -/
theorem load992_feeds_A10 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨14, 4⟩ load992 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load992.addr = some a)
    (m k : Nat) (hm0 : 4 ≤ m) (hm : m < 8) (hk : k < 16)
    (ha : load992.exec.elementActive ((m - 4) * 8 + k / 2) = true) :
    readA16 p.1.regs 10 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) ((m - 4) * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readA16_writeWindow_sub st.regs 10 14 load992.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m (m - 4) k (by decide)
    (by omega) (by omega) hk (by simpa using ha)

/-- PC 1010 fills rows 4..7 of the `r18` A tile. -/
theorem load1010_feeds_A18 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨22, 4⟩ load1010 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1010.addr = some a)
    (m k : Nat) (hm0 : 4 ≤ m) (hm : m < 8) (hk : k < 16)
    (ha : load1010.exec.elementActive ((m - 4) * 8 + k / 2) = true) :
    readA16 p.1.regs 18 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) ((m - 4) * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readA16_writeWindow_sub st.regs 18 22 load1010.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m (m - 4) k (by decide)
    (by omega) (by omega) hk (by simpa using ha)

/-- PC 1023 fills rows 0..3 of the `r18` A tile. -/
theorem load1023_feeds_A18 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨18, 4⟩ load1023 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1023.addr = some a)
    (m k : Nat) (hm : m < 4) (hk : k < 16)
    (ha : load1023.exec.elementActive (m * 8 + k / 2) = true) :
    readA16 p.1.regs 18 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) (m * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readA16_writeWindow st.regs 18 load1023.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m k hm hk ha

/-- PC 1004 fills four physical A rows starting at `r10`. -/
theorem load1004_feeds_physA (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨10, 4⟩ load1004 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1004.addr = some a)
    (m k : Nat) (hm : m < 4) (hk : k < 16)
    (ha : load1004.exec.elementActive (m * 8 + k / 2) = true) :
    readA16 p.1.regs 10 m k =
      bf16Half (mem.loadTile (a.effAddr st bti) (m * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readA16_writeWindow st.regs 10 load1004.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) m k hm hk ha

/-- The V load at PC 1401 (`r46:16`). -/
def load1401 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16v.a64", ⟨128, 0, true⟩, "r46:16", "[r10:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1401 :
    (fmhaParsedAt 1401).bind parseTlaBlock2dPlain = some load1401 := by
  decide

/-- The V load at PC 1402 (`r30:16`). -/
def load1402 : TlaBlock2d :=
  ⟨"load_block2d.ugm.d16v.a64", ⟨128, 0, true⟩, "r30:16", "[r11:1]"⟩

set_option maxRecDepth 1000000 in
theorem parseLoad1402 :
    (fmhaParsedAt 1402).bind parseTlaBlock2dPlain = some load1402 := by
  decide

theorem load1401_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1401.exec.elementActive (n * 8 + k / 2) = true := by
  unfold load1401 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1402_active (n k : Nat) (hn : n < 8) (hk : k < 16) :
    load1402.exec.elementActive (n * 8 + k / 2) = true := by
  unfold load1402 Exec.elementActive Exec.laneForElement Exec.laneActive
  simp
  omega

theorem load1402_feeds_B30 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨30, 16⟩ load1402 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1402.addr = some a)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : load1402.exec.elementActive (n * 8 + k / 2) = true) :
    readB16 p.1.regs 30 k n =
      bf16Half (mem.loadTile (a.effAddr st bti) (n * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readB16_writeWindow st.regs 30 load1402.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) k n hn hk ha

theorem load1402_feeds_B38 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨30, 16⟩ load1402 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1402.addr = some a)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : load1402.exec.elementActive ((8 + n) * 8 + k / 2) = true) :
    readB16 p.1.regs 38 k n =
      bf16Half (mem.loadTile (a.effAddr st bti) ((8 + n) * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readB16_writeWindow_sub st.regs 30 38 load1402.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) k n (by decide) (by decide) hn hk ha

theorem load1401_feeds_B46 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨46, 16⟩ load1401 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1401.addr = some a)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : load1401.exec.elementActive (n * 8 + k / 2) = true) :
    readB16 p.1.regs 46 k n =
      bf16Half (mem.loadTile (a.effAddr st bti) (n * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readB16_writeWindow st.regs 46 load1401.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) k n hn hk ha

theorem load1401_feeds_B54 (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨46, 16⟩ load1401 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1401.addr = some a)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : load1401.exec.elementActive ((8 + n) * 8 + k / 2) = true) :
    readB16 p.1.regs 54 k n =
      bf16Half (mem.loadTile (a.effAddr st bti) ((8 + n) * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readB16_writeWindow_sub st.regs 46 54 load1401.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) k n (by decide) (by decide) hn hk ha

/-- PC 1543 fills eight physical B columns starting at `r46`. -/
theorem load1543_feeds_physB (st : TlaState) (mem : TlaMem) (bti : Nat → Word)
    (p : TlaState × TlaMem) (h : tlaBlock2dLoadW? st mem bti ⟨46, 16⟩ load1543 = some p)
    (a : TlaAddr) (hp : parseTlaAddr load1543.addr = some a)
    (k n : Nat) (hn : n < 8) (hk : k < 16)
    (ha : load1543.exec.elementActive (n * 8 + k / 2) = true) :
    readB16 p.1.regs 46 k n =
      bf16Half (mem.loadTile (a.effAddr st bti) (n * 8 + k / 2)) k := by
  unfold tlaBlock2dLoadW? at h
  rw [hp] at h
  simp only at h
  cases h
  exact readB16_writeWindow st.regs 46 load1543.exec
    (fun l => mem.loadTile (a.effAddr st bti) l) k n hn hk ha

end IntelGpu
