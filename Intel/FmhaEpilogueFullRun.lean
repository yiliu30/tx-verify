-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.FmhaEpilogueNormOps
public import Intel.FmhaEpilogueNormOrder

@[expose] public section

/-!
# The full epilogue normalization run

The 128-entry ALU execution list `fmhaNormMulOps` runs end to end from any
state. `fmhaNormAllRun` proves that after executing all 128 normalization
muls in PC order, every destination register holds `fp32Mul` of the original
source value and reciprocal, across all 16 lanes.

The support lemmas are a `writeTlaMasked` frame/value pair, the per-entry
step law, and an induction over an abstract entry list carrying a frame
condition. The table supplies destination uniqueness, the destination range
and read-before-write; the PC list supplies the strict order.
-/

namespace IntelGpu

theorem writeTlaMasked_neq (rf : RegFile) (g : Grf) (e : Exec) (f : Nat → Word)
    {r : Nat} (h : r ≠ g.num) : writeTlaMasked rf g e f r = rf r := by
  funext j
  simp [writeTlaMasked, h]

theorem writeTlaMasked_lane16 (rf : RegFile) (dst : Nat) (f : Nat → Word)
    {k : Nat} (hk : k < 16) :
    writeTlaMasked rf ⟨dst, 0, 0, 1, 1, 1⟩ ⟨16, 0, true⟩ f dst k = f k := by
  simp [writeTlaMasked, Exec.laneActive, hk]

theorem fmhaNormMulStep (st : TlaState) (e : FmhaNormMulEntry) (hsub : e.src1Sub = 0) :
    lseOpStep st (.alu (fmhaNormMulEntryAlu e)) =
      some { st with regs := (writeTlaMasked st.regs ⟨e.dstReg, 0, 0, 1, 1, 1⟩
        ⟨16, 0, true⟩ (fun i => fp32Mul (st.regs e.src1Reg i) (st.regs 4 e.src2Sub))) } := by
  simp [lseOpStep, fmhaNormMulEntryAlu, tlaAluFloatStateStep?_mul, fp32AluModel,
    readTlaSrcState, srcIndex, hsub]

theorem fmhaNormMulRunAux (st : TlaState) (es : List FmhaNormMulEntry)
    (hsub : ∀ e ∈ es, e.src1Sub = 0)
    (hnd : (es.map (fun e => e.dstReg)).Nodup)
    (h4 : ∀ e ∈ es, e.dstReg ≠ 4)
    (hrbw : ∀ e ∈ es, ∀ e' ∈ es, e'.dstReg = e.src1Reg → e.pc < e'.pc)
    (hsorted : es.Pairwise (fun a b => a.pc < b.pc)) :
    ∃ st', runLseOps st (es.map (fun e => LseOp.alu (fmhaNormMulEntryAlu e))) = some st' ∧
      (∀ e ∈ es, ∀ k < 16,
        st'.regs e.dstReg k = fp32Mul (st.regs e.src1Reg k) (st.regs 4 e.src2Sub)) ∧
      (∀ r, r ∉ es.map (fun e => e.dstReg) → ∀ j, st'.regs r j = st.regs r j) := by
  induction es generalizing st with
  | nil =>
      refine ⟨st, rfl, ?_, ?_⟩
      · intro e he; cases he
      · intro r _ j; rfl
  | cons e rest ih =>
      have he : e ∈ e :: rest := by simp
      have hsub_e : e.src1Sub = 0 := hsub e he
      obtain ⟨hhead, htail_sorted⟩ := List.pairwise_cons.mp hsorted
      obtain ⟨hnotin, hnd_tail⟩ := List.nodup_cons.mp hnd
      have hsub_tail : ∀ x ∈ rest, x.src1Sub = 0 :=
        fun x hx => hsub x (List.mem_cons_of_mem e hx)
      have h4_tail : ∀ x ∈ rest, x.dstReg ≠ 4 :=
        fun x hx => h4 x (List.mem_cons_of_mem e hx)
      have hrbw_tail : ∀ x ∈ rest, ∀ x' ∈ rest, x'.dstReg = x.src1Reg → x.pc < x'.pc :=
        fun x hx x' hx' => hrbw x (List.mem_cons_of_mem e hx) x' (List.mem_cons_of_mem e hx')
      let st1 : TlaState :=
        { st with regs := (writeTlaMasked st.regs ⟨e.dstReg, 0, 0, 1, 1, 1⟩
          ⟨16, 0, true⟩ (fun i => fp32Mul (st.regs e.src1Reg i) (st.regs 4 e.src2Sub))) }
      have hstep : lseOpStep st (.alu (fmhaNormMulEntryAlu e)) = some st1 :=
        fmhaNormMulStep st e hsub_e
      obtain ⟨st2, hrun2, hval2, hframe2⟩ :=
        ih st1 hsub_tail hnd_tail h4_tail hrbw_tail htail_sorted
      refine ⟨st2, ?_, ?_, ?_⟩
      · simp [runLseOps, hstep, hrun2]
      · intro x hx k hk
        rcases List.mem_cons.mp hx with hxeq | hx_rest
        · subst x
          have hfr := hframe2 e.dstReg hnotin k
          rw [hfr]
          simp [st1, writeTlaMasked_lane16, hk]
        · have hsrc_ne : x.src1Reg ≠ e.dstReg := by
            intro hxeq
            have hlt := hrbw x (List.mem_cons_of_mem e hx_rest) e he hxeq.symm
            have hgt := hhead x hx_rest
            omega
          have hfour : (4 : Nat) ≠ e.dstReg := fun h => h4 e he h.symm
          rw [hval2 x hx_rest k hk]
          simp [st1, writeTlaMasked_neq, hsrc_ne, hfour]
      · intro r hr j
        simp only [List.map_cons, List.mem_cons, not_or] at hr
        obtain ⟨hr1, hr2⟩ := hr
        rw [hframe2 r hr2 j]
        simp [st1, writeTlaMasked_neq, hr1]


theorem sortedNat_pairwise : ∀ l : List Nat, sortedNat l = true → l.Pairwise (· < ·)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, h => by
      have h' := h
      simp [sortedNat] at h'
      obtain ⟨hab, hrest⟩ := h'
      have hbr : (b :: rest).Pairwise (· < ·) := sortedNat_pairwise (b :: rest) hrest
      refine List.pairwise_cons.mpr ⟨?_, hbr⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hab
      · exact Nat.lt_trans hab ((List.pairwise_cons.mp hbr).1 x hx')

set_option maxRecDepth 1000000 in
theorem fmhaNormSrc1SubAll :
    fmhaNormMulEntriesAll.all (fun e => e.src1Sub = 0) = true := by
  decide

theorem fmhaNormAllRun (st : TlaState) :
    ∃ st', runLseOps st fmhaNormMulOps = some st' ∧
      ∀ e ∈ fmhaNormMulEntriesAll, ∀ k < 16,
        st'.regs e.dstReg k = fp32Mul (st.regs e.src1Reg k) (st.regs 4 e.src2Sub) := by
  have hsub : ∀ e ∈ fmhaNormMulEntriesAll, e.src1Sub = 0 := by
    intro e he
    exact of_decide_eq_true ((List.all_eq_true.mp fmhaNormSrc1SubAll) e he)
  have hnd : (fmhaNormMulEntriesAll.map (fun e => e.dstReg)).Nodup :=
    fmhaNormDstRegsAll_nodup
  have h4 : ∀ e ∈ fmhaNormMulEntriesAll, e.dstReg ≠ 4 := by
    intro e he hEq
    have hmem : e.dstReg ∈ fmhaNormDstRegsAll := List.mem_map.mpr ⟨e, he, rfl⟩
    have hall := ((List.all_eq_true.mp fmhaNormDstRegsAll_range) e.dstReg hmem)
    have hrange := of_decide_eq_true hall
    omega
  have hrbw : ∀ e ∈ fmhaNormMulEntriesAll, ∀ e' ∈ fmhaNormMulEntriesAll,
      e'.dstReg = e.src1Reg → e.pc < e'.pc := by
    intro e he e' he' hEq
    have hinner := ((List.all_eq_true.mp fmhaNorm_read_before_write) e he)
    have hinner2 := ((List.all_eq_true.mp hinner) e' he')
    by_cases hdst : e'.dstReg = e.src1Reg
    · simp [hdst] at hinner2
      exact hinner2
    · exact absurd hEq hdst
  have hsorted : fmhaNormMulEntriesAll.Pairwise (fun a b => a.pc < b.pc) := by
    have h := sortedNat_pairwise fmhaNormPcsAll fmhaNormPcsAll_sorted
    rwa [fmhaNormPcsAll, List.pairwise_map] at h
  obtain ⟨st', hrun, hval, -⟩ :=
    fmhaNormMulRunAux st fmhaNormMulEntriesAll hsub hnd h4 hrbw hsorted
  exact ⟨st', by simpa [fmhaNormMulOps] using hrun, hval⟩


end IntelGpu
