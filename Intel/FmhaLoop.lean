-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaFmhaSchedule
public import Intel.FmhaCfg

@[expose] public section

/-!
# The FMHA KV-tile loop

The prefill control flow has one back edge: the jump at PC 1684,
`(W) jmpi _0_035`, targets the label at PC 959. The loop body `959..1684`
contains the QK^T atoms, the exponential block and the PV atoms.
-/

namespace IntelGpu

/-- The program counter of a label, if present. -/
def fmhaLabelPc (n : String) : Option Nat :=
  (fmhaPrefillPc.find? (fun p => match p.2 with
    | .label m => m = n
    | _ => false)).map Prod.fst

set_option maxRecDepth 1000000 in
theorem fmhaLoop_label_035 : fmhaLabelPc "_0_035" = some 959 := by decide

set_option maxRecDepth 1000000 in
/-- PC 1684 is the unconditional back edge. -/
theorem fmhaLoop_backedge :
    (fmhaParsedAt 1684).bind parseTlaJmpInstr =
      some ⟨"(W) jmpi", "_0_035"⟩ := by decide

set_option maxRecDepth 1000000 in
theorem fmhaLoop_label_034 : fmhaLabelPc "_0_034" = some 1685 := by decide

set_option maxRecDepth 1000000 in
/-- PC 1680 is the conditional exit jump. -/
theorem fmhaLoop_exit :
    (fmhaParsedAt 1680).bind parseTlaJmpInstr =
      some ⟨"(W&~f3.0) jmpi", "_0_034"⟩ := by decide

set_option maxRecDepth 1000000 in
theorem fmhaLoop_body_length :
    (fmhaPrefillPc.filter (fun p => 959 ≤ p.1 ∧ p.1 ≤ 1684)).length = 726 := by
  decide

set_option maxRecDepth 1000000 in
theorem fmhaLoop_qk_inside :
    qkDpasPcs.all (fun pc => 959 ≤ pc && pc ≤ 1684) = true := by decide

set_option maxRecDepth 1000000 in
theorem fmhaLoop_pv_inside :
    pvDpasPcs.all (fun pc => 959 ≤ pc && pc ≤ 1684) = true := by decide

set_option maxRecDepth 1000000 in
theorem fmhaLoop_exp_inside :
    expPcs.all (fun pc => 959 ≤ pc && pc ≤ 1684) = true := by decide

end IntelGpu
