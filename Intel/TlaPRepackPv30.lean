-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackPvAll
public import Intel.TlaFmhaWindow

@[expose] public section

/-!
# The loaded V window at `r30`

Eight of the 32 PV atoms use B base 30, which the repack itself writes (the
move based at 29 covers `r29` and `r30`). The subsequent V load at PC 1402
restores `r30..r45` from memory, and the value survives the 1403-1455 slice.
This module records both facts for the `pvMem` pattern (all lanes packed
BF16 1.0 = 128) and ties them to the eight B=30 atoms.
-/

namespace IntelGpu

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- The V loads at PCs 1401/1402 fill the `r30` window with BF16 1.0. -/
theorem pv_vload30_values :
    (List.range 16).all (fun k => (List.range 8).all (fun n =>
      readB16 (runFmha pvMachine pvLoadSlice).state.regs 30 k n == 128)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- The `r30` V values survive the 1403-1455 slice. -/
theorem pv_vload30_survives :
    (List.range 16).all (fun k => (List.range 8).all (fun n =>
      readB16 (runFmha (runFmha pvMachine pvLoadSlice) pvSlice).state.regs 30 k n == 128)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- All eight B=30 PV atoms read the loaded V window. -/
theorem pvDpas_B30_V :
    (pvDpas.filter (fun d => d.srcB = 30)).all (fun d =>
      (List.range 16).all (fun k => (List.range 8).all (fun n =>
        readB16 (runFmha (runFmha pvMachine pvLoadSlice) pvSlice).state.regs d.srcB k n == 128))) = true := by
  decide

end IntelGpu
