-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.Bf16Fields

@[expose] public section

/-!
# FP32 field accessors (re-export)

The accessors live in `Intel.Bf16Fields`, which sits below
`FmhaHalfUpSpecial`; this module keeps the stage-353 import path working.
-/

namespace IntelGpu

end IntelGpu
