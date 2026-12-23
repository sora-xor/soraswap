/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedMachine

/-! Every distinct result and host query sequence of the C10 executor.
Kernel reduction covers the two private helpers as well as all public paths. -/
namespace SoraSwap.CodeC10SeedTrace
open CodeC10SeedProgram (check known)
open CodeC10SeedMachine (execute interpret)
open CodeSeedMachine (Path)
open CodeSeedSpec (spec)

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem exact_run (p : Path) : execute known p = some (spec p) := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

theorem image {f : CodeImage.File} (ok : check f = true) (p : Path) :
    interpret f p = some (spec p) := by
  rw [interpret,(CodeC10SeedProgram.exact ok).2.2.2.2,exact_run]

end SoraSwap.CodeC10SeedTrace
