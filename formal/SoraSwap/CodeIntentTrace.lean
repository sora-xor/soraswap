/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentSpec

/-! Kernel reduction of the compiled branches. No native oracle. -/
namespace SoraSwap.CodeIntentTrace
open CodeIntentBlocks CodeIntentMachine CodeIntentSpec
open CodePolicy (Loaded)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

theorem exact_run (p : Path) : execute known p = some (spec p) := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

variable {x : Loaded}

theorem image (ok : CodeIntentImage.Checked x) (p : Path) :
    interpret x.file p = some (spec p) := by
  rw [interpret,ok.code,exact_run]

theorem instructions (ok : CodeIntentImage.Checked x) {pc w : Nat}
    (hit : known.fetch pc = some w) :
    pc < (CodeImage.text x.file).size ∧ CodeFlow.fetch (CodeImage.text x.file) pc = w := by
  rw [← ok.code] at hit
  obtain ⟨bound,eq⟩ := fetched x.file pc w hit
  exact ⟨Nat.lt_of_lt_of_le bound ok.bound,eq⟩

end SoraSwap.CodeIntentTrace
