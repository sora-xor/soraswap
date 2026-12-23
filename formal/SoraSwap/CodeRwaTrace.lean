/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaSpec

/-! Kernel reduction of the compiled branches. No native oracle. -/
namespace SoraSwap.CodeRwaTrace
open CodeRwaBlocks CodeRwaMachine CodeRwaSpec
open CodePolicy (Loaded)

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem exact_run (p : Path) : execute known p = some (spec p) := by
  cases p with
  | issue r => cases r <;> decide +kernel
  | report r => cases r <;> decide +kernel
  | window r => cases r <;> decide +kernel
  | request r => cases r <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> decide +kernel
  | settle r => cases r <;> decide +kernel
  | cancel r => cases r <;> decide +kernel

variable {x : Loaded}

theorem image (ok : CodeRwaImage.Checked x) (p : Path) :
    interpret x.file p = some (spec p) := by
  rw [interpret,ok.code,exact_run]

theorem instructions (ok : CodeRwaImage.Checked x) {pc w : Nat}
    (hit : known.fetch pc = some w) :
    pc < (CodeImage.text x.file).size ∧ CodeFlow.fetch (CodeImage.text x.file) pc = w := by
  rw [← ok.code] at hit
  obtain ⟨bound,eq⟩ := fetched x.file pc w hit
  exact ⟨Nat.lt_of_lt_of_le bound ok.bound,eq⟩

end SoraSwap.CodeRwaTrace
