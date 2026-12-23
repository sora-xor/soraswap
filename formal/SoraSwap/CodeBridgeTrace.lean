/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeSpec

/-! Kernel reduction of the compiled branches. No native oracle. -/
namespace SoraSwap.CodeBridgeTrace
open CodeBridgeBlocks CodeBridgeMachine CodeBridgeSpec
open CodePolicy (Loaded)

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem exact_run (p : Path) : execute known p = some (spec p) := by
  cases p with
  | register r => cases r <;> decide +kernel
  | unauthorized => decide +kernel
  | denied b r =>
    cases r with
    | key | owner | paused => cases b <;> decide +kernel
    | disabled c => cases b <;> cases c <;> decide +kernel
  | lock b r =>
    cases r with
    | duplicate | zero => cases b <;> decide +kernel
    | self c d => cases b <;> cases c <;> cases d <;> decide +kernel
    | moved c d e => cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
    | burned c => cases b <;> cases c <;> decide +kernel
  | finalize b r =>
    cases r with
    | zero | used => cases b <;> decide +kernel
    | short c d e => cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
    | vault c d | released c d => cases b <;> cases c <;> cases d <;> decide +kernel
    | minted c => cases b <;> cases c <;> decide +kernel

variable {x : Loaded}

theorem image (ok : CodeBridgeImage.Checked x) (p : Path) :
    interpret x.file p = some (spec p) := by
  rw [interpret,ok.code,exact_run]

theorem instructions (ok : CodeBridgeImage.Checked x) {pc w : Nat}
    (hit : known.fetch pc = some w) :
    pc < (CodeImage.text x.file).size ∧ CodeFlow.fetch (CodeImage.text x.file) pc = w := by
  rw [← ok.code] at hit
  obtain ⟨bound,eq⟩ := fetched x.file pc w hit
  exact ⟨Nat.lt_of_lt_of_le bound ok.bound,eq⟩

end SoraSwap.CodeBridgeTrace
