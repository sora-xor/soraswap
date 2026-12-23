/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverReplay
import SoraSwap.CodeCoverSelect
import SoraSwap.CodeCoverTrace

/-! Re-execution with the requested entry PC and a host answering
branch queries. Neither the path nor a post-state is an input to inspect. -/
namespace SoraSwap.CodeCoverGuards
open CodeCoverMachine (invoke Result)
open CodeCoverQuestions (Answers Subject)
open CodeCoverSelect (select reply)
open CodePolicy (Loaded)

def inspect (file : CodeImage.File) (m : Subject) (f : Answers) : Option Result :=
  invoke (CodeCoverBlocks.load file) m.frame (reply m f)

theorem actual {x : Loaded} (ok : CodeCoverImage.Checked x) (m : Subject) {f : Answers}
    (fixed : f .fixed = true) :
    inspect x.file m f = some (CodeCoverSpec.spec (select m f)) := by
  obtain ⟨frame,agrees⟩ := CodeCoverSelect.answers m fixed
  have result := CodeCoverTrace.image ok (select m f)
  unfold CodeCoverMachine.interpret CodeCoverMachine.execute at result
  rw [frame] at result
  exact (CodeCoverReplay.replay result).2 agrees

end SoraSwap.CodeCoverGuards
