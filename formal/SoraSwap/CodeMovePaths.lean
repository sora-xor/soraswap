/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveTrace

/-!
Kernel reduction of the short programs for every combination of the
six external decisions, including inconsistent lookup answers.
-/
namespace SoraSwap.CodeMoveTrace
open CodeMoveMachine
open CodeMoveSpec (Kind Flags)

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem paths (k : Kind) (c : Flags) : path k c := by
  obtain ⟨p,d,a,v,f,x⟩ := c
  revert p d a v f x
  cases k <;> decide +kernel

theorem executed {file : CodeImage.File} {k : Kind} (image : CodeMoveImage.Verified file k)
    (c : Flags) : interpret file k c = some (trace k c) := by
  rw [interpret, image.code, image.failure]
  exact paths k c

end SoraSwap.CodeMoveTrace
