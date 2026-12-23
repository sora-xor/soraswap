/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorTrace
import SoraSwap.CodeOperatorGuards
import SoraSwap.CodeOperatorPlan

/-! Execute the checked program on independent host replies, then parse
the execution log and returned registers into a staged proposal. -/
namespace SoraSwap.CodeOperatorRuntime
open CodeOperatorMachine (invoke)
open CodeOperatorSelect (Frame select)
open CodeOperatorSpec (spec)
open CodeOperatorDecode (parse decoded)
open CodeOperatorExecution (resolve dry)
open CodePolicy (Loaded)

variable {n : Nat} {x : Loaded}

def inspect (file : CodeImage.File) (f : Frame n) :=
  invoke (CodeOperatorBlocks.load file) f.method (CodeOperatorGuards.reply f)

def preview (file : CodeImage.File) (f : Frame n) :=
  ((inspect file f).bind parse).bind (resolve f)

theorem actual (ok : CodeOperatorImage.Checked x) (f : Frame n) :
    inspect x.file f = some (spec (select f)) := by
  have result := CodeOperatorTrace.image ok (select f)
  unfold CodeOperatorMachine.interpret CodeOperatorMachine.execute at result
  rw [CodeOperatorSelect.entry] at result
  exact (CodeOperatorReplay.replay result).2 (CodeOperatorGuards.answers f)

theorem planned (ok : CodeOperatorImage.Checked x) (f : Frame n) :
    preview x.file f = dry f := by
  rw [preview,actual ok,Option.bind_some,decoded,dry]

end SoraSwap.CodeOperatorRuntime
