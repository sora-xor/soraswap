/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginTrace
import SoraSwap.CodeMarginReplay
import SoraSwap.CodeMarginGuards
import SoraSwap.CodeMarginPlan

/-! Execute the checked program on independent host replies, then parse
the execution log and returned registers into a staged proposal. -/
namespace SoraSwap.CodeMarginRuntime
open CodeMarginMachine (invoke)
open CodeMarginSelect (Frame select)
open CodeMarginSpec (spec)
open CodeMarginDecode (parse decoded)
open CodeMarginExecution (resolve dry)
open CodePolicy (Loaded)

variable {n : Nat} {x : Loaded}

def inspect (file : CodeImage.File) (f : Frame n) :=
  invoke (CodeMarginBlocks.load file) f.method (CodeMarginGuards.reply f)

def preview (file : CodeImage.File) (f : Frame n) :=
  ((inspect file f).bind parse).bind (resolve f)

theorem actual (ok : CodeMarginImage.Checked x) (f : Frame n) :
    inspect x.file f = some (spec (select f)) := by
  have result := CodeMarginTrace.image ok (select f)
  unfold CodeMarginMachine.interpret CodeMarginMachine.execute at result
  rw [CodeMarginSelect.entry] at result
  exact (CodeMarginReplay.replay result).2 (CodeMarginGuards.answers f)

theorem planned (ok : CodeMarginImage.Checked x) (f : Frame n) :
    preview x.file f = dry f := by
  rw [preview,actual ok,Option.bind_some,decoded,dry]

end SoraSwap.CodeMarginRuntime
