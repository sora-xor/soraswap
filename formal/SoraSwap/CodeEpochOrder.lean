/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochMove
import SoraSwap.CodeEpochImage

/-! Symbolic returns of order reads on an initialized order, and their
failure modes. Each helper log is local to one frame. -/
namespace SoraSwap.CodeEpochOrder
open CodeEpochMachine
open CodeEpochBlocks (known load)
open CodeC10Policy (Loaded)

def key (i : Nat) := Cell.key i (.encoded 7 .id)
def stored (i : Nat) := Cell.field (key i)
def scalar (i : Nat) := Cell.field (.lit i)
def assetIndex (bid : Bool) := if bid then 29 else 33
def plus (v : Cell) := Cell.binary 0x10105 v (.lit 2)
def minus (v : Cell) := Cell.binary 0x10106 v (.lit 2)
def doneWith (v : Cell) (log : List Event) : Result := ⟨.returned [v],log⟩
def stopWith (code : Nat) (log : List Event) : Result :=
  ⟨.aborted 3 code,log ++ [.publish (.lit 3)]⟩

def Agrees (h reference : Host) (r : Result) : Prop :=
  ∀ v ∈ r.log, CodeEpochReplay.query v → reference v = h v

theorem actual {x : Loaded} {f : Frame} {h reference : Host} {r : Result}
    (ok : CodeEpochImage.Checked x) (checked : invoke known f reference = some r)
    (answers : Agrees h reference r) :
    invoke (load x.file) f h = some r := by
  rw [ok.code]
  exact (CodeEpochReplay.replay checked).2 answers

def present : Host
  | .lookup .. | .test .. => some true
  | _ => none

def existsLog : Result := doneWith (.raw 0) [.lookup (key 8),.lookup (key 9)]
def ownerLog : Result := doneWith (stored 8) [.call 3117 .existsOrder [.id],.lookup (key 8)]
def amountLog : Result := doneWith (stored 64) [.lookup (key 64)]
def epochLog : Result := doneWith (stored 9) [.call 3054 .existsOrder [.id],.lookup (key 9)]
def currentLog : Result := doneWith (scalar 0)
  [.lookup (.lit 46),.test 2290 0x1010a .epoch (scalar 46),.lookup (.lit 0)]
def activeLog : Result := doneWith (.raw 0)
  [.lookup (.lit 0),.test 14 0x1010a (scalar 0) (.lit 2)]
def runningLog : Result := doneWith (.raw 0)
  [.lookup (.lit 5),.test 51 0x1010a (scalar 5) (.lit 6)]

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem existing : invoke known .existsOrder present = some existsLog := by decide +kernel
theorem holder : invoke known .orderOwner present = some ownerLog := by decide +kernel
theorem principal : invoke known .amount present = some amountLog := by decide +kernel
theorem epoch : invoke known .orderEpoch present = some epochLog := by decide +kernel
theorem current : invoke known .status present = some currentLog := by decide +kernel
theorem active : invoke known .active present = some activeLog := by decide +kernel
theorem running : invoke known .running present = some runningLog := by decide +kernel

theorem absentOwner :
    invoke known .existsOrder (fun _ => some false) = some (stopWith 24 [.lookup (key 8)]) := by
  decide +kernel

theorem absentEpoch :
    invoke known .existsOrder (fun v => some (v == .lookup (key 8))) =
      some (stopWith 24 [.lookup (key 8),.lookup (key 9)]) := by
  decide +kernel

theorem missingAmount :
    invoke known .amount (fun _ => some false) =
      some (doneWith (.lit 34) [.lookup (key 64)]) := by
  decide +kernel

end SoraSwap.CodeEpochOrder
