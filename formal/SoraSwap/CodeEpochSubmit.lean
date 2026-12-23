/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochOrder

/-! Entry to return of submit_order, including both choices of asset
and the two index allocation paths. All tests use the original arguments
or the exact storage cells shown in the log. -/
namespace SoraSwap.CodeEpochSubmit
open CodeEpochMachine CodeEpochOrder
open CodeEpochBlocks (known load)
open CodeC10Policy (Loaded)

def replies (bid reuse fresh : Bool) : Host
  | .test 5033 .. | .test 5195 .. => some bid
  | .test 5235 .. => some reuse
  | .lookup (.key 8 _) => some (!fresh)
  | v => present v

def checks (bid : Bool) : List Event :=
  [.call 5025 .active [],.call 5030 .running [],.test 5033 0x1010a .side (.lit 2)] ++
  (if bid then [] else [.test 5553 0x1010a .side (.lit 21)]) ++
  [.test 5045 0x1014e .qty (.lit 34),.test 5055 0x1010e .limit (.lit 6),.lookup (.lit 58),
   .test 5071 0x1010f .limit (scalar 58),.lookup (.lit 44),
   .test 5564 0x1010d .limit (scalar 44),.lookup (.lit 58),.lookup (.lit 54),
   .test 5107 0x1010a (.binary 0x10109 (.binary 0x10106 .limit (scalar 58)) (scalar 54)) (.lit 6),
   .lookup (key 8)]

def funding (bid : Bool) : Event :=
  .call 5220 .move [.authority,scalar 28,scalar (assetIndex bid),.qty]

def deposit (bid : Bool) : List Event :=
  [.lookup (.lit 25),.lookup (.lit 59),.test 5148 0x1010c (scalar 25) (scalar 59),
   .lookup (.lit 57),.test 5169 0x1010f .height (scalar 57),.lookup (.lit 19),
   .test 5185 0x1010c .height (scalar 19),.test 5195 0x1010a .side (.lit 2),
   .lookup (.lit (assetIndex bid)),.lookup (.lit 28),funding bid]

def free := Cell.key 24 (.encoded 1 (minus (scalar 22)))
def slot (reuse : Bool) := if reuse then Cell.field free else scalar 45
def allocate (reuse : Bool) : List Event :=
  [.lookup (.lit 45),.lookup (.lit 22),.test 5235 0x1010e (scalar 22) (.lit 6)] ++
  if reuse then
    [.lookup (.lit 22),.write (.lit 22) (.encoded 1 (minus (scalar 22))),.lookup free]
  else [.write (.lit 45) (.encoded 1 (plus (scalar 45)))]

def record (reuse : Bool) : List Event :=
  [.write (.key 73 (.encoded 1 (slot reuse))) (.encoded 7 .id),
   .write (key 23) (.encoded 1 (slot reuse)),.write (key 8) (.encoded 11 .authority),
   .lookup (.lit 46),.write (key 9) (.encoded 1 (scalar 46)),
   .write (key 20) (.encoded 1 .side),.write (key 64) (.encoded 27 .qty),
   .write (key 60) (.encoded 1 .limit),.write (key 18) (.encoded 1 (.lit 2)),
   .write (key 65) (.encoded 27 (.lit 34)),.write (key 66) (.encoded 27 (.lit 34)),
   .write (key 32) (.encoded 27 (.lit 34)),.write (key 26) (.encoded 27 (.lit 34)),
   .lookup (.lit 25),.write (.lit 25) (.encoded 1 (plus (scalar 25)))]

def submitted (bid reuse : Bool) : Result :=
  doneWith (.raw 0) (checks bid ++ deposit bid ++ allocate reuse ++ record reuse)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

theorem calls (bid reuse : Bool) :
    invoke known (.root .submit) (replies bid reuse true) = some (submitted bid reuse) := by
  cases bid <;> cases reuse <;> decide +kernel

theorem existsCheck (bid : Bool) :
    invoke known (.root .submit) (replies bid false false) = some (stopWith 23 (checks bid)) := by
  cases bid <;> decide +kernel

variable {x : Loaded} {h : Host}

theorem replay (ok : CodeEpochImage.Checked x) (bid reuse : Bool)
    (answers : Agrees h (replies bid reuse true) (submitted bid reuse)) :
    invoke (load x.file) (.root .submit) h = some (submitted bid reuse) :=
  actual ok (calls bid reuse) answers

theorem duplicate (ok : CodeEpochImage.Checked x) (bid : Bool)
    (answers : Agrees h (replies bid false false) (stopWith 23 (checks bid))) :
    invoke (load x.file) (.root .submit) h = some (stopWith 23 (checks bid)) :=
  actual ok (existsCheck bid) answers

end SoraSwap.CodeEpochSubmit
