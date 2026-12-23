/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochOrder

/-! Successful cancellation and two early aborts from the public entry.
The caller trace includes the owner comparison, every state write and
the exact argument passed on from the amount helper. -/
namespace SoraSwap.CodeEpochCancel
open CodeEpochMachine CodeEpochOrder
open CodeEpochBlocks (known load)
open CodeC10Policy (Loaded)

def holderTest := Event.test 290 0x5f .authority (.out 281)
def activeTest := Event.test 329 0x1010a (stored 18) (.lit 2)
def holderCheck : List Event :=
  [.call 281 .orderOwner [.id],.publish (.out 281),.publish .authority,holderTest]
def statusCheck := holderCheck ++ [.lookup (key 18),activeTest]

def replies (bid : Bool) : Host
  | .test 535 .. => some bid
  | v => present v

def refund (bid : Bool) : Event :=
  .call (if bid then 576 else 661) .move
    [scalar 28,.authority,scalar (assetIndex bid),.out 416]

def cancelled (bid : Bool) : Result := doneWith (.raw 0) (statusCheck ++
  [.call 342 .orderEpoch [.id],.call 349 .status [.out 342],
   .test 353 0x1010a (.out 349) (.lit 2),.lookup (.lit 19),
   .test 374 0x1010c .height (scalar 19),.lookup (key 20),.call 416 .amount [.id],
   .write (key 18) (.encoded 1 (.lit 21)),.lookup (.lit 22),.lookup (key 23),
   .write (.key 24 (.encoded 1 (scalar 22))) (.encoded 1 (stored 23)),
   .lookup (.lit 22),.write (.lit 22) (.encoded 1 (plus (scalar 22))),
   .lookup (.lit 25),.write (.lit 25) (.encoded 1 (minus (scalar 25))),
   .test 535 0x1010a (stored 20) (.lit 2),
   .write (key (if bid then 26 else 32)) (.encoded 27 (.out 416)),
   .lookup (.lit 28),.lookup (.lit (assetIndex bid)),refund bid])

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

theorem calls (bid : Bool) :
    invoke known (.root .cancel) (replies bid) = some (cancelled bid) := by
  cases bid <;> decide +kernel

theorem wrongOwner :
    invoke known (.root .cancel) (fun _ => some false) = some (stopWith 25 holderCheck) := by
  decide +kernel

theorem inactive :
    invoke known (.root .cancel) (fun e => some (e != activeTest)) =
      some (stopWith 26 statusCheck) := by
  decide +kernel

variable {x : Loaded} {h : Host}

theorem rejected (ok : CodeEpochImage.Checked x) (denied : h holderTest = some false) :
    invoke (load x.file) (.root .cancel) h = some (stopWith 25 holderCheck) := by
  apply actual ok wrongOwner
  intro e hit asked
  simp [stopWith,holderCheck] at hit
  grind [CodeEpochReplay.query,holderTest]

theorem replay (ok : CodeEpochImage.Checked x) (bid : Bool)
    (answers : Agrees h (replies bid) (cancelled bid)) :
    invoke (load x.file) (.root .cancel) h = some (cancelled bid) :=
  actual ok (calls bid) answers

end SoraSwap.CodeEpochCancel
