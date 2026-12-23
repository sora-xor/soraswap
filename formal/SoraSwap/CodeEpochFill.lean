/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochSettle

/-!
A crossing order occupying the first scanned slot has zero prior
capacity. Follow the two prefix fills and quote conversions through the
actual C10 subtraction, funding check, storage writes and two transfers.
The private arithmetic calls still use symbolic results.
-/
namespace SoraSwap.CodeEpochFill
open CodeEpochMachine CodeEpochOrder CodeEpochSettle
open CodeEpochBlocks (known load)
open CodeC10Policy (Loaded)

def indexKey := Cell.key 73 (.encoded 1 (.binary 0x10105 (.field (archiveKey 47)) (.lit 6)))
def indexLog : List Event :=
  [.lookup (archiveKey 47),.test 4586 0x1010c (.lit 6) (.lit 55),
   .lookup indexKey,.publish (.field indexKey),.publish .id,.test 4634 0x5f .id (.field indexKey)]

def sub (x y : Cell) := Cell.binary 0x10144 x y
def baseOut := sub (.out 4705) (.out 4676)
def quote := sub (.out 4724) (.out 4735)
def required (bid : Bool) := if bid then quote else baseOut
def refund (bid : Bool) := sub (.out 3961) (required bid)

def pricing (src : Source) (bid : Bool) : List Event :=
  let cost := value src 68
  let volumeAtTick := value src 69
  let supply := value src (if bid then 70 else 71)
  [.lookup (.lit 33),.call 4509 .assetScale [scalar 33],
   .lookup (.lit 29),.call 4523 .assetScale [scalar 29],
   .call 4536 .lot [cost,.out 4509,.out 4523],side 4541] ++ indexLog ++
  [.call 4653 .capacity [.id,stored 20,cost,.out 4509,.out 4536],
   .call 4667 .filled [zero,volumeAtTick,supply,.out 4509],.call 4676 .whole [.out 4667,.out 4536],
   .call 4696 .filled [.binary 0x10143 zero (.out 4653),volumeAtTick,supply,.out 4509],
   .call 4705 .whole [.out 4696,.out 4536],.call 4724 .price [.out 4705,cost,.out 4523],
   .call 4735 .price [.out 4676,cost,.out 4523],side 4747,
   .test (if bid then 4751 else 4918) 0x1014f (.out 3961) (required bid)]

def checkedCost (src : Source) (bid : Bool) :=
  beginLog src ++ [tick src,volume src] ++ cross src ++ pricing src bid

def filled (src : Source) (bid : Bool) :=
  doneWith (if bid then baseOut else quote) (checkedCost src bid ++
    finish bid baseOut (if bid then zero else quote)
      (if bid then zero else refund bid) (if bid then refund bid else zero))

def answers (src : Source) (bid funded : Bool) : Host
  | .test 4048 .. | .test 4476 .. | .test 4491 .. => some false
  | .test 4751 .. | .test 4918 .. => some funded
  | v => base src bid v

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem calls (src : Source) (bid : Bool) :
    invoke known (.root .settle) (answers src bid true) = some (filled src bid) := by
  cases src <;> cases bid <;> decide +kernel

theorem unfunded (src : Source) (bid : Bool) :
    invoke known (.root .settle) (answers src bid false) = some (stopWith 29 (checkedCost src bid)) := by
  cases src <;> cases bid <;> decide +kernel

theorem replay {x : Loaded} {h : Host} (ok : CodeEpochImage.Checked x)
    (src : Source) (bid : Bool) (agrees : Agrees h (answers src bid true) (filled src bid)) :
    invoke (load x.file) (.root .settle) h = some (filled src bid) :=
  actual ok (calls src bid) agrees

end SoraSwap.CodeEpochFill
