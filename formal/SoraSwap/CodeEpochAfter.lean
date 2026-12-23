/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochPrefix

/-!
Replay the continuation after finding the target, with a symbol for
the scanned capacity. Bind the order fields, private call arguments,
funding test, writes and both payout legs through the return or abort.
-/
namespace SoraSwap.CodeEpochAfter
open CodeEpochBlocks (Program known load)
open CodeEpochMachine
open CodeEpochOrder (Agrees stored doneWith stopWith)
open CodeEpochSettle (zero side finish)
open CodeEpochFill (baseOut quote required refund)
open CodeEpochScan (slots sp savedValues carried)
open CodeC10Policy (Loaded)

def context := [Cell.id,.out 3840,stored 20,.tick,.baseScale,.lot,.parameter 0,
  .out 3961,.matched,.quoteScale,.total] ++ savedValues

def start : State :=
  ⟨4639,fun i => if i = 31 then .ptr sp else .missing,
    fun i => if i = sp + 136 then carried else
      ((slots.zip context).lookup (i-sp)).getD .missing,832,[]⟩

def later := Cell.binary 0x10143 carried (.out 4653)

def measured (bid : Bool) : List Event :=
  [.call 4653 .capacity [.id,stored 20,.tick,.baseScale,.lot],
   .call 4667 .filled [carried,.matched,.total,.baseScale],
   .call 4676 .whole [.out 4667,.lot],
   .call 4696 .filled [later,.matched,.total,.baseScale],
   .call 4705 .whole [.out 4696,.lot],
   .call 4724 .price [.out 4705,.tick,.quoteScale],
   .call 4735 .price [.out 4676,.tick,.quoteScale],side 4747,
   .test (if bid then 4751 else 4918) 0x1014f (.out 3961) (required bid)]

def result (bid funded : Bool) :=
  if funded then doneWith (if bid then baseOut else quote) (measured bid ++
    finish bid baseOut (if bid then zero else quote)
      (if bid then zero else refund bid) (if bid then refund bid else zero))
  else stopWith 29 (measured bid)

def resume (body : Program) (h : Host) := run body (.root .settle) h 450 start

def replies (bid funded : Bool) : Host
  | .test 4747 .. | .test 4164 .. => some bid
  | .test 4751 .. | .test 4918 .. => some funded
  | .lookup .. => some true
  | _ => none

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem continuation (bid funded : Bool) :
    resume known (replies bid funded) = some (result bid funded) := by
  cases bid <;> cases funded <;> decide +kernel

theorem actual {x : Loaded} (ok : CodeEpochImage.Checked x) {h : Host}
    (bid funded : Bool) (same : Agrees h (replies bid funded) (result bid funded)) :
    resume (load x.file) h = some (result bid funded) := by
  rw [ok.code]
  exact (CodeEpochReplay.replay (continuation bid funded)).2 same

end SoraSwap.CodeEpochAfter
