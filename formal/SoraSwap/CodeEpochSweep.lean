/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochLoops

/-! Symbolic traces of one pass of the price search in `advance_clearing`,
for each way in which a price can compare with the best one. -/
namespace SoraSwap.CodeEpochSweep
open CodeEpochMachine CodeEpochExec
open CodeEpochBlocks (known)
open CodeEpochLoops (scalar)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- The call has evaluated two prices, the grid has ended, or a second price
would read too many rows. Otherwise the volume is larger, equal with a
smaller, the same or a larger imbalance, or smaller. -/
inductive Price where
  | full | past | large | better | nearer | tie | wider | worse
  deriving DecidableEq, Repr

def Price.stops : Price → Bool
  | .full | .past | .large => true
  | _ => false

def volume := Cell.part 1117 2
def gap := Cell.out 1127

def budget := Event.test 1092 0x1010c (.parameter 18) (.lit 21)
def above := Event.test 1102 0x1010e (.parameter 19) (scalar 44)
def second := Event.test 1199 0x1010e (.parameter 18) (.lit 6)
def crowded := Event.test 1214 0x1010e
  (.binary 0x10107 (.binary 0x10105 (.parameter 18) (.lit 2)) (.parameter 11)) (.lit 55)
def higher := Event.test 1132 0x1014e volume (.parameter 13)
def equal := Event.test 1219 0x1014a volume (.parameter 13)
def closer := Event.test 1227 0x1014c gap (.parameter 15)
def again := Event.test 1232 0x1014a volume (.parameter 13)
def level := Event.test 1256 0x1014a gap (.parameter 15)

def priceHost (r : Price) (follow : Bool) : Host
  | .lookup _ => some true
  | .test 1092 .. => some (r != .full)
  | .test 1102 .. => some (r == .past)
  | .test 1199 .. => some (follow || r == .large)
  | .test 1214 .. => some (r == .large)
  | .test 1132 .. => some (r == .better)
  | .test 1219 .. => some (r == .nearer || r == .tie || r == .wider)
  | .test 1227 .. => some (r == .nearer)
  | .test 1232 .. => some (r == .tie || r == .wider)
  | .test 1256 .. => some (r == .tie)
  | _ => none

/-- The seven sweep fields, written once at the end of the call. -/
def progress : List Event :=
  [.write (.lit 43) (.encoded 1 (.parameter 19)),.write (.lit 48) (.encoded 1 (.parameter 16)),
   .write (.lit 49) (.encoded 1 (.parameter 17)),.write (.lit 50) (.encoded 27 (.parameter 13)),
   .write (.lit 51) (.encoded 27 (.parameter 15)),.write (.lit 52) (.encoded 27 (.parameter 14)),
   .write (.lit 53) (.encoded 27 (.parameter 12))]

def priceLog (r : Price) (follow : Bool) : List Event :=
  let start := [budget,.lookup (.lit 44),above]
  let read := start ++ [second] ++ (if follow then [crowded] else []) ++
    [.call 1117 .totals [.parameter 19,.parameter 9,.parameter 10],
      .call 1127 .distance [.part 1117 0,.part 1117 1],higher]
  let next := [Event.lookup (.lit 54)]
  match r with
  | .full => budget :: progress
  | .past => start ++ progress
  | .large => start ++ [second,crowded] ++ progress
  | .better => read ++ next
  | .nearer => read ++ [equal,closer] ++ next
  | .tie | .wider => read ++ [equal,closer,again,level] ++ next
  | .worse => read ++ [equal,again] ++ next

def priceStop (r : Price) : Stop :=
  if r.stops then .returned [.raw 0] else
  let best := if r = .better ∨ r = .nearer then
      [.part 1117 1,volume,.part 1117 0,gap,.parameter 19,.parameter 19]
    else [.parameter 12,.parameter 13,.parameter 14,.parameter 15,.parameter 16,
      .parameter (if r = .tie then 19 else 17)]
  .header 1090 ([.parameter 8,.parameter 9,.parameter 10,.parameter 11] ++ best ++
    [.binary 0x10105 (.parameter 18) (.lit 2),.binary 0x10105 (.parameter 19) (scalar 54)])

theorem priceTrace (r : Price) (follow : Bool) :
    trace known .closing (priceHost r follow) 700 (priceLoop.state 1090) =
      some (priceStop r,priceLog r follow) := by
  cases r <;> cases follow <;> decide +kernel

end SoraSwap.CodeEpochSweep
