/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochExec

/-! Symbolic traces of `totals_at_tick`: up to its loop, and one pass for
each way in which a row can be read. The state of a pass has only the live
words of the loop, so one trace covers that pass for every row. -/
namespace SoraSwap.CodeEpochLoops
open CodeEpochMachine CodeEpochExec
open CodeEpochBlocks (known)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def scalar (i : Nat) := Cell.field (.lit i)

/-- The first row of the open epoch. -/
def firstKey := Cell.key 47 (.encoded 1 (scalar 46))

def opening (found : Bool) : Host
  | .lookup (.key 47 _) => some found
  | .lookup _ => some true
  | _ => none

theorem openingTrace (found : Bool) :
    trace known .totals (opening found) 700 (initial .totals) =
      some (if found then .header 5695 [.field firstKey,.lit 6,.parameter 0,.parameter 1,
          .out 5648,.lit 34,.lit 34] else .aborted 3 28,
        [.call 5648 .lot [.parameter 0,.parameter 1,.parameter 2],.lookup (.lit 46),
          .lookup firstKey] ++ if found then [] else [.publish (.lit 3)]) := by
  cases found <;> decide +kernel

/-! ## One row -/

def index := Cell.binary 0x10105 (.parameter 8) (.parameter 9)
def nameKey := Cell.key 73 (.encoded 1 index)
def named (i : Nat) := Cell.key i (.encoded 7 (.field nameKey))
def orZero (i : Nat) (found : Bool) := if found then Cell.field (named i) else .lit 6

inductive Row where
  | full | past | unnamed | closed | other | declined | ask | bid
  deriving DecidableEq, Repr

def more := Event.test 5697 0x1010c (.parameter 9) (.lit 55)
def beyond := Event.test 5714 0x1010f index (scalar 45)
def live (status : Bool) := Event.test 5781 0x1010a (orZero 18 status) (.lit 2)
def same (epoch : Bool) := Event.test 5907 0x1010a (orZero 9 epoch) (scalar 46)
def taken := Event.test 5796 0x1010b (.out 5792) (.lit 6)
def onBid := Event.test 5811 0x1010a (.out 5792) (.lit 2)
def least := Event.test 5944 0x1014d (.parameter 14) (.parameter 13)

/-- The answers which lead to each kind of row. -/
def rowHost (r : Row) (status epoch fewer : Bool) : Host
  | .lookup (.key 73 _) => some (r != .unnamed)
  | .lookup (.key 18 _) => some status
  | .lookup (.key 9 _) => some epoch
  | .lookup _ => some true
  | .test 5697 .. => some (r != .full)
  | .test 5714 .. => some (r == .past)
  | .test 5781 .. => some (r != .closed)
  | .test 5907 .. => some (r != .other)
  | .test 5796 .. => some (r != .declined)
  | .test 5811 .. => some (r == .bid)
  | .test 5944 .. => some fewer
  | _ => none

def rowLog (r : Row) (status epoch : Bool) : List Event :=
  let start := [more,.lookup (.lit 45),beyond]
  let read := start ++ [.lookup nameKey]
  let open_ := read ++ [.lookup (named 18),live status]
  let ours := open_ ++ [.lookup (named 9),.lookup (.lit 46),same epoch]
  let crossed := ours ++ [.call 5792 .crosses [.field nameKey,.parameter 10],taken]
  let added := crossed ++ [.call 5807 .capacity [.field nameKey,.out 5792,.parameter 10,
    .parameter 11,.parameter 12],onBid]
  match r with
  | .full => [more,least]
  | .past => start ++ [least]
  | .unnamed => read ++ [.publish (.lit 3)]
  | .closed => open_
  | .other => ours
  | .declined => crossed
  | .ask | .bid => added

def plus (sum : Cell) := Cell.binary 0x10143 sum (.out 5807)

def rowStop (r : Row) (fewer : Bool) : Stop :=
  let next (asks bids : Cell) := Stop.header 5695 [.parameter 8,.binary 0x10105 (.parameter 9) (.lit 2),
    .parameter 10,.parameter 11,.parameter 12,asks,bids]
  match r with
  | .full | .past => .returned [.parameter 14,.parameter 13,.parameter (if fewer then 14 else 13)]
  | .unnamed => .aborted 3 28
  | .closed | .other | .declined => next (.parameter 13) (.parameter 14)
  | .ask => next (plus (.parameter 13)) (.parameter 14)
  | .bid => next (.parameter 13) (plus (.parameter 14))

theorem rowTrace (r : Row) (status epoch fewer : Bool) :
    trace known .totals (rowHost r status epoch fewer) 700 (rowLoop.state 5695) =
      some (rowStop r fewer,rowLog r status epoch) := by
  cases r <;> cases status <;> cases epoch <;> cases fewer <;> decide +kernel

end SoraSwap.CodeEpochLoops
