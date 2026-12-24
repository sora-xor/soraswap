/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochLoops

/-! Symbolic traces of the close around its price search: the checks before
it, the midpoint test of the last call, the stored epoch and its archive,
and both entrypoints. -/
namespace SoraSwap.CodeEpochFinal
open CodeEpochMachine CodeEpochExec
open CodeEpochBlocks (known)
open CodeEpochLoops (scalar firstKey)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- Where a call goes: too early, an epoch without active orders, the price
search, or the midpoint test with its possible results. -/
inductive Path where
  | early (native : Bool) | idle | sweep (found : Bool)
  | flat | empty | other | uneven | midpoint
  deriving DecidableEq, Repr

def before := Event.test 885 0x1010c .height (scalar 19)
def quiet := Event.test 889 0x1010a (.parameter 0) (.lit 6)
def orders := Event.test 911 0x1010a (scalar 25) (.lit 6)
def searching := Event.test 976 0x1010d (scalar 43) (scalar 44)

def steps := Cell.binary 0x10108 (.binary 0x10108 (.binary 0x10106 (scalar 49) (scalar 48))
  (scalar 54)) (.lit 21)
def middle := Cell.binary 0x10105 (scalar 48) (.binary 0x10107 steps (scalar 54))
def spread := Event.test 1386 0x1010e steps (.lit 6)
def matched := Event.test 1476 0x1014e (scalar 50) (.lit 34)
def sameVolume := Event.test 1434 0x1014a (.part 1422 2) (scalar 50)
def sameGap := Event.test 1495 0x1014a (.out 1485) (scalar 51)

def pathHost (r : Path) : Host
  | .lookup (.key 47 _) => some (r != .sweep false)
  | .lookup _ => some true
  | .test 885 .. => some (r == .early true || r == .early false)
  | .test 889 .. => some (r == .early true)
  | .test 911 .. => some (r == .idle)
  | .test 976 .. => some (r == .sweep true || r == .sweep false)
  | .test 1386 .. => some (r != .flat)
  | .test 1476 .. => some (r != .empty)
  | .test 1434 .. => some (r != .other)
  | .test 1495 .. => some (r == .midpoint)
  | _ => none

def reads (is : List Nat) : List Event := is.map fun i => .lookup (.lit i)

def pathLog (r : Path) : List Event :=
  let start := [Event.call 870 .active [],.lookup (.lit 19),before]
  let open_ := start ++ [.lookup (.lit 25),orders]
  let scales := open_ ++ [.lookup (.lit 33),.call 945 .assetScale [scalar 33],.lookup (.lit 29),
    .call 959 .assetScale [scalar 29],.lookup (.lit 43),.lookup (.lit 44),searching]
  let search := scales ++ [.lookup (.lit 45),.lookup (.lit 46),.lookup firstKey]
  let best := scales ++ reads [48,52,53,49,48,54] ++ [spread]
  let volume := best ++ [.lookup (.lit 50),matched]
  let retried := volume ++ reads [48,54] ++
    [.call 1422 .totals [middle,.out 945,.out 959],.lookup (.lit 50),sameVolume]
  let compared := retried ++ [.call 1485 .distance [.part 1422 0,.part 1422 1],
    .lookup (.lit 51),sameGap]
  let keep := [.lookup (.lit 50),
    .call 1465 .record [scalar 48,scalar 50,scalar 52,scalar 53,.height]]
  match r with
  | .early native => start ++ [quiet] ++ if native then [] else [.publish (.lit 3)]
  | .idle => open_ ++ [.call 927 .record [.lit 6,.lit 34,.lit 34,.lit 34,.height]]
  | .sweep found => search ++ if found then reads [43,48,49,50,51,52,53] else [.publish (.lit 3)]
  | .flat => best ++ keep
  | .empty => volume ++ keep
  | .other => retried ++ keep
  | .uneven => compared ++ keep
  | .midpoint => compared ++ [.lookup (.lit 50),
    .call 1465 .record [middle,scalar 50,.part 1422 0,.part 1422 1,.height]]

def pathStop : Path → Stop
  | .early false => .aborted 3 8
  | .sweep false => .aborted 3 28
  | .sweep true => .header 1090 [.height,.out 945,.out 959,
      .binary 0x10106 (scalar 45) (.field firstKey),scalar 53,scalar 50,scalar 52,scalar 51,
      scalar 48,scalar 49,.lit 6,scalar 43]
  | _ => .returned [.raw 0]

theorem pathTrace (r : Path) :
    trace known .closing (pathHost r) 700 (initial .closing) = some (pathStop r,pathLog r) := by
  rcases r with (native | native) | _ | (found | found) | _ | _ | _ | _ | _ <;> decide +kernel

/-! ## The stored epoch -/

def recordLog : List Event :=
  [.write (.lit 36) (.encoded 1 (.parameter 0)),.write (.lit 37) (.encoded 27 (.parameter 1)),
   .write (.lit 38) (.encoded 27 (.parameter 2)),.write (.lit 39) (.encoded 27 (.parameter 3)),
   .write (.lit 40) (.encoded 1 (.parameter 4)),.write (.lit 0) (.encoded 1 (.lit 21)),
   .call 818 .archive []]

theorem recordTrace : trace known .record (fun _ => none) 700 (initial .record) =
    some (.returned [.raw 0],recordLog) := by decide +kernel

def byEpoch (i : Nat) := Cell.key i (.encoded 1 (scalar 46))
def numbered := Event.test 3569 0x1010e (scalar 46) (.lit 6)

def archiveLog (some_ : Bool) : List Event :=
  let copy (to from_ kind : Nat) : List Event := reads [46,from_] ++
    [.write (byEpoch to) (.encoded kind (scalar from_))]
  [.lookup (.lit 46),numbered] ++ if some_ then
    copy 63 0 1 ++ copy 68 36 1 ++ copy 69 37 27 ++ copy 70 38 27 ++ copy 71 39 27 else []

theorem archiveTrace (some_ : Bool) :
    trace known .archive (fun v => match v with | .lookup _ => some true | _ => some some_) 700
      (initial .archive) = some (.returned [.raw 0],archiveLog some_) := by
  cases some_ <;> decide +kernel

/-! ## Entrypoints -/

theorem closeTrace : trace known (.root .close) (fun _ => none) 700 (initial (.root .close)) =
    some (.returned [.raw 0],[.call 842 .closing [.lit 2]]) := by decide +kernel

def status (pc : Nat) := Event.test pc 0x1010b (scalar 0) (.lit 2)
def disabled (pc : Nat) := Event.test pc 0x1010a (.lit 6) (.lit 2)

/-- An epoch which is not active, or which this call closes, disables the
trigger. The flag is the comparison of the literals zero and one. -/
def triggerLog (inactive closed : Bool) : List Event :=
  let disable (name test call : Nat) : List Event := [.call name .triggerName [],disabled test,
    .publish (.lit 56),.trigger call (.lit 56) (.raw 0)]
  [.lookup (.lit 0),status 2923] ++ if inactive then disable 2929 2933 2938 else
    [.call 2951 .closing [.lit 6],.lookup (.lit 0),status 2960] ++
      if closed then disable 2966 2970 2975 else []

def triggerHost (inactive closed : Bool) : Host
  | .lookup _ => some true
  | .test 2923 .. => some inactive
  | .test 2960 .. => some closed
  | .test .. => some false
  | _ => none

theorem triggerTrace (inactive closed : Bool) :
    trace known (.root .trigger) (triggerHost inactive closed) 700 (initial (.root .trigger)) =
      some (.returned [.raw 0],triggerLog inactive closed) := by
  cases inactive <;> cases closed <;> decide +kernel

end SoraSwap.CodeEpochFinal
