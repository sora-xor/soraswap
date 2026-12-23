/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochOrder

/-! From the C10 settlement entry to the two ordered transfers.
Cover the current epoch's live totals, a current snapshot and a prior
snapshot. This module handles the three reasons for a full refund. -/
namespace SoraSwap.CodeEpochSettle
open CodeEpochMachine CodeEpochOrder
open CodeEpochBlocks (known load)
open CodeC10Policy (Loaded)

inductive Source where
  | live | snapshot | archive
  deriving DecidableEq, Repr

inductive Skip where
  | noTick | noVolume | outside
  deriving DecidableEq, Repr

def closed := Event.test 3853 0x1010a (.out 3849) (.lit 21)
def holder := Event.test 3876 0x5f .authority (.out 3867)
def pending := Event.test 3916 0x1010a (stored 18) (.lit 2)
def epochCheck : List Event :=
  [.call 3840 .orderEpoch [.id],.call 3849 .status [.out 3840],closed]
def ownerCheck := epochCheck ++
  [.call 3867 .orderOwner [.id],.publish (.out 3867),.publish .authority,holder]
def statusCheck := ownerCheck ++ [.lookup (key 18),pending]

def archiveKey (i : Nat) := Cell.key i (.encoded 1 (.out 3840))
def value (src : Source) (i : Nat) :=
  if src = .live then scalar (i-32) else Cell.field (archiveKey i)
def total (src : Source) (pc i : Nat) : List Event :=
  [.lookup (.lit 46),.test pc 0x1010a (.out 3840) (scalar 46)] ++
  (if src = .archive then [] else [.lookup (archiveKey i)]) ++
  [.lookup (if src = .live then .lit (i-32) else archiveKey i)]
def beginLog (src : Source) :=
  statusCheck ++ [.lookup (key 20),.call 3961 .amount [.id]] ++
  total src 3972 68 ++ total src 3993 69 ++ total src 4014 70 ++ total src 4034 71

def tick (src : Source) := Event.test 4048 0x1010d (value src 68) (.lit 6)
def volume (src : Source) := Event.test 4476 0x1014a (value src 69) (.lit 34)
def cross (src : Source) : List Event :=
  [.call 4487 .crosses [.id,value src 68],.test 4491 0x1010a (.out 4487) (.lit 6)]
def side (pc : Nat) := Event.test pc 0x1010a (stored 20) (.lit 2)
def zero := Cell.lit 34

def finish (bid : Bool) (baseOut quoteOut baseRefund quoteRefund : Cell) : List Event :=
  [.write (key 18) (.encoded 1 (.lit 72)),.write (key 65) (.encoded 27 baseOut),
   .write (key 66) (.encoded 27 quoteOut),.write (key 32) (.encoded 27 baseRefund),
   .write (key 26) (.encoded 27 quoteRefund),side 4164,
   .lookup (.lit 28),.lookup (.lit (assetIndex (!bid))),
   .call (if bid then 4189 else 4960) .move
     [scalar 28,.authority,scalar (assetIndex (!bid)),if bid then baseOut else quoteOut],
   .lookup (.lit 28),.lookup (.lit (assetIndex bid)),
   .call (if bid then 4213 else 4984) .move
     [scalar 28,.authority,scalar (assetIndex bid),if bid then quoteRefund else baseRefund]]

def full (src : Source) (bid : Bool) (reason : Skip) :=
  doneWith zero (beginLog src ++ [tick src] ++
   (if reason = .noTick then [] else [volume src]) ++
   (if reason = .outside then cross src else []) ++ [side 4058] ++
   finish bid zero zero (if bid then zero else .out 3961) (if bid then .out 3961 else zero))

def base (src : Source) (bid : Bool) : Host
  | .lookup (.key 68 _) | .lookup (.key 69 _) | .lookup (.key 70 _) | .lookup (.key 71 _) =>
    some (src != .live)
  | .test 3972 .. | .test 3993 .. | .test 4014 .. | .test 4034 .. | .test 2290 .. =>
    some (src != .archive)
  | .test 4058 .. | .test 4164 .. | .test 4541 .. | .test 4747 .. => some bid
  | v => present v

def replies (src : Source) (bid : Bool) (reason : Skip) : Host
  | .test 4048 .. => some (reason == .noTick)
  | .test 4476 .. => some (reason == .noVolume)
  | v => base src bid v

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem early :
    invoke known (.root .settle) (fun _ => some false) = some (stopWith 8 epochCheck) := by
  decide +kernel

theorem wrongOwner :
    invoke known (.root .settle) (fun e => some (e != holder)) = some (stopWith 25 ownerCheck) := by
  decide +kernel

theorem settled :
    invoke known (.root .settle) (fun e => some (e != pending)) = some (stopWith 27 statusCheck) := by
  decide +kernel

theorem archived :
    invoke known .status (base .archive true) = some (doneWith (.field (.key 63 (.encoded 1 .epoch)))
      [.lookup (.lit 46),.test 2290 0x1010a .epoch (scalar 46),.lookup (.key 63 (.encoded 1 .epoch))]) := by
  decide +kernel

theorem calls (src : Source) (bid : Bool) (reason : Skip) :
    invoke known (.root .settle) (replies src bid reason) = some (full src bid reason) := by
  cases src <;> cases bid <;> cases reason <;> decide +kernel

theorem replay {x : Loaded} {h : Host} (ok : CodeEpochImage.Checked x)
    (src : Source) (bid : Bool) (reason : Skip)
    (answers : Agrees h (replies src bid reason) (full src bid reason)) :
    invoke (load x.file) (.root .settle) h = some (full src bid reason) :=
  actual ok (calls src bid reason) answers

end SoraSwap.CodeEpochSettle
