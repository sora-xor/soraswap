/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochSizing
import SoraSwap.CodeEpochBind

/-! The crossing and capacity helpers in the checked auction. Both
lookups of crossing_side use the original order ID, and its comparisons
have opposite directions for the two sides. It returns the side of an
order that accepts the price and zero otherwise. Only a bid needs
conversion from quote to base before the call to whole_lots. -/
namespace SoraSwap.CodeEpochCapacity
open CodeEpochMachine CodeEpochOrder
open CodeEpochBlocks (known load)
open CodeC10Policy (Loaded)
open CodeEpochSizing (Answered zero floorMode)
open AuctionSettlement (Epoch Slot)

def readSide := Event.lookup (key 20)
def readLimit := Event.lookup (key 60)
def fieldOrZero (i : Nat) (found : Bool) := if found then stored i else Cell.lit 6
def isBid (side : Bool) := Event.test 2037 0x1010a (fieldOrZero 20 side) (.lit 2)
def atLeast (limit : Bool) := Event.test 2070 0x1010f (fieldOrZero 60 limit) .tick
def isAsk (side : Bool) := Event.test 2075 0x1010a (fieldOrZero 20 side) (.lit 21)
def atMost (limit : Bool) := Event.test 2088 0x1010d (fieldOrZero 60 limit) .tick

/-- The literal one for a bid and two for an ask, or zero when the order
does not accept the price. -/
def flag (bid accepted : Bool) :=
  if accepted then (if bid then Cell.lit 2 else Cell.lit 21) else Cell.lit 6

def crossLog (side limit bid ge ask le : Bool) :=
  doneWith (flag (bid && ge) ((bid && ge) || (ask && le)))
    ([readSide,readLimit,isBid side] ++ (if bid then [atLeast limit] else []) ++
      if bid && ge then [] else [isAsk side] ++ if ask then [atMost limit] else [])

def crossHost (side limit bid ge ask le : Bool) : Host
  | .lookup (.key 20 _) => some side
  | .lookup (.key 60 _) => some limit
  | .test 2037 .. => some bid
  | .test 2070 .. => some ge
  | .test 2075 .. => some ask
  | .test 2088 .. => some le
  | _ => none

def quote := Event.test 686 0x1010a .side (.lit 2)
def empty := Event.test 690 0x1014a (.out 682) zero
def invalid := Event.test 711 0x1010d .tick (.lit 6)
def converted := Cell.div 0x10147 (.out 682) (.out 719) .digits floorMode

def capacityLog (bid noAmount badTick : Bool) : Result :=
  let start := [Event.call 682 .amount [.id],quote]
  if bid then
    let raw := if noAmount || badTick then zero else converted
    doneWith (.out 702) (start ++ [empty] ++ (if noAmount then [] else [invalid]) ++
      (if noAmount || badTick then [] else [.call 719 .tickPrice [.tick]]) ++
      [.call 702 .whole [raw,.lot]])
  else doneWith (.out 736) (start ++ [.call 736 .whole [.out 682,.lot]])

def capacityHost (bid noAmount badTick : Bool) : Host
  | .test 686 .. => some bid
  | .test 690 .. => some noAmount
  | .test 711 .. => some badTick
  | _ => none

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

theorem crosses (side limit bid ge ask le : Bool) :
    invoke known .crosses (crossHost side limit bid ge ask le) =
      some (crossLog side limit bid ge ask le) := by
  cases side <;> cases limit <;> cases bid <;> cases ge <;> cases ask <;> cases le <;>
    decide +kernel

theorem capacity (bid noAmount badTick : Bool) :
    invoke known .capacity (capacityHost bid noAmount badTick) =
      some (capacityLog bid noAmount badTick) := by
  cases bid <;> cases noAmount <;> cases badTick <;> decide +kernel

variable {x : Loaded}

/-- A query records both its exact instruction and its operands. -/
def crossResult (f : Event → Bool) :=
  let side := f readSide
  let limit := f readLimit
  crossLog side limit (f (isBid side)) (f (atLeast limit)) (f (isAsk side)) (f (atMost limit))

def capacityResult (f : Event → Bool) := capacityLog (f quote) (f empty) (f invalid)

theorem crossTrace (ok : CodeEpochImage.Checked x) (f : Event → Bool) :
    invoke (load x.file) .crosses (fun e => some (f e)) = some (crossResult f) := by
  unfold crossResult
  apply actual ok (crosses _ _ _ _ _ _)
  intro e mem _
  simp [crossLog,doneWith] at mem
  grind [crossHost,readSide,readLimit,key,isBid,isAsk,atLeast,atMost]

theorem capacityTrace (ok : CodeEpochImage.Checked x) (f : Event → Bool) :
    invoke (load x.file) .capacity (fun e => some (f e)) = some (capacityResult f) := by
  unfold capacityResult
  apply actual ok (capacity _ _ _)
  intro e mem q
  simp only [capacityLog] at mem
  split at mem <;> simp [doneWith] at mem
  all_goals grind [capacityHost,quote,empty,invalid,CodeEpochReplay.query]

def checked (host : Host) (predict : (Event → Bool) → Result) : Option Result :=
  let r := predict (fun e => (host e).getD false)
  if Answered host r.log then some r else none

private theorem partialTrace {p : CodeEpochBlocks.Program} {a : Frame}
    {predict : (Event → Bool) → Result} (host : Host)
    (total : ∀ f : Event → Bool, invoke p a (fun e => some (f e)) = some (predict f)) :
    invoke p a host = checked host predict := by
  let f := fun e => (host e).getD false
  have full := total f
  have eq : ∀ e, (host e).isSome → some (f e) = host e := by
    intro e
    unfold f
    cases host e <;> simp
  simp only [checked]
  split
  · rename_i ready
    exact (CodeEpochReplay.replay full).2 (fun e mem q => eq e (ready e mem q))
  · rename_i missing
    cases ran : invoke p a host with
    | none => rfl
    | some r =>
      have ready := CodeEpochSizing.answered ran
      have also := (CodeEpochReplay.replay (k := fun e => some (f e)) ran).2
        (fun e mem q => (eq e (ready e mem q)).symm)
      have same : predict f = r := Option.some.inj (full.symm.trans also)
      exact False.elim (missing (same.symm ▸ ready))

theorem complete (ok : CodeEpochImage.Checked x) (host : Host) :
    invoke (load x.file) .crosses host = checked host crossResult ∧
    invoke (load x.file) .capacity host = checked host capacityResult :=
  ⟨partialTrace host (crossTrace ok),partialTrace host (capacityTrace ok)⟩

/-- A missing map value is distinct from a missing host response.
Absent values compare as integer zero, even on the ask side. -/
def book (side limit : Option Nat) (tick : Nat) : Host :=
  crossHost side.isSome limit.isSome (side.getD 0 == 1) (decide (limit.getD 0 ≥ tick))
    (side.getD 0 == 2) (decide (limit.getD 0 ≤ tick))

def comparison (side limit : Option Nat) (tick : Nat) :=
  crossLog side.isSome limit.isSome (side.getD 0 == 1) (decide (limit.getD 0 ≥ tick))
    (side.getD 0 == 2) (decide (limit.getD 0 ≤ tick))

variable {h : Host}

theorem compared (ok : CodeEpochImage.Checked x) (side limit : Option Nat) (tick : Nat)
    (facts : Agrees h (book side limit tick) (comparison side limit tick)) :
    invoke (load x.file) .crosses h = some (comparison side limit tick) :=
  actual ok (crosses _ _ _ _ _ _) facts

theorem missingSide (limit : Option Nat) (tick : Nat) :
    comparison none limit tick = doneWith (.lit 6)
      [readSide,readLimit,isBid false,isAsk false] := by
  simp [comparison,crossLog,flag]

theorem missingLimit (bid : Bool) {tick : Nat} (positive : 0 < tick) :
    (comparison (some (if bid then 1 else 2)) none tick).final =
      .returned [flag bid (!bid)] := by
  cases bid <;> simp [comparison,crossLog,doneWith,flag,show ¬0 ≥ tick by omega]

def sideCode (o : Slot) := some (if o.bid then 1 else 2)

theorem crossing (ok : CodeEpochImage.Checked x) (e : Epoch) (o : Slot)
    (facts : Agrees h (book (sideCode o) (some o.limit) e.tick)
      (comparison (sideCode o) (some o.limit) e.tick)) :
    ∃ log, invoke (load x.file) .crosses h =
      some (doneWith (flag o.bid (AuctionSettlement.Projection.crosses e o)) log) ∧
      log.take 2 = [readSide,readLimit] := by
  rw [compared ok _ _ _ facts]
  refine ⟨(comparison (sideCode o) (some o.limit) e.tick).log,?_,?_⟩
  · cases b : o.bid <;> by_cases accepts : e.tick ≤ o.limit <;>
      simp [sideCode,b,comparison,crossLog,doneWith,flag,AuctionSettlement.Projection.crosses,accepts]
  · simp [comparison,crossLog,doneWith]

def readAmount := Event.lookup (key 64)

theorem amount (ok : CodeEpochImage.Checked x) (host : Host) :
    invoke (load x.file) .amount host =
      (host readAmount).map (fun present =>
        doneWith (if present then stored 64 else zero) [readAmount]) := by
  let result := fun f : Event → Bool =>
    doneWith (if f readAmount then stored 64 else zero) [readAmount]
  have total : ∀ f : Event → Bool, invoke (load x.file) .amount (fun e => some (f e)) =
      some (result f) := by
    intro f
    simp only [result]
    cases ans : f readAmount
    · apply actual ok missingAmount
      unfold readAmount at ans
      simp [Agrees,doneWith,ans]
    · apply actual ok principal
      unfold readAmount at ans
      simp [Agrees,amountLog,doneWith,present,ans]
  rw [partialTrace host total]
  cases ans : host readAmount <;> simp [result,checked,Answered,doneWith,ans,
    show CodeEpochReplay.query readAmount = true from rfl]

/-- The three fields on the submitted order consumed by crossing
and capacity, with the original encoded order ID and scalar schemas. -/
def fundingField : Event → Bool
  | .write (.key 20 _) _ | .write (.key 64 _) _ | .write (.key 60 _) _ => true
  | _ => false

def orderFields : List Event :=
  [.write (key 20) (.encoded 1 .side),.write (key 64) (.encoded 27 .qty),
   .write (key 60) (.encoded 1 .limit)]

private theorem recorded (bid reuse : Bool) :
    (CodeEpochSubmit.submitted bid reuse).log.filter fundingField = orderFields := by
  cases bid <;> cases reuse <;> decide +kernel

theorem custody {n : Nat} (ok : CodeEpochImage.Checked x) (c : AuctionPosted.Manager n)
    (bid reuse : Bool)
    (path : Agrees h (CodeEpochSubmit.replies bid reuse true) (CodeEpochSubmit.submitted bid reuse)) :
    ∃ r, invoke (load x.file) (.root .submit) h = some r ∧
      r.log.filter fundingField = orderFields ∧
      CodeEpochBind.movements r =
        [.call 5220 .move [.authority,scalar 28,scalar (assetIndex bid),.qty]] ∧
      CodeEpochBind.coin c (scalar (assetIndex bid)) =
        some (if bid then c.pool.quote else c.pool.base) := by
  refine ⟨_,CodeEpochSubmit.replay ok bid reuse path,recorded bid reuse,
    CodeEpochBind.incoming bid reuse,?_⟩
  cases bid <;> rfl

theorem direction (ok : CodeEpochImage.Checked x) (bid noAmount badTick : Bool)
    (facts : Agrees h (capacityHost bid noAmount badTick) (capacityLog bid noAmount badTick)) :
    let pc := if bid then 702 else 736
    let raw := if bid then (if noAmount || badTick then zero else converted) else Cell.out 682
    ∃ log, invoke (load x.file) .capacity h = some (doneWith (.out pc) log) ∧
      log.take 2 = [.call 682 .amount [.id],quote] ∧
      log.getLast? = some (.call pc .whole [raw,.lot]) ∧
      CodeEpochBind.movements (doneWith (.out pc) log) = [] := by
  rw [actual ok (capacity bid noAmount badTick) facts]
  refine ⟨(capacityLog bid noAmount badTick).log,?_⟩
  cases bid <;> cases noAmount <;> cases badTick <;> decide +kernel

end SoraSwap.CodeEpochCapacity
