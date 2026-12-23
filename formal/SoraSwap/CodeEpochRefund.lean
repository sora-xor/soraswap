/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochReceipt
import SoraSwap.CodeEpochSettle

/-! An unfilled order invokes both transfer helpers. Only the refund
contributes a ledger operation. The side, reason for skipping and
quantity come from the signed settlement's archive. -/
namespace SoraSwap.CodeEpochRefund
open CodeEpochMachine (Host Result Event invoke)
open CodeEpochOrder (Agrees present amountLog assetIndex scalar)
open CodeEpochSettle (Source Skip full replies zero)
open CodeEpochMove (Answers inspect)
open CodeEpochBlocks (Program load)
open CodeEpochBind (account coin movements)
open CodeC10Policy (Loaded)
open AuctionPosted (Manager)
open AuctionSettlement (Epoch Slot)
open AuctionSettlement.Projection (unit skipped crosses receipt fill leg)
open CodeEpochSigned (lines Line)
open Ledger (Op)

variable {n : Nat} {x : Loaded} {c : Manager n} {user : Fin n} {e : Epoch} {o : Slot}
  {main readHost first second : Host}

def reason (e : Epoch) :=
  if e.tick = 0 then Skip.noTick else if e.matched = 0 then Skip.noVolume else Skip.outside

def amount (e : Epoch) (o : Slot) :=
  o.amount * unit (if o.bid then e.quoteScale else e.baseScale)

def refund (c : Manager n) (o : Slot) := if o.bid then c.pool.quote else c.pool.base
def proceeds (c : Manager n) (o : Slot) := if o.bid then c.pool.base else c.pool.quote

def legs (bid : Bool) : List Event :=
  [.call (if bid then 4189 else 4960) .move
     [scalar 28,.authority,scalar (assetIndex (!bid)),zero],
   .call (if bid then 4213 else 4984) .move
     [scalar 28,.authority,scalar (assetIndex bid),.out 3961]]

def pay (p : Program) (c : Manager n) (user : Fin n) (q : Nat) (h : Host) :
    Event → Option (List (Op n))
  | .call _ .move [payer,payee,token,_] => do
    inspect p h (← account c user payer) (← account c user payee) (← coin c token) q
  | _ => none

def execute (p : Program) (c : Manager n) (user : Fin n) (e : Epoch) (o : Slot)
    (main readHost first second : Host) : Option (List (Op n)) := do
  let result ← invoke p (.root .settle) main
  guard (result.final = .returned [zero] ∧ movements result = legs o.bid)
  let read ← invoke p .amount readHost
  guard (read = amountLog)
  let [a,b] := movements result | none
  return (← pay p c user 0 first a) ++ (← pay p c user (amount e o) second b)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem guardReason (skip : skipped e o = true) :
    match reason e with
    | .noTick => e.tick = 0
    | .noVolume => e.tick ≠ 0 ∧ e.matched = 0
    | .outside => e.tick ≠ 0 ∧ e.matched ≠ 0 ∧ crosses e o = false := by
  simp only [skipped,decide_eq_true_eq] at skip
  by_cases tick : e.tick = 0 <;> by_cases vol : e.matched = 0 <;> simp_all [reason]

theorem selected (src : Source) (bid : Bool) (why : Skip) :
    movements (full src bid why) = legs bid := by
  cases src <;> cases bid <;> cases why <;> decide +kernel

theorem paid (ok : CodeEpochImage.Checked x) (src : Source)
    (path : Agrees main (replies src o.bid (reason e)) (full src o.bid (reason e)))
    (read : Agrees readHost present amountLog) (different : c.pool.vault ≠ user)
    (noPay : Answers first c.pool.vault user 0)
    (answer : Answers second c.pool.vault user (amount e o)) :
    execute (load x.file) c user e o main readHost first second =
      some (leg c.pool.vault user (refund c o) (amount e o)) := by
  have empty := CodeEpochMove.checked ok.code noPay (proceeds c o)
  have funded := CodeEpochMove.checked ok.code answer (refund c o)
  rw [ite_eq_right (by simp [different])] at funded empty
  unfold execute
  rw [CodeEpochSettle.replay ok src _ _ path]
  simp only [Option.bind_eq_bind,Option.bind_some,selected,CodeEpochOrder.actual ok CodeEpochOrder.principal read]
  have final : (full src o.bid (reason e)).final = .returned [zero] := rfl
  simp only [final,guard,↓reduceIte,and_self]
  cases side : o.bid
  all_goals
    simp only [legs,pay,side,account,coin,scalar,assetIndex,proceeds,refund,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,↓reduceIte,Option.bind_some,
      Option.pure_def,Option.bind_eq_bind] at *
    simp [empty,funded,leg]

theorem recorded (skip : skipped e o = true) (pre : List Slot) :
    (lines c e o (receipt o (fill e o pre))).map (Line.op c.pool.vault user) =
      leg c.pool.vault user (refund c o) (amount e o) := by
  cases side : o.bid <;>
    simp [fill,skip,receipt,side,lines,CodeEpochSigned.legs,leg,refund,amount] <;>
    split <;> rfl

theorem ledger (ok : CodeEpochImage.Checked x) (src : Source)
    (path : Agrees main (replies src o.bid (reason e)) (full src o.bid (reason e)))
    (read : Agrees readHost present amountLog) (different : c.pool.vault ≠ user)
    (noPay : Answers first c.pool.vault user 0)
    (answer : Answers second c.pool.vault user (amount e o)) (skip : skipped e o = true)
    (pre : List Slot) :
    execute (load x.file) c user e o main readHost first second =
      some ((lines c e o (receipt o (fill e o pre))).map (Line.op c.pool.vault user)) := by
  rw [recorded skip,paid ok src path read different noPay answer]

variable {s v finish : AuctionPosted.State n} {t : AssetIntent.Ticket}
  {left right : List (Op n)} {op : Op n} {id : Nat} {auth : Ledger.Admit n}

theorem located {pre : List Slot} (ok : CodeEpochImage.Checked x) (src : Source)
    (found : CodeEpochSigned.Located c user (lines c e o (receipt o (fill e o pre))) left op right)
    (path : Agrees main (replies src o.bid (reason e)) (full src o.bid (reason e)))
    (read : Agrees readHost present amountLog) (different : c.pool.vault ≠ user)
    (noPay : Answers first c.pool.vault user 0)
    (answer : Answers second c.pool.vault user (amount e o)) (skip : skipped e o = true) :
    left = [] ∧ right = [] ∧ execute (load x.file) c user e o main readHost first second = some [op] := by
  have batch := found.batch
  have yes := ledger ok src path read different noPay answer skip pre
  rw [batch] at yes
  rw [recorded skip,leg] at batch
  split at batch
  · have lens := congrArg List.length batch
    simp only [List.length_append,List.length_cons,List.length_nil] at lens
    have a : left = [] := List.length_eq_zero_iff.mp (by omega)
    have b : right = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨a,b,by simpa only [a,b,List.nil_append] using yes⟩
  · have lens := congrArg List.length batch
    simp at lens

/-- A signed settlement from the validated book and its recorded
journal position. At a skipped fill the whole batch is the one row. -/
theorem signed {r : AuctionPosted.Route} {a b : Ledger.State n}
    (ok : CodeEpochImage.Checked x)
    (posted : CodeEpochSigned.Paid c s v finish t user left op right r id .settle)
    (before : Ledger.run auth s.ledger left = some a)
    (step : Ledger.step auth a op = some b)
    (after : Ledger.run auth b right = some v.ledger) :
    r = .settle ∧ ∃ archives archive order j,
      c.phase = .closed archives ∧ AuctionArchives.route id archives = some archive ∧
      archive.book.lookup id = some (order,j) ∧ order.owner = user ∧ order.slot.status = 1 ∧
      (skipped archive.epoch order.slot = true →
        ∀ (src : Source) (host readHost first second : Host),
          Agrees host (replies src order.slot.bid (reason archive.epoch))
            (full src order.slot.bid (reason archive.epoch)) →
          Agrees readHost present amountLog →
          Answers first c.pool.vault user 0 →
          Answers second c.pool.vault user (amount archive.epoch order.slot) →
          left = [] ∧ right = [] ∧
          CodeEpochPrincipal.Applied (execute (load x.file) c user archive.epoch order.slot
            host readHost first second) auth s v op) := by
  obtain ⟨route,_,_,distinct,archives,archive,order,j,phase,selected,_,_,_,lookup,_,_,
    owner,_,status,_,_,_,_,_,found⟩ := posted
  refine ⟨route,archives,archive,order,j,phase,selected,lookup,owner,status,?_⟩
  intro skip src host readHost first second path read noPay answer
  unfold AuctionPosted.payout at found
  obtain ⟨l,r,one⟩ := located ok src found path read distinct noPay answer skip
  exact ⟨l,r,CodeEpochPrincipal.only one
    (CodeEpochReceipt.singleStep ⟨l,r⟩ before step after)⟩

end SoraSwap.CodeEpochRefund
