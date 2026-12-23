/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochSettled
import SoraSwap.CodeEpochNumericBridge

/-!
Specialize the signed settlement to the checked arithmetic helpers.
The input includes the archive and answers to actual scan queries.
There is no supplied prefix, fill, private amount or transfer list.
-/
namespace SoraSwap.CodeEpochCrossing
open CodeC10Policy (Loaded)
open CodeEpochBlocks (load)
open CodeEpochMachine (Host)
open CodeEpochOrder (Agrees amountLog present)
open CodeEpochAfter (replies result)
open CodeEpochIndex (request)
open CodeEpochPrefix (Search Answers Faithful)
open CodeEpochPayout (out change)
open CodeEpochSettled (Pricing Exact propose)
open CodeEpochNumeric (capacity_ticks price_ticks portion_ticks ticks)
open AuctionArchives (Archive)
open AuctionPosted (Manager State Route payout)
open AuctionSettlement (Slot)
open AuctionSettlement.Projection (skipped unit total)
open Ledger (Op)

def compute (x : Loaded) : Pricing := fun e o pre => do
  let amount ← ticks e.baseScale (CodeEpochNumeric.capacity x e o)
  let b ← ticks e.baseScale (CodeEpochNumeric.portion x e (total e o) pre)
  let a ← ticks e.baseScale (CodeEpochNumeric.portion x e (total e o) (pre + amount))
  let before ← ticks e.quoteScale (CodeEpochNumeric.price x e b)
  let after ← ticks e.quoteScale (CodeEpochNumeric.price x e a)
  return ⟨CodeEpochRefund.amount e o,b * unit e.baseScale,a * unit e.baseScale,
    before * unit e.quoteScale,after * unit e.quoteScale⟩

def answers (x : Loaded) (s : Search) (h : Nat → Host) : Answers :=
  ⟨h,fun i => do
    let r ← s.index (s.first+i)
    ticks s.market.baseScale (CodeEpochNumeric.capacity x s.market r.slot)⟩

def Reads (s : Search) (h : Nat → Host) :=
  ∀ i, CodeEpochPrefix.Reached s i →
    let branch := CodeEpochPrefix.which s i
    CodeEpochScan.agrees (CodeEpochScan.host branch) (h i) (CodeEpochScan.spec branch)

def submit {n : Nat} (x : Loaded) (c : Manager n) (user : Fin n)
    (archive : Archive n) (paid : List Nat) (id : Nat) (o : Slot) (h : Nat → Host) :=
  propose (load x.file) (compute x) c user archive.epoch o
    (answers x (request archive paid id o.bid) h)

variable {n : Nat} {x : Loaded} {c : Manager n} {user : Fin n} {auth : Ledger.Admit n}
  {s v finish : State n} {id : Nat} {left right : List (Op n)} {op : Op n}
  {a b : Ledger.State n} {route : Route} {ticket : AssetIntent.Ticket}

theorem pricing (ok : CodeEpochImage.Checked x) : Exact (compute x) := by
  intro e o bound active q
  have valid := (CodeEpochPayout.funded (pre := []) active bound).2
  have tick : 0 < e.tick := by simp [skipped] at active; omega
  simp only [compute,capacity_ticks ok e tick,Option.bind_eq_bind,Option.bind_some,
    portion_ticks ok e tick _ valid,price_ticks ok e tick,Option.pure_def]
  rfl

theorem faithful (ok : CodeEpochImage.Checked x) {book : Search} {h : Nat → Host}
    (tick : 0 < book.market.tick) (read : Reads book h) : Faithful book (answers x book h) := by
  refine ⟨read,?_⟩
  intro i r _ _ atIndex _ _ _ _ _
  simp only [answers,atIndex,Option.bind_eq_bind,Option.bind_some,capacity_ticks ok _ tick]

theorem signed (ok : CodeEpochImage.Checked x)
    (posted : CodeEpochSigned.Paid c s v finish ticket user left op right route id .settle)
    (before : Ledger.run auth s.ledger left = some a)
    (step : Ledger.step auth a op = some b) (after : Ledger.run auth b right = some v.ledger) :
    route = .settle ∧ ticket.args = [("order_id",c.name id)] ∧
    CodeEpochSigned.Retired c finish id ∧ ∃ archives archive order j,
      c.phase = .closed archives ∧ AuctionArchives.route id archives = some archive ∧
      archive.book.lookup id = some (order,j) ∧ j < 64 ∧ order.owner = user ∧
      order.slot.status = 1 ∧ id ∉ s.paid ∧ id ∈ finish.paid ∧
      (skipped archive.epoch order.slot = false →
        ∀ (host : Nat → Host) main readHost first second,
          Reads (request archive s.paid id order.slot.bid) host →
          Agrees main (replies order.slot.bid true) (result order.slot.bid true) →
          Agrees readHost present amountLog →
          CodeEpochMove.Answers first c.pool.vault user
            (out archive.epoch order.slot (payout archive s.paid order j)) →
          CodeEpochMove.Answers second c.pool.vault user
            (change archive.epoch order.slot (payout archive s.paid order j)) →
          let ops := submit x c user archive s.paid id order.slot host main readHost first second
          ops = some (left ++ op :: right) ∧ ops.bind (Ledger.run auth s.ledger) = some v.ledger) := by
  obtain ⟨r,args,retired,archives,market,o,i,phase,selected,lookup,short,
    owner,live,unpaid,paid,proved⟩ :=
      CodeEpochSettled.signed ok (pricing ok) posted before step after
  refine ⟨r,args,retired,archives,market,o,i,phase,selected,lookup,short,owner,live,unpaid,paid,?_⟩
  intro active h main readHost first second reads path stored one two
  have tick : 0 < market.epoch.tick := by simp [skipped] at active; omega
  exact proved active _ main readHost first second (faithful ok tick reads) path stored one two

end SoraSwap.CodeEpochCrossing
