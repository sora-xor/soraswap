/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochPayout

/-!
Tie the crossing calculation to a particular signed order, archive,
earlier rows and ledger position. Check both moves, including when one
leg has zero value. A signer cannot re-use a settled order in the
retained history.
-/
namespace SoraSwap.CodeEpochSettled
open CodeC10Policy (Loaded)
open CodeEpochBlocks (load Program)
open CodeEpochMachine (Host)
open CodeEpochOrder (Agrees amountLog present)
open CodeEpochAfter (replies result)
open CodeEpochPrefix (Answers scan Faithful)
open CodeEpochIndex (earlier request)
open CodeEpochPayout (Prices funds model execute out change)
open AuctionArchives (Archive Closed)
open AuctionBook.Projection (Row slots)
open AuctionSettlement (Epoch Slot Bounded)
open AuctionSettlement.Projection (prior skipped)
open AuctionPosted (Manager Route State payout)
open Ledger (Op)

abbrev Pricing := Epoch → Slot → Nat → Option Prices

def Exact (pricing : Pricing) :=
  ∀ e o, Bounded e → skipped e o = false → ∀ q, pricing e o q = some (model e o q)

def propose {n : Nat} (body : Program) (pricing : Pricing) (c : Manager n) (user : Fin n)
    (e : Epoch) (o : Slot) (a : Answers) (main readHost first second : Host) := do
  let p ← pricing e o (← scan body a)
  guard (funds p o.bid)
  execute body c user p main readHost first second

variable {n : Nat} {x : Loaded} {c : Manager n} {user : Fin n} {auth : Ledger.Admit n}
  {s v finish : State n} {id j : Nat} {archive : Archive n} {order : Row n}
  {left right : List (Op n)} {op : Op n} {a b : Ledger.State n}
  {pricing : Pricing} {answers : Answers} {main readHost first second : Host}
  {route : Route} {ticket : AssetIntent.Ticket}

theorem bounded {pool : AuctionClose.Pool n} (closed : Closed pool archive) :
    Bounded archive.epoch := by
  obtain ⟨_,_,_,_,_,_,book,close⟩ := closed
  rw [(AuctionClose.writes.mp close).2.2.1]
  exact (AuctionClose.optimal (xs := slots archive.book) (AuctionBook.safe book).grid).2.1

theorem applied (ok : CodeEpochImage.Checked x) (price : Exact pricing)
    (closed : Closed c.pool archive) (lookup : archive.book.lookup id = some (order,j))
    (live : order.slot.status = 1) (different : c.pool.vault ≠ user)
    (active : skipped archive.epoch order.slot = false)
    (checked : Faithful (request archive s.paid id order.slot.bid) answers)
    (path : Agrees main (replies order.slot.bid true) (result order.slot.bid true))
    (stored : Agrees readHost present amountLog)
    (one : CodeEpochMove.Answers first c.pool.vault user
      (out archive.epoch order.slot (payout archive s.paid order j)))
    (two : CodeEpochMove.Answers second c.pool.vault user
      (change archive.epoch order.slot (payout archive s.paid order j))) :
    propose (load x.file) pricing c user archive.epoch order.slot answers main readHost first second =
      some ((CodeEpochSigned.lines c archive.epoch order.slot (payout archive s.paid order j)).map
        (CodeEpochSigned.Line.op c.pool.vault user)) := by
  have valid := bounded closed
  have budget := (CodeEpochPayout.funded (pre := earlier archive s.paid j) active valid).1
  rw [propose,CodeEpochIndex.measured ok closed lookup live checked]
  simp only [Option.bind_eq_bind,Option.bind_some,price _ _ valid active,guard,budget,ite_true,Option.pure_def]
  unfold payout
  unfold payout at one two
  unfold earlier
  exact CodeEpochPayout.paid (c := c) (user := user) (o := order.slot) (e := archive.epoch)
    (pre := (archive.book.rows.take j).map (AuctionEpoch.current s.paid)) ok path stored different active one two

theorem batch (before : Ledger.run auth s.ledger left = some a)
    (step : Ledger.step auth a op = some b) (after : Ledger.run auth b right = some v.ledger) :
    Ledger.run auth s.ledger (left ++ op :: right) = some v.ledger := by
  generalize s.ledger = start at *
  induction left generalizing start with
  | nil => cases before; simp [Ledger.run,step,after]
  | cons _ _ ih =>
    obtain ⟨_,part,tail⟩ := Option.bind_eq_some_iff.mp before
    exact Option.bind_eq_some_iff.mpr ⟨_,part,ih _ tail⟩

theorem signed (ok : CodeEpochImage.Checked x) (price : Exact pricing)
    (posted : CodeEpochSigned.Paid c s v finish ticket user left op right route id .settle)
    (before : Ledger.run auth s.ledger left = some a)
    (step : Ledger.step auth a op = some b) (after : Ledger.run auth b right = some v.ledger) :
    route = .settle ∧ ticket.args = [("order_id",c.name id)] ∧
    CodeEpochSigned.Retired c finish id ∧ ∃ archives archive order j,
      c.phase = .closed archives ∧ AuctionArchives.route id archives = some archive ∧
      archive.book.lookup id = some (order,j) ∧ j < 64 ∧ order.owner = user ∧
      order.slot.status = 1 ∧ id ∉ s.paid ∧ id ∈ finish.paid ∧
      (skipped archive.epoch order.slot = false →
        ∀ answers main readHost first second,
          Faithful (request archive s.paid id order.slot.bid) answers →
          Agrees main (replies order.slot.bid true) (result order.slot.bid true) →
          Agrees readHost present amountLog →
          CodeEpochMove.Answers first c.pool.vault user
            (out archive.epoch order.slot (payout archive s.paid order j)) →
          CodeEpochMove.Answers second c.pool.vault user
            (change archive.epoch order.slot (payout archive s.paid order j)) →
          let ops := propose (load x.file) pricing c user archive.epoch order.slot
            answers main readHost first second
          ops = some (left ++ op :: right) ∧ ops.bind (Ledger.run auth s.ledger) = some v.ledger) := by
  obtain ⟨r,args,retired,different,archives,market,o,i,phase,selected,_,closed,_,lookup,_,short,
    owner,_,live,unpaid,paid,_,_,_,found⟩ := posted
  refine ⟨r,args,retired,archives,market,o,i,phase,selected,lookup,short,owner,live,unpaid,paid,?_⟩
  intro active data h readHost first second checked path stored one two
  have same := applied ok price closed lookup live different active checked path stored one two
  rw [found.batch] at same
  exact ⟨same,by rw [same,Option.bind_some]; exact batch before step after⟩

end SoraSwap.CodeEpochSettled
