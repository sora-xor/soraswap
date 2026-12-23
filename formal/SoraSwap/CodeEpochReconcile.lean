/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochOpening
import SoraSwap.CodeEpochCrossing

/-!
A single settlement interface for skipped and crossing orders. The
opening, each loop iteration and continuation have separate symbolic
frames. They use the same image, order ID, paid IDs, side and archive.
Matching host interpretations at these boundaries are explicit.
-/
namespace SoraSwap.CodeEpochReconcile
open CodeC10Policy (Loaded)
open CodeEpochBlocks (load)
open CodeEpochMachine (Host)
open CodeEpochOrder (Agrees amountLog present)
open CodeEpochSettle (Source)
open CodeEpochIndex (request)
open CodeEpochPayout (out change)
open CodeEpochSigned (lines Line)
open AuctionArchives (Archive Closed)
open AuctionBook.Projection (Row)
open AuctionPosted (Manager State Route payout)
open AuctionSettlement.Projection (skipped)
open Ledger (Op)

structure Replies where
  source : Source
  opening : Host
  scan : Nat → Host
  resume : Host
  amount : Host
  proceeds : Host
  refund : Host

variable {n : Nat} {x : Loaded} {c : Manager n} {user : Fin n} {auth : Ledger.Admit n}
  {s v finish : State n} {id j : Nat} {left right : List (Op n)} {op : Op n}
  {a b : Ledger.State n} {route : Route} {ticket : AssetIntent.Ticket}
  {archive : Archive n} {order : Row n} {h : Replies}

def propose (x : Loaded) (c : Manager n) (user : Fin n) (archive : Archive n) (paid : List Nat)
    (id : Nat) (order : Row n) (h : Replies) : Option (List (Op n)) := do
  let o := order.slot
  if skipped archive.epoch o then
    CodeEpochRefund.execute (load x.file) c user archive.epoch o h.opening h.amount h.proceeds h.refund
  else
    let header ← CodeEpochOpening.enter (load x.file) h.opening
    guard (header = CodeEpochOpening.expected h.source o.bid)
    CodeEpochCrossing.submit x c user archive paid id o h.scan h.resume h.amount h.proceeds h.refund

def Answers (c : Manager n) (user : Fin n) (archive : Archive n) (paid : List Nat)
    (id : Nat) (order : Row n) (j : Nat) (h : Replies) :=
  let o := order.slot
  let e := archive.epoch
  let y := payout archive paid order j
  Agrees h.amount present amountLog ∧
  CodeEpochMove.Answers h.proceeds c.pool.vault user (out e o y) ∧
  CodeEpochMove.Answers h.refund c.pool.vault user (change e o y) ∧
  if skipped e o then
    Agrees h.opening (CodeEpochSettle.replies h.source o.bid (CodeEpochRefund.reason e))
      (CodeEpochSettle.full h.source o.bid (CodeEpochRefund.reason e))
  else
    CodeEpochOpening.Reads h.source o.bid h.opening ∧
    CodeEpochCrossing.Reads (request archive paid id o.bid) h.scan ∧
    Agrees h.resume (CodeEpochAfter.replies o.bid true) (CodeEpochAfter.result o.bid true)

theorem proposed (ok : CodeEpochImage.Checked x) (closed : Closed c.pool archive)
    (lookup : archive.book.lookup id = some (order,j)) (live : order.slot.status = 1)
    (different : c.pool.vault ≠ user)
    (answers : Answers c user archive s.paid id order j h) :
    propose x c user archive s.paid id order h =
      some ((lines c archive.epoch order.slot (payout archive s.paid order j)).map
        (Line.op c.pool.vault user)) := by
  obtain ⟨stored,one,two,path⟩ := answers
  cases active : skipped archive.epoch order.slot with
  | true =>
    rw [ite_eq_left active] at path
    simp only [propose,active,↓reduceIte]
    have quantities : out archive.epoch order.slot (payout archive s.paid order j) = 0 ∧
        change archive.epoch order.slot (payout archive s.paid order j) =
          CodeEpochRefund.amount archive.epoch order.slot := by
      cases side : order.slot.bid <;>
        simp [out,change,payout,AuctionSettlement.Projection.fill,active,
          AuctionSettlement.Projection.receipt,side,CodeEpochRefund.amount]
    rw [quantities.1] at one
    rw [quantities.2] at two
    exact CodeEpochRefund.ledger ok h.source path stored different one two active
      (CodeEpochIndex.earlier archive s.paid j)
  | false =>
    rw [ite_eq_right (by simp [active])] at path
    obtain ⟨opening,scan,rest⟩ := path
    have tick : 0 < archive.epoch.tick := by simp [skipped] at active; omega
    have facts := CodeEpochCrossing.faithful ok tick scan
    simp only [propose,active,Bool.false_eq_true,↓reduceIte,CodeEpochOpening.actual ok opening,
      Option.bind_eq_bind,Option.bind_some,guard,Option.pure_def]
    exact CodeEpochSettled.applied ok (CodeEpochCrossing.pricing ok) closed lookup live different
      active facts rest stored one two

theorem signed (ok : CodeEpochImage.Checked x)
    (posted : CodeEpochSigned.Paid c s v finish ticket user left op right route id .settle)
    (before : Ledger.run auth s.ledger left = some a)
    (step : Ledger.step auth a op = some b) (after : Ledger.run auth b right = some v.ledger) :
    route = .settle ∧ ticket.args = [("order_id",c.name id)] ∧
    CodeEpochSigned.Retired c finish id ∧ ∃ archives market o i,
      c.phase = .closed archives ∧ AuctionArchives.route id archives = some market ∧
      market.book.lookup id = some (o,i) ∧ i < 64 ∧ o.owner = user ∧ o.slot.status = 1 ∧
      id ∉ s.paid ∧ id ∈ finish.paid ∧
      ∀ replies, Answers c user market s.paid id o i replies →
        let ops := propose x c user market s.paid id o replies
        ops = some (left ++ op :: right) ∧ ops.bind (Ledger.run auth s.ledger) = some v.ledger := by
  obtain ⟨r,args,retired,different,archives,market,o,i,phase,selected,_,closed,_,lookup,_,short,
    owner,_,live,unpaid,paid,_,_,_,found⟩ := posted
  refine ⟨r,args,retired,archives,market,o,i,phase,selected,lookup,short,owner,live,unpaid,paid,?_⟩
  intro data answers
  have same := proposed (s := s) ok closed lookup live different answers
  rw [found.batch] at same
  exact ⟨same,by rw [same,Option.bind_some]; exact CodeEpochSettled.batch before step after⟩

end SoraSwap.CodeEpochReconcile
