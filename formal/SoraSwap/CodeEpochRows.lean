/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochReconcile

/-!
Carry the selected signed batch through the same journal position as
the earliest authorizing credential and scanned output. Neither the
payer nor the order is supplied to this theorem.
-/
namespace SoraSwap.CodeEpochRows
open AuctionPosted (Action Route State Manager Ready)
open CodeC10Policy (Loaded)
open CodeEpochReconcile (Answers propose)
open CodeEpochReceipt (Called called)
open MultiSigner (Row Step events journal)
open CodeEpochSigned (Paid)
open Ledger (Op)

variable {n : Nat} {p : SignerTimeline.Population} {d : PostedHistory.Policy n}
  {x : Loaded} {auth : Ledger.Admit n} {s v start finish : State n} {c : Manager n}
  {user : Fin n} {id : Nat} {t : AssetIntent.Ticket} {left right : List (Op n)}
  {op : Op n} {r : Route} {i : Action} {a b : Ledger.State n}
  {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}

def Batch (x : Loaded) (auth : Ledger.Admit n) (s v finish : State n) (c : Manager n)
    (ticket : AssetIntent.Ticket) (user : Fin n) (id : Nat) (left : List (Op n))
    (op : Op n) (right : List (Op n)) (route : Route) (action : Action) :=
  action = .settle → route = .settle ∧ ticket.args = [("order_id",c.name id)] ∧
    CodeEpochSigned.Retired c finish id ∧ ∃ archives market o i,
      c.phase = .closed archives ∧ AuctionArchives.route id archives = some market ∧
      market.book.lookup id = some (o,i) ∧ i < 64 ∧ o.owner = user ∧ o.slot.status = 1 ∧
      id ∉ s.paid ∧ id ∈ finish.paid ∧
      ∀ replies, Answers c user market s.paid id o i replies →
        let ops := propose x c user market s.paid id o replies
        ops = some (left ++ op :: right) ∧ ops.bind (Ledger.run auth s.ledger) = some v.ledger

theorem atRow (ok : CodeEpochImage.Checked x)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (AuctionPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l call tail left right u w time approval req s v user id r i j delivery,
      WriterReceipt.Receipt d start.ledger xs before row after l call tail left right u w time approval req ∧
      SharedSafety.Protected xs approval.ticket.key ∧
      SharedSafety.Earliest l approval.ticket.key req j delivery ∧
      CodeEpochOrigins.Source (p := p) d c approval req user r id i j delivery ∧
      Paid c s v finish approval.ticket user left row.op right r id i ∧
      Called x call.inv.auth s v c user id row.op r i ∧
      Batch x call.inv.auth s v finish c approval.ticket user id left row.op right r i ∧
      ∀ codecs creds idle texts files,
        PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
        CodeEpochOrigins.Protected xs approval.ticket.key j delivery codecs creds texts idle files := by
  obtain ⟨l,call,tail,prefixOps,suffixOps,u,w,time,approval,req,s,v,r,user,id,i,j,delivery,
    receipt,secure,_,paid,early,source,pos,_,_,_,protectedFiles⟩ :=
    CodeEpochPosting.atRow ok directory accepted codec initial scanned split
  refine ⟨l,call,tail,prefixOps,suffixOps,u,w,time,approval,req,s,v,user,id,r,i,j,delivery,
    receipt,secure.privateKey,early,source,paid,called ok paid pos.first pos.step pos.last,?_,protectedFiles⟩
  intro settle
  subst i
  exact CodeEpochReconcile.signed ok paid pos.first pos.step pos.last

end SoraSwap.CodeEpochRows
