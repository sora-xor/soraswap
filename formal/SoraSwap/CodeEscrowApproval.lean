/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowBatch
import SoraSwap.CodeEscrowSigned

/-! Reconstruct the executed code, ID, result and payment for any
selected row of the approved history, including native event calls. -/
namespace SoraSwap.CodeEscrowApproval
open CodeEscrowSigned (Exact prepare signed decode Origins Paid)
open CodeEscrowSelect (input)
open CodeEscrowCommit (Local execute)
open CodeEscrowDecode (preview)
open CodeEscrowJournal (returned)
open EscrowPosted (context)
open EscrowPosted (Manager State Route Applied Ready At)
open EscrowExecution (Call Result History)
open Escrow (Offer)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open MultiSigner (Directory Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes)

variable {n : Nat}

variable {c : Manager n} {ρ : Resolution n} {actor : Fin n} {r : Route} {i : Call n}
  {id : Nat} {t : Ticket} {d : Policy n} {a : Approval n} {s v start finish : State n}
  {x : MultiSigner.Call n} {out : Result n}

variable {g : CodePolicy.Loaded}

theorem localized {ctx : EscrowExecution.Context n}
    (paid : EscrowExecution.Projection.execute .escrow c.config ctx s.book id i = some out) :
    Local s.book id := by
  intro rr other
  by_cases close : EscrowExecution.closing i
  · obtain ⟨z,hit,venue,_⟩ := EscrowExecution.selected close paid
    cases Option.some.inj (other.symm.trans hit)
    exact venue
  have h := (EscrowExecution.admitted paid).2.2
  cases i <;> simp [EscrowExecution.closing,EscrowExecution.Projection.perform,
    EscrowExecution.Projection.fund,other] at close h

def Reproduced (g : CodePolicy.Loaded) (c : Manager n) (s : State n)
    (x : MultiSigner.Call n) (a : Approval n) (actor : Fin n) (id : Nat)
    (i : Call n) (out : Result n) :=
  let ctx := context c a.ticket actor x.inv.auth
  execute g.file c.config ctx s.book id i = some out ∧
    ∃ f q, input c.config ctx s.book id i = some f ∧ f.subject = id ∧
      preview g.file f = some q ∧ out.state.book id = some q.row ∧
      q.op.toList = x.inv.ops ∧ q.result = returned q.row ∧
      Ledger.run ctx.auth s.book.ledger q.op.toList = some out.state.ledger

theorem reproduced (ok : CodeEscrowImage.Checked g) (venue : c.venue = .escrow)
    (app : Applied d c s x v a r actor id i out) : Reproduced g c s x a actor id i out := by
  have paid := app.executed
  rw [venue] at paid
  have key := localized (c := c) (s := s) paid
  rw [← CodeEscrowCommit.posted ok key] at paid
  obtain ⟨f,q,got,hit,pre,_,saved,ops,result,ran⟩ := CodeEscrowJournal.recorded ok key paid
  exact ⟨paid,f,q,got,hit,pre,saved,ops.trans app.payments.symm,result,ran⟩

variable {p : Population} {xs : List (Step p n)} {k : Nat} {req : CanonicalRequest.Accepted}
variable {before after : List (Row n)} {row : Row n}

theorem atRow (ok : CodeEscrowImage.Checked g) (venue : c.venue = .escrow)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (EscrowPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail u w t a req s v r actor id i out,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,signed id i)) ∧
      Applied d c s x v a r actor id i out ∧
      Reproduced g c s x a actor id i out ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧
      History c.venue c.config v.book finish.book ∧
      Exact c d.resolve a.ticket id r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,signed id i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r (signed id i) ∧
      (EscrowExecution.closing i → ∀ other action,
        EscrowExecution.Projection.execute c.venue c.config other finish.book id action = none) ∧
      ∃ o, EscrowTerms.offer finish id = some o ∧ 0 < o.amount ∧
        Paid c a.ticket s v actor id o row.op i := by
  obtain ⟨l,call,tail,u,w,t,approval,request,b,st,path,who,key,action,res,receipt,secure,
    original,app,rest⟩ := CodeEscrowSigned.atRow venue directory accepted codec initial scanned split
  exact ⟨l,call,tail,u,w,t,approval,request,b,st,path,who,key,action,res,receipt,secure,
    original,app,reproduced ok venue app,rest⟩

end SoraSwap.CodeEscrowApproval
