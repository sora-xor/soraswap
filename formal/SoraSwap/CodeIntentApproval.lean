/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentBatch
import SoraSwap.CodeIntentSigned

/-! Reconstruct the executed code, ID, payment order and result for every
journal row of an approved router call, including multi-leg fills. -/
namespace SoraSwap.CodeIntentApproval
open CodeIntentSigned (Exact prepare signed decode Origins Paid)
open CodeIntentSelect (Registry Consistent input)
open CodeIntentCommit (execute)
open CodeIntentExecution (preview)
open CodeIntentHistory (Local)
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

variable {g : CodePolicy.Loaded} {m : Registry}

theorem localized {cfg : Escrow.Config n} {first last : Escrow.State n}
    (startBook : Local first) (hist : History .router cfg first last) : Local last := by
  induction hist with
  | start => exact startBook
  | @next prior _ ctx j action ih =>
    unfold EscrowExecution.Projection.applyCall
    cases h : EscrowExecution.Projection.execute .router cfg ctx prior j action with
    | none => exact ih
    | some out => exact CodeIntentHistory.localStep ih h

def Reproduced (g : CodePolicy.Loaded) (m : Registry) (c : Manager n) (s : State n)
    (x : MultiSigner.Call n) (a : Approval n) (actor : Fin n) (id : Nat)
    (i : Call n) (out : Result n) :=
  let ctx := context c a.ticket actor x.inv.auth
  execute g.file m c.config ctx s.book id i = some out ∧
    ∃ f q, input m c.config ctx s.book id i = some f ∧ f.subject = id ∧
      preview g.file f = some q ∧ out.state.book id = some q.row ∧
      q.ops = x.inv.ops ∧
      Ledger.run ctx.auth s.book.ledger q.ops = some out.state.ledger

theorem reproduced (ok : CodeIntentImage.Checked g) (venue : c.venue = .router)
    (reg : Consistent m c.config) (key : Local s.book)
    (app : Applied d c s x v a r actor id i out) : Reproduced g m c s x a actor id i out := by
  have paid := app.executed
  rw [venue] at paid
  rw [← CodeIntentCommit.posted ok reg key] at paid
  obtain ⟨f,q,got,hit,pre,_,saved,ops,ran⟩ := CodeIntentJournal.recorded ok key paid
  exact ⟨paid,f,q,got,hit,pre,saved,ops.trans app.payments.symm,ran⟩

variable {p : Population} {xs : List (Step p n)} {k : Nat} {req : CanonicalRequest.Accepted}
variable {before after : List (Row n)} {row : Row n}

theorem atRow (ok : CodeIntentImage.Checked g) (venue : c.venue = .router)
    (reg : Consistent m c.config) (localBook : Local start.book)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (EscrowPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor id i out,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,signed id i)) ∧
      Applied d c s x v a r actor id i out ∧
      Reproduced g m c s x a actor id i out ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧
      History c.venue c.config v.book finish.book ∧
      Exact c d.resolve a.ticket id r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,signed id i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r (signed id i) ∧
      (EscrowExecution.closing i → ∀ other action,
        EscrowExecution.Projection.execute c.venue c.config other finish.book id action = none) ∧
      ∃ o, EscrowTerms.offer finish id = some o ∧ 0 < o.amount ∧
        Paid c a.ticket s v actor id o x.inv.ops i := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,request,b,st,path,who,key,action,res,receipt,secure,
    original,app,rest⟩ := CodeIntentSigned.atRow venue directory accepted codec initial scanned split
  have history := rest.1.1
  rw [venue] at history
  exact ⟨l,call,tail,left,right,u,w,t,approval,request,b,st,path,who,key,action,res,receipt,secure,
    original,app,reproduced ok venue reg (localized localBook history) app,rest⟩

end SoraSwap.CodeIntentApproval
