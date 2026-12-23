/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralSigned
import SoraSwap.CodeReferralCommit

/-! Link each signed journal row to a successful invocation of the
checked image from that row's own pre-state, using its ledger policy. -/
namespace SoraSwap.CodeReferralApproval
open ReferralPosted (Manager Route Applied Ready At)
open ReferralExecution (Registry Call History)
open CodeReferralCommit (proposal execute applied posted)
open CodeReferralHistory (Attempt payment line)
open CodeReferralSelect (unit input)
open CodeReferralSigned (signed prepare decode Exact Origins Paid)
open MultiSigner (Step Row ledger journal events)
open SignerTimeline (Population)
open CodePolicy (Loaded)

variable {n m : Nat}

def attempt (x : MultiSigner.Call n) (actor : Fin n) (id : Fin m) (i : Call m) : Attempt n m :=
  ⟨actor,id,i,false,true,x.inv.auth⟩

def Reproduced (file : CodeImage.File) (digits : Option Nat) (c : Manager n m)
    (s : Registry n m) (x : MultiSigner.Call n) (v : Registry n m)
    (actor : Fin n) (id : Fin m) (i : Call m) :=
  let b := attempt x actor id i
  execute file digits c.config s b = some v ∧
    ∃ q, CodeReferralExecution.preview file (input digits c.config s.book b) = some q ∧
      proposal file digits c.config s b = some q ∧ q.book = v.book ∧ q.op.toList = x.inv.ops ∧
      Ledger.run x.inv.auth s.ledger q.op.toList = some v.ledger

variable {g : Loaded} {digits : Option Nat} {c : Manager n m} {actor : Fin n} {r : Route}
  {i : Call m} {id : Fin m} {d : PostedHistory.Policy n} {a : AssetPermit.Approval n}
  {s v start finish : Registry n m} {x : MultiSigner.Call n}

theorem reproduced (ok : CodeReferralImage.Checked g) (ticks : c.config.tick = unit digits)
    (ready : Ready c s) (app : Applied d c s x v a r actor id i) :
    Reproduced g.file digits c s x v actor id i := by
  obtain ⟨op,e,ops⟩ := app.payment
  have role : CodeReferralHistory.permitted (attempt x actor id i) := by
    cases i <;> first | rfl | contradiction
  have actions : payment c.config (line s (attempt x actor id i)) = x.inv.ops := by
    rw [ops]
    cases i <;> cases e <;> rfl
  have success : execute g.file digits c.config s (attempt x actor id i) = some v := by
    rw [posted ok ticks ready.2.rows,CodeReferralHistory.execute]
    simp only [role,ite_true]
    exact app.executed
  obtain ⟨_,q,view,seen,state,paid,done⟩ := applied ok success
  exact ⟨success,q,view,seen,state,paid.trans actions,done⟩

variable {p : Population} {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}

theorem atRow (ok : CodeReferralImage.Checked g) (ticks : c.config.tick = unit digits)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (ReferralPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail u w t a req s v r actor id i,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,signed id i)) ∧
      Applied d c s x v a r actor id i ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧
      History c.config v finish ∧
      Exact c a.ticket id r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,signed id i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r (signed id i) ∧
      ReferralPosted.read c a.ticket r = some (id,i) ∧
      Paid c a.ticket s v actor id [row.op] r i ∧
      Reproduced g.file digits c s x v actor id i ∧ x.inv.ops = [row.op] := by
  obtain ⟨l,call,tail,u,w,t,approval,req,pre,post,route,who,j,op,receipt,secure,issued,app,
    entry,exit,later,payload,read,authority,origins,parsed,paid⟩ :=
    CodeReferralSigned.atRow directory accepted codec initial scanned split
  exact ⟨l,call,tail,u,w,t,approval,req,pre,post,route,who,j,op,receipt,secure,issued,app,
    entry,exit,later,payload,read,authority,origins,parsed,paid,
    reproduced ok ticks entry.2.1 app,receipt.inside⟩

end SoraSwap.CodeReferralApproval
