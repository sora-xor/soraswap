/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorSigned
import SoraSwap.CodeOperatorBatch

/-! Reproduce each payment from its own signed request and pre-state.
None of the four routes needs a precision lookup in the image. -/
namespace SoraSwap.CodeOperatorApproval
open OperatorPosted (Manager State Route Applied Ready At Segment context)
open OperatorExecution (Result Task)
open CodeOperatorCommit (proposal execute applied posted Compatible save)
open CodeOperatorHistory (Attempt payments)
open CodeOperatorSelect (Registry input)
open CodeOperatorSigned (signed prepare decode Exact Origins Paid)
open MultiSigner (Step Row ledger journal events)
open SignerTimeline (Population)
open CodePolicy (Loaded)

variable {n m : Nat}

def attempt (c : Manager n m) (a : AssetPermit.Approval n) (x : MultiSigner.Call n)
    (actor : Fin n) (id : Fin m) (i : Task) : Attempt n m :=
  ⟨context c a.ticket actor x.inv.auth,.act id i⟩

def Reproduced (file : CodeImage.File) (assets : Registry) (c : Manager n m)
    (s : State n m) (x : MultiSigner.Call n) (v : State n m) (a : AssetPermit.Approval n)
    (actor : Fin n) (id : Fin m) (i : Task) (out : Result n m) :=
  let b := attempt c a x actor id i
  execute file assets b.ctx s.book b.call = some out ∧ out.state = v.book ∧
    ∃ q, CodeOperatorRuntime.preview file (input assets b.ctx s.book b.call) = some q ∧
      proposal file assets b.ctx s.book b.call = some q ∧ payments q.flow = x.inv.ops ∧
      save s.book b.call q v.ledger = some out ∧
      Ledger.run x.inv.auth s.ledger (payments q.flow) = some v.ledger

variable {g : Loaded} {assets : Registry} {c : Manager n m} {actor : Fin n} {r : Route}
  {i : Task} {id : Fin m} {d : PostedHistory.Policy n} {a : AssetPermit.Approval n}
  {s v start finish : State n m} {x : MultiSigner.Call n} {out : Result n m}

theorem reproduced (ok : CodeOperatorImage.Checked g)
    (app : Applied d c s x v a r actor id i out) :
    Reproduced g.file assets c s x v a actor id i out := by
  have agree : Compatible assets c.tick s.book (.act id i) := by
    have h := app.fields
    cases i <;> first | trivial | cases r <;> contradiction
  have success : execute g.file assets (context c a.ticket actor x.inv.auth) s.book (.act id i) =
      some out := (posted ok agree).trans app.executed
  obtain ⟨_,q,view,seen,flow,_,_,_,saved⟩ := applied ok agree success
  have paid : payments q.flow = x.inv.ops := by
    rw [flow,app.payments]
    cases out.receipt.flow <;> rfl
  have ran := CodeOperatorHistory.posted app.executed
  rw [app.result]
  exact ⟨success,rfl,q,view,seen,paid,saved,by rw [flow]; exact ran⟩

variable {p : Population} {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}

theorem atRow (ok : CodeOperatorImage.Checked g) (assets : Registry)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (OperatorPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail u w t a req s v r actor id i out,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,signed id i)) ∧
      Applied d c s x v a r actor id i out ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧
      (∃ rs, Segment c v finish rs) ∧
      Exact c a.ticket id r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,signed id i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r (signed id i) ∧
      OperatorPosted.read c a.ticket r = some (id,i) ∧
      Paid c a.ticket s v actor id [row.op] r i ∧
      Reproduced g.file assets c s x v a actor id i out ∧ x.inv.ops = [row.op] := by
  obtain ⟨l,call,tail,u,w,t,approval,req,pre,post,route,who,j,op,result,receipt,secure,issued,app,
    entry,exit,later,payload,read,authority,origins,parsed,paid⟩ :=
    CodeOperatorSigned.atRow directory accepted codec initial scanned split
  exact ⟨l,call,tail,u,w,t,approval,req,pre,post,route,who,j,op,result,receipt,secure,issued,app,
    entry,exit,later,payload,read,authority,origins,parsed,paid,
    reproduced ok app,by simpa using receipt.inside⟩

end SoraSwap.CodeOperatorApproval
