/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaFinality
import SoraSwap.RedemptionPosted
import SoraSwap.WriterKey

/-!
A redemption journal row, the enclosing approved batch, and the
earliest releasing browser profile under the shared-credential model.
Replay the very same call on an extracted image at the posted height.
-/
namespace SoraSwap.CodeRwaApproval
open CodePolicy (Loaded)
open CodeRwaSelect (Accurate Encoding method)
open CodeRwaCommit (run execute posted result)
open CodeRwaBatch (preview)
open Redemption (Action)
open RedemptionPosted (Manager Route Applied At Ready)
open AssetPermit (Approval)
open MultiSigner (Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Accepted)

variable {n m : Nat} {p : Population} {d : Policy n} {c : Manager n m}
  {g : Loaded} {s v start finish : RedemptionPosted.State n m} {x : MultiSigner.Call n}
  {a : Approval n} {r : Route} {actor : Fin n} {op : Action m}

theorem entryName (app : Applied d c s x v a r actor op) :
    x.inv.entry.name = CodeRwaBlocks.owner ++ "." ++ (method op).name := by
  rw [app.entry]
  have h := app.fields
  cases r <;> cases op <;> first | rfl | contradiction

theorem reproduced (ok : CodeRwaImage.Checked g) (app : Applied d c s x v a r actor op)
    {z : Encoding} (plain : CodeRwaSelect.Plain op) (layout : Accurate z c.config s.book) :
    run g.file z c.config x.inv.auth s.book actor v.slot op = some (v.book,result s.book op) ∧
    ∃ proposal, preview g.file z c.config s.book actor v.slot op = some proposal ∧
      proposal.ops = x.inv.ops := by
  have paid : execute g.file z c.config x.inv.auth s.book actor v.slot op = some v.book :=
    (posted ok plain layout).trans app.executed
  obtain ⟨proposal,pre,pay,_⟩ := CodeRwaCommit.applied ok plain layout paid
  exact ⟨by rw [CodeRwaCommit.returned ok plain layout,app.executed]; rfl,
    proposal,pre,pay.trans app.payment.symm⟩

variable {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}

theorem atRow (ok : CodeRwaImage.Checked g)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (RedemptionPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor op,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery) ∧
      Applied d c s x v a r actor op ∧ At c start s (ledger start.ledger l) ∧
      At c start v t ∧ RedemptionPosted.History c v finish ∧
      row.entry.name = CodeRwaBlocks.owner ++ "." ++ (method op).name ∧
      (∀ z, CodeRwaSelect.Plain op → Accurate z c.config s.book →
        run g.file z c.config x.inv.auth s.book actor v.slot op = some (v.book,result s.book op) ∧
        ∃ proposal, preview g.file z c.config s.book actor v.slot op = some proposal ∧
          proposal.ops = left ++ row.op :: right) := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,signed⟩ :=
    WriterKey.atRow directory accepted codec split
  have audit := RedemptionPosted.verified initial scanned
  obtain ⟨pre,post,other,route,who,input,_,_,_,entry,exit,app,later⟩ :=
    audit.each l call tail t receipt.history receipt.completed (by simp [receipt.inside])
  have same := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj same
  refine ⟨l,call,tail,left,right,u,w,t,_,req,pre,post,route,who,input,receipt,secure,
    signed,app,entry,exit,later,?_,?_⟩
  · rw [receipt.entry,entryName app]
  · intro z plain layout
    rw [← receipt.inside]
    exact reproduced ok app plain layout

end SoraSwap.CodeRwaApproval
