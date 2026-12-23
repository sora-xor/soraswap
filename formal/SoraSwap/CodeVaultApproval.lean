/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultHistory
import SoraSwap.VaultPosted
import SoraSwap.WriterKey

/-!
A vault-manager journal row, the enclosing approved batch, and the
earliest releasing browser profile under the shared-credential model.
Replay the very same call on an extracted image at the posted height.
-/
namespace SoraSwap.CodeVaultApproval
open CodePolicy (Loaded)
open CodeVaultIndex (Book Index)
open CodeVaultSelect (Accurate Encoding canonical action)
open CodeVaultCommit (execute posted)
open CodeVaultBatch (preview ops)
open VaultExecution (Call)
open VaultPosted (Manager Route Applied At Ready)
open AssetPermit (Approval)
open MultiSigner (Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Accepted)

variable {n m : Nat} {p : Population} {d : Policy n} {c : Manager n m}
  {g : Loaded} {s v start finish : Vault.State n m} {x : MultiSigner.Call n}
  {a : Approval n} {r : Route} {actor : Fin n} {op : Call m} {e : Vault.Event n m}

def timed (c : Manager n m) (s : Vault.State n m) (a : Approval n) : Vault.State n m :=
  {s with slot := c.now a.ticket}

theorem method (app : Applied d c s x v a r actor op e) :
    x.inv.entry.name = CodeVaultBlocks.owner ++ "." ++ (action op).name := by
  rw [app.entry]
  have h := app.fields
  cases r <;> cases op <;> first | rfl | contradiction

theorem accurate (app : Applied d c s x v a r actor op e)
    (valid : VaultRelease.Valid c.config s) :
    Accurate (canonical c.config) c.config (timed c s a) := by
  have step : Vault.Step c.config x.inv.auth s (.advance (c.now a.ticket)) (timed c s a) :=
    .advance _ _ app.monotone
  exact CodeVaultSelect.represented (valid.step step).sound

theorem reproduced (ok : CodeVaultImage.Checked g) (app : Applied d c s x v a r actor op e)
    {z : Encoding} (layout : Accurate z c.config (timed c s a)) (idx : Index m) :
    execute g.file z c.config x.inv.auth ⟨timed c s a,idx⟩ actor op =
      some (e,⟨v,CodeVaultIndex.update idx e⟩) ∧
    ops (preview g.file z c.config ⟨timed c s a,idx⟩ actor op) = x.inv.ops := by
  have run : execute g.file z c.config x.inv.auth ⟨timed c s a,idx⟩ actor op =
      some (e,⟨v,CodeVaultIndex.update idx e⟩) := by
    rw [posted ok (b := ⟨timed c s a,idx⟩) layout,CodeVaultIndex.projection]
    exact ⟨app.executed,rfl⟩
  exact ⟨run,(CodeVaultCommit.success ok layout run).1.trans app.payments.symm⟩

variable {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}

theorem atRow (ok : CodeVaultImage.Checked g)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (VaultPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor op e,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery) ∧
      Applied d c s x v a r actor op e ∧ At c start s (ledger start.ledger l) ∧
      At c start v t ∧ VaultRelease.Later c.config v finish ∧
      row.entry.name = CodeVaultBlocks.owner ++ "." ++ (action op).name ∧
      (∀ idx : Index m,
        execute g.file (canonical c.config) c.config x.inv.auth ⟨timed c s a,idx⟩ actor op =
          some (e,⟨v,CodeVaultIndex.update idx e⟩) ∧
        ops (preview g.file (canonical c.config) c.config ⟨timed c s a,idx⟩ actor op) =
          left ++ row.op :: right) := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,signed⟩ :=
    WriterKey.atRow directory accepted codec split
  have audit := VaultPosted.verified initial scanned
  obtain ⟨pre,post,other,route,who,input,event,_,_,_,entry,exit,app,later⟩ :=
    audit.each l call tail t receipt.history receipt.completed (by simp [receipt.inside])
  have same := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj same
  refine ⟨l,call,tail,left,right,u,w,t,_,req,pre,post,route,who,input,event,receipt,secure,
    signed,app,entry,exit,later,?_,?_⟩
  · rw [receipt.entry,method app]
  · intro idx
    rw [← receipt.inside]
    exact reproduced ok app (accurate app entry.2.1.1) idx

end SoraSwap.CodeVaultApproval
