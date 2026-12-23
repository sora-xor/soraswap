/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterBody

/-!
For every nonempty committed call in an accepted typed effect audit,
recover the application request directly from the HTTP body, including
the ABI signature, all arguments and exact deployed address. Match that
same value against a preceding browser preparation.
-/
namespace SoraSwap.WriterAudit
open PostedHistory (Policy Approved batch)
open WriterBody (input decode Released)
open MultiSigner (Step Call ledger)
open SignerTimeline (Population)
open Ledger (State)

variable {n : Nat} {p : Population} {d : Policy n} {x : Call n} {s t : State n}
  {xs l r : List (Step p n)} {allow : EffectAudit.Permits n}

def permits (d : Policy n) :=
  AssetPermit.permits d.network d.users AssetSignatures.all d.resolve d.approvals

theorem timed (ok : EffectAudit.accept d.users s xs allow = true) :
    MultiSigner.Timed d.users xs := by
  simp only [EffectAudit.accept,EffectAudit.replay,SignerAudit.replay_eq,SignerAudit.accept_iff,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1

theorem approved (ok : EffectAudit.accept d.users s xs (permits d) = true)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (split : xs = l ++ .invoke x :: r) (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) :
    ∃ a, Approved d (batch x) a := by
  obtain ⟨k,req,tag,checked,_⟩ := EffectAudit.atCall ok split ran active
  obtain ⟨a,issued⟩ := AssetPermit.permits_iff.mp checked
  obtain ⟨_,_,_,addr,contract,method,_,_,target,entry,resolve,name⟩ :=
    timed (d := d) ok l x r split k req tag
  obtain ⟨_,key,request⟩ := issued.record
  have valid := issued.valid
  have fields : a.ticket.fields = (p.context k).fields req.val.body := by
    rw [AssetIntent.Ticket.fields,request,← codec]; rfl
  have address := Option.some.inj (valid.address.symm.trans (by rw [fields]; exact target))
  have route := Option.some.inj (valid.entry.symm.trans (by rw [fields]; exact entry))
  have same := Option.some.inj (valid.resolver.symm.trans (by rw [key,address]; exact resolve))
  exact ⟨a,k,req.val,by simp [batch,tag],by
    change a.ticket.signature.root = x.inv.entry.name
    rw [valid.name,AssetIntent.Ticket.root,same,route,name],issued⟩

theorem released (ok : EffectAudit.accept d.users s xs (permits d) = true)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (split : xs = l ++ .invoke x :: r) (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) :
    ∃ a req, Approved d (batch x) a ∧
      x.tag = some (a.ticket.key,req) ∧ a.ticket.request = req.val ∧
      a.ticket.signature.root = x.inv.entry.name ∧
      decode d.users a.ticket.key req.val.body = some (input a.ticket) ∧
      Released d.users l a.ticket.key req (input a.ticket) ∧
      ∀ j, ¬ SignerTimeline.Before (MultiSigner.events xs) j (.key a.ticket.key) := by
  obtain ⟨a,app⟩ := approved ok codec split ran active
  obtain ⟨req,tag,body,entry,read⟩ := WriterBody.recovered app
  obtain ⟨k,request,tag',_,origin,hidden⟩ := EffectAudit.atCall ok split ran active
  obtain ⟨keyEq,reqEq⟩ := Prod.mk.inj (Option.some.inj (tag'.symm.trans tag))
  subst k request
  obtain ⟨sig,delivery,left,right,whereAt,_,same,bound,_⟩ := origin
  refine ⟨a,req,app,tag,body,entry,read,⟨delivery,sig,by rw [whereAt]; simp,same,bound,?_⟩,hidden⟩
  have fields : BodyCodec.decode req.val.body = (p.context a.ticket.key).fields delivery.sent.req.body := by
    rw [same,← codec]; rfl
  simp only [decode,fields,bound.authority,bound.address,bound.entry,bound.payload] at read
  exact read

end SoraSwap.WriterAudit
