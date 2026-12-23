/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalReplay
import SoraSwap.SourceValidity

/-! Use requests and independently supplied source evidence as the effect
policy. No order or amount is obtained from the candidate payment list. -/
namespace SoraSwap.PrincipalSource
open PrincipalLimits (Ticket run)
open SourceBatch (Inputs predict)
open PostedHistory (Batch batch posted)
open SourceReplay (requests)
open MultiSigner (Step Call ledger invocations)
open SignerTimeline (Population)
open Ledger (State)
open CanonicalRequest (Accepted)

variable {n : Nat} {p : Population} {s t : State n} {env : Inputs n}
    {book unused : List (Ticket n)} {xs l r : List (Step p n)}
    {x : Call n} {inputs : PrincipalAudit.Inputs p} {k : Nat} {q : Accepted}

def accept (env : Inputs n) (s : State n) (xs : List (Step p n))
    (inputs : PrincipalAudit.Inputs p) (book : List (Ticket n)) :=
  PrincipalAudit.accept env.users s xs (predict env) inputs book

theorem policy (ok : accept env s xs inputs book = true) :
    EffectAudit.accept env.users s xs (predict env) = true :=
  (PrincipalAudit.accepted.mp ok).2.1

theorem routed (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : accept env s xs inputs book = true)
    (loc : xs = l ++ .invoke x :: r) (tag : x.tag = some (k,q))
    (price : predict env k q.val = some x.inv.ops) :
    SourceAudit.calculate env (k,q.val) = some (batch x) := by
  obtain ⟨ticket,rule,details⟩ := SourceValidity.iff_parsed.mp price
  obtain ⟨key,request,_⟩ := SourceDirectory.recovered details.restored
  obtain ⟨_,_,_,addr,contract,method,_,_,target,entry,resolve,name⟩ :=
    WriterAudit.timed (d := ⟨env.network,env.users,env.resolve,[]⟩) (policy ok) l x r loc k q tag
  have fields : ticket.fields = (p.context k).fields q.val.body := by
    rw [AssetIntent.Ticket.fields,request,← codec]; rfl
  have valid := details.valid
  have address := Option.some.inj (valid.address.symm.trans (by rw [fields]; exact target))
  have route := Option.some.inj (valid.entry.symm.trans (by rw [fields]; exact entry))
  have same := Option.some.inj (valid.resolver.symm.trans (by rw [key,address]; exact resolve))
  have root : ticket.signature.root = x.inv.entry.name := by
    rw [valid.name,AssetIntent.Ticket.root,same,route,name]
  simp only [SourceAudit.calculate,details.restored,price,Option.bind_eq_bind,Option.bind_some,
    batch,root,tag,Option.map_some]
  rfl

theorem agrees (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : accept env s xs inputs book = true) {b : Batch n} (hit : b ∈ posted s xs) :
    SourceAudit.Agrees env b := by
  obtain ⟨l,x,r,t,loc,rfl,ran,active⟩ := EdHistory.occurrence hit
  obtain ⟨k,q,tag,price,_⟩ := EffectAudit.atCall (policy ok) loc ran active
  exact ⟨k,q.val,by simp [batch,tag],price,routed codec ok loc tag price⟩

theorem source (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : accept env s xs inputs book = true) :
    SourceCertificate.Result env s xs := by
  have each := fun b (hit : b ∈ posted s xs) => agrees codec ok hit
  have batches := SourceAudit.ordered each
  have seen := PostedBook.observed (policy ok) (fun _ => true)
  have keep : (posted s xs).filter (fun _ => true) = posted s xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [PostedBook.used,keep] at seen
  have rebuilt : SourceReplay.Rebuilt env s xs := by
    refine ⟨batches,?_,policy ok,seen.1,seen.2⟩
    simp only [SourceReplay.replay,requests,batches,Option.bind_eq_bind,Option.bind_some,
      SourceReplay.projection]
    exact AssetReplay.reconstruct s (invocations xs)
  exact ⟨rebuilt,each,SourceBudget.balances rebuilt,
    SourceBudget.exact rebuilt,SourceBudget.split rebuilt⟩

structure Result (env : Inputs n) (s : State n) (xs : List (Step p n))
    (inputs : PrincipalAudit.Inputs p) (book unused : List (Ticket n)) : Prop where
  audit : PrincipalAudit.Verified env.model.entries env.users s xs (predict env) inputs book unused
  calculated : SourceCertificate.Result env s xs
  replay : PrincipalReplay.replay env p.verification s book (requests s xs) =
    some (ledger s xs,unused)
  calls : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ k q ticket rule, PrincipalAudit.Receipt xs l r x s t k q (predict env) inputs book unused ∧
      SourceValidity.Result env k q.val x.inv.ops ticket rule ∧
      SourceAudit.calculate env (k,q.val) = some (batch x)

theorem sound (approved : AssetAccess.approved env.model.entries = true)
    (valid : SourceValidity.Checked env.model.entries env.model.table env.model.functions)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (mapped : AssetTrace.Mapped env.model.entries (invocations xs))
    (ok : accept env s xs inputs book = true)
    (pass : run p.verification book (posted s xs) = some unused) :
    Result env s xs inputs book unused := by
  have audit := PrincipalAudit.sound approved mapped ok pass
  have rebuilt := source codec ok
  refine ⟨audit,rebuilt,(PrincipalReplay.exact rebuilt).mpr ⟨rfl,pass⟩,?_⟩
  intro l x r t loc ran active
  obtain ⟨k,q,h⟩ := audit.receipts l x r t loc ran active
  obtain ⟨ticket,rule,proof⟩ := valid env rfl rfl rfl k q.val x.inv.ops h.ordered
  exact ⟨k,q,ticket,rule,h,proof,routed codec ok loc h.tagged h.ordered⟩

theorem transfer {d : PostedHistory.Policy n} {m : WriterAmounts.Model n}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}
    (review : SourceAudit.Reviewed d m ticks s xs)
    (ok : PrincipalAudit.accept d.users s xs (WriterAudit.permits d) inputs book = true) :
    accept (SourceAudit.fromModel d m ticks) s xs inputs book = true := by
  obtain ⟨shared,_,safe,paid⟩ := PrincipalAudit.accepted.mp ok
  exact PrincipalAudit.accepted.mpr ⟨shared,SourceAudit.rechecked review,safe,paid⟩

end SoraSwap.PrincipalSource
