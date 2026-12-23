/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoticeAudit

/-!
Bind each committed call to its signed source request, prior browser
delivery and exact transaction capture at the same ordinal. Empty
commits participate in both the request and signed-message replay checks.
-/
namespace SoraSwap.NoticeSecurity
open NoticeAudit (Passed allowed reserve slot cleared no_reuse)
open NoticeTrace (Entry steps notices consistent)
open MultiSigner (Call events ledger)
open PostedHistory (Batch batch)
open PrincipalCheckpoint (Checkpoint Payment)
open WireList (Capture project)
open RequestSigning.Projection (Network)
open SignerTimeline (Population)
open CanonicalRequest (Accepted signed)

variable {n : Nat} {p : Population} {env : SourceBatch.Inputs n}
  {ins : PrincipalAudit.Inputs p} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {chain : UInt16} {net : Network}
  {xs l r : List (Entry p n)} {vs : List Capture} {x : Call n}
  {k : Nat} {q : Accepted} {out : Ledger.State n}


def Linked (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs p) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs l r : List (Entry p n)) (vs : List Capture)
    (x : Call n) (out : Ledger.State n) :=
  ∃ k q ticket rule v limit d sig,
    x.tag = some (k,q) ∧ SourceValidity.Result env k q.val x.inv.ops ticket rule ∧
    SourceAudit.calculate env (k,q.val) = some (batch x) ∧
    Payment chain net p start last vs (notices l).length (batch x) k v limit ∧
    limit.request = q.val ∧ PrincipalFrame.Released (steps l) ins k q v d sig ∧
    CredentialBinding.Confirmed guard.derive d.sent sig ∧
    PrincipalPrivacy.Protected guard.toSelection (events (steps xs)) v.body ∧
    SharedSafety.Secure (steps xs) (steps l) (steps r) out k q

theorem secureBy
    (privacy : SettlementPrivacy.accept guard ins (events (steps xs)) = true)
    (shared : SharedCheck.Passed p.verification p.sha (SignerAudit.inputs (steps xs)) (notices xs))
    (loc : xs = l ++ .invoke x true :: r) (tag : x.tag = some (k,q))
    (tail : consistent out r = true) (origin : SpendAudit.Origin k (steps l) q) :
    SharedSafety.Secure (steps xs) (steps l) (steps r) out k q := by
  have good := NoticeAudit.sharedClear shared (List.mem_of_getElem? (slot loc)) tag
  have subset : events (steps l) ⊆ events (steps xs) := by
    rw [show events (steps xs) = events (steps l) ++ events (steps r) by simp [loc,steps,events]]
    exact List.subset_append_left _ _
  have current : SharedSafety.Active (events (steps xs)) k := by
    obtain ⟨_,d,left,right,eq,_⟩ := origin
    exact .inr ⟨.browser d,subset (by rw [eq]; simp)⟩
  have directory := CredentialBinding.coherent (SettlementPrivacy.credentials privacy) k current
  refine ⟨good,SharedSafety.protected_key directory good,
    SharedSafety.earliest directory good subset origin,SharedSafety.available directory good,?_⟩
  intro b later j req mark same
  rw [← NoticeTrace.positive tail] at later
  exact NoticeAudit.sharedUnused shared loc tag (List.mem_filter.mp later).1 mark same

theorem secure (h : Passed chain net env ins guard start last xs vs)
    (loc : xs = l ++ .invoke x true :: r) (tag : x.tag = some (k,q))
    (tail : consistent out r = true) (origin : SpendAudit.Origin k (steps l) q) :
    SharedSafety.Secure (steps xs) (steps l) (steps r) out k q := by
  exact secureBy h.privacy h.shared loc tag tail origin

theorem source (origin : SpendAudit.Origin k (steps l) q)
    (includeLeft : events (steps l) ⊆ events (steps xs))
    (clean : ∀ e ∈ events (steps xs), PrincipalAudit.clean ins e = true) :
    PrincipalAudit.Source (steps l) k q ins := by
  obtain ⟨sig,d,left,right,eq,field,same,bound,cut⟩ := origin
  have seen : SignerTimeline.Event.send k (.browser d) ∈ events (steps xs) :=
    includeLeft (by rw [eq]; simp)
  exact ⟨sig,d,left,right,eq,field,same,bound,
    CheckedDebits.protectedSend (run := d.sent) (a := ins k) (clean _ seen) same,cut⟩

theorem linked (h : Passed chain net env ins guard start last xs vs)
    (valid : SourceValidity.Checked env.model.entries env.model.table env.model.functions)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (loc : xs = l ++ .invoke x true :: r) :
    ∃ out, Ledger.run x.inv.auth (ledger start.native.balances (steps l)) x.inv.ops = some out ∧
      Linked chain net env ins guard start last xs l r vs x out := by
  obtain ⟨_,out,ran,tail⟩ := NoticeTrace.occurrence h.status loc
  have place := slot loc
  obtain ⟨i,v,limit,payment⟩ := reserve h place
  have one := h.approvals _ (List.mem_of_getElem? place)
  obtain ⟨k,q,tag⟩ : ∃ k q, x.tag = some (k,q) := by
    cases tag : x.tag with
    | none => simp [allowed,batch,tag] at one
    | some key => exact ⟨_,_,rfl⟩
  simp only [allowed,batch,tag,Option.map_some,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,Option.any_eq_true] at one
  obtain ⟨⟨⟨protect,matchesReq⟩,predict⟩,restored,read,root⟩ := one
  have split : steps xs = steps l ++ .invoke x :: steps r := by simp [loc,steps]
  have origin := SpendAudit.originOf h.timed protect matchesReq split tag
  have includeLeft : events (steps l) ⊆ events (steps xs) := by
    rw [split,show events (steps l ++ .invoke x :: steps r) = events (steps l) ++ events (steps r) by simp [events]]
    exact List.subset_append_left _ _
  have src := source origin includeLeft h.clean
  have marked := payment.tag
  simp only [batch,tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at marked
  obtain ⟨rfl,eq⟩ := marked
  have wire := payment.checked
  rw [payment.signer,← eq] at wire
  obtain ⟨d,sig,delivery⟩ := PrincipalFrame.release (codec _) src
    ((congrArg CanonicalRequest.Request.body eq).trans payment.body) wire
  have seen := includeLeft delivery.prior
  have same : v.body = d.sent.wire.body := by
    rw [← payment.body,← eq,delivery.request]; rfl
  obtain ⟨ticket,rule,result⟩ := valid env rfl rfl rfl _ _ _ predict
  refine ⟨out,ran,_,q,ticket,rule,v,limit,d,sig,tag,result,?_,payment,eq.symm,delivery,
    CredentialBinding.browser (SettlementPrivacy.credentials h.privacy) seen delivery.authorized,
    PrincipalPrivacy.browser (SettlementPrivacy.screened h.privacy) seen _
      (by rw [same]; simp [PrincipalPrivacy.visible]),secure h loc tag tail origin⟩
  simp [SourceAudit.calculate,read,predict,root,batch,tag]

theorem protectedUsers (h : Passed chain net env ins guard start last xs vs) :
    CredentialGuard.Secure CredentialGuard.allUsers (events (steps xs)) ∧
    ∀ e ∈ events (steps xs), ∀ b ∈ PrincipalPrivacy.outputs ins e,
      PrincipalPrivacy.Protected guard.toSelection (events (steps xs)) b := by
  exact ⟨(CredentialBinding.accept_iff.mp (SettlementPrivacy.credentials h.privacy)).1,
    fun _ seen _ => SettlementPrivacy.publicData h.privacy seen⟩

end SoraSwap.NoticeSecurity
