/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoticeSecurity

/-!
One ordered set of signed transaction captures for commits under different
roles. This layer accounts for requests, signer releases and transaction
stamps. Each product supplies its own role and argument checks.
-/
namespace SoraSwap.NoticeWire
open SignerTimeline (Population)
open MultiSigner (Call events ledger)
open NoticeTrace (Entry steps notices consistent)
open PostedHistory (Batch batch)
open CanonicalRequest (Accepted signed)
open RequestSigning.Projection (Network)
open WireList (Capture project)
open TransactionOnce (Book stamp)

variable {n : Nat} {p : Population} {env : SourceBatch.Inputs n}
  {ins : PrincipalAudit.Inputs p} {guard : SettlementPrivacy.Policy}
  {initial : Ledger.State n} {used next : Book} {chain : UInt16} {net : Network}
  {xs l r : List (Entry p n)} {vs : List Capture} {x : Call n}
  {k : Nat} {q : Accepted} {v : Capture}

def bound (xs : List (Entry p n)) (b : Batch n) :=
  b.tag.any fun (key,req) =>
    (events (steps xs)).all (SpendAudit.protectedKey key) &&
      (events (steps xs)).all (SpendAudit.matchesRequest key req)

def review (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs p) (guard : SettlementPrivacy.Policy)
    (initial : Ledger.State n) (used : Book) (xs : List (Entry p n)) (vs : List Capture) :=
  if decide (env.network = net.bytes) && consistent initial xs &&
      SignerAudit.accept env.users (steps xs) &&
      SettlementPrivacy.accept guard ins (events (steps xs)) &&
      (events (steps xs)).all (PrincipalAudit.clean ins) &&
      (notices xs).all (bound xs) &&
      SharedCheck.check p.verification p.sha (SignerAudit.inputs (steps xs)) (notices xs) then
    TransactionReceipt.admitReceipts chain net (project p) used (notices xs) vs
  else none

structure Passed (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs p) (guard : SettlementPrivacy.Policy)
    (initial : Ledger.State n) (used next : Book) (xs : List (Entry p n)) (vs : List Capture) : Prop where
  network : env.network = net.bytes
  status : consistent initial xs = true
  timed : MultiSigner.Timed env.users (steps xs)
  privacy : SettlementPrivacy.accept guard ins (events (steps xs)) = true
  clean : ∀ e ∈ events (steps xs), PrincipalAudit.clean ins e = true
  released : ∀ b ∈ notices xs, bound xs b = true
  shared : SharedCheck.Passed p.verification p.sha (SignerAudit.inputs (steps xs)) (notices xs)
  reserved : TransactionReceipt.admitReceipts chain net (project p) used (notices xs) vs = some next

theorem accepted : review chain net env ins guard initial used xs vs = some next ↔
    Passed chain net env ins guard initial used next xs vs := by
  unfold review
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,SignerAudit.accept_iff,List.all_eq_true,
      SharedCheck.check_iff] at ok
    obtain ⟨⟨⟨⟨⟨⟨net,status⟩,timed⟩,privacy⟩,clean⟩,sent⟩,shared⟩ := ok
    exact ⟨fun wire => ⟨net,status,timed,privacy,clean,sent,shared,wire⟩,fun h => h.reserved⟩
  · rename_i no
    simp only [Bool.and_eq_true,decide_eq_true_eq,SignerAudit.accept_iff,List.all_eq_true,
      SharedCheck.check_iff] at no
    exact ⟨fun h => (nomatch h),fun h =>
      (no ⟨⟨⟨⟨⟨⟨h.network,h.status⟩,h.timed⟩,h.privacy⟩,h.clean⟩,h.released⟩,h.shared⟩).elim⟩

def Delivery (p : Population) (ins : PrincipalAudit.Inputs p) (guard : SettlementPrivacy.Policy)
    (used next : Book) (xs l r : List (Entry p n)) (vs : List Capture)
    (out : Ledger.State n) (k : Nat) (q : Accepted) (v : Capture) :=
  ∃ d sig,
    vs[(notices l).length]? = some v ∧ v.body = q.val.body ∧
    stamp PayloadHash.digest v ∉ used ∧ stamp PayloadHash.digest v ∈ next ∧
    PrincipalFrame.Released (steps l) ins k q v d sig ∧
    CredentialBinding.Confirmed guard.derive d.sent sig ∧
    SharedSafety.Secure (steps xs) (steps l) (steps r) out k q ∧
    PrincipalPrivacy.Protected guard.toSelection (events (steps xs)) v.body ∧
    (∀ part, List.IsInfix part v.body → ∀ view, CurlRelease.Reading part view →
      PrincipalPrivacy.Hidden (p.secret k) view) ∧
    ∀ b ∈ notices r, ∀ j req, b.tag = some (j,req) → p.verification j = p.verification k →
      req ≠ q.val ∧ signed (p.sha j) req ≠ signed (p.sha k) q.val

theorem delivered (h : Passed chain net env ins guard initial used next xs vs)
    (codec : ∀ j, p.fields j = BodyCodec.decode)
    (loc : xs = l ++ .invoke x true :: r) (tag : x.tag = some (k,q))
    (capture : vs[(notices l).length]? = some v) :
    ∃ out, Ledger.run x.inv.auth (ledger initial (steps l)) x.inv.ops = some out ∧
      Delivery p ins guard used next xs l r vs out k q v := by
  obtain ⟨_,out,ran,tail⟩ := NoticeTrace.occurrence h.status loc
  have hit := NoticeAudit.slot loc
  have one := h.released _ (List.mem_of_getElem? hit)
  simp only [bound,batch,tag,Option.map_some,Option.any_some,Bool.and_eq_true,
    List.all_eq_true] at one
  have split : steps xs = steps l ++ .invoke x :: steps r := by simp [loc,steps]
  have origin := SpendAudit.originOf h.timed one.1 one.2 split tag
  have includeLeft : events (steps l) ⊆ events (steps xs) := by
    rw [show events (steps xs) = events (steps l) ++ events (steps r) by simp [split,events]]
    exact List.subset_append_left _ _
  have src := NoticeSecurity.source origin includeLeft h.clean
  obtain ⟨verified,_,reserved⟩ := TransactionReceipt.accepted.mp h.reserved
  obtain ⟨record,atIndex,item⟩ := WireList.atIndex verified hit
  cases Option.some.inj (atIndex.symm.trans capture)
  have marked : (batch x).tag = some (k,q.val) := by simp [batch,tag]
  obtain ⟨body,checked⟩ := (WireList.tagged marked).mp item
  obtain ⟨d,sig,proof⟩ := PrincipalFrame.release (codec _) src body checked
  have seen := includeLeft proof.prior
  have same : v.body = d.sent.wire.body := by rw [← body,proof.request]; rfl
  have screened : PrincipalPrivacy.Protected guard.toSelection (events (steps xs)) v.body :=
    PrincipalPrivacy.browser (SettlementPrivacy.screened h.privacy) seen _
      (by rw [same]; simp [PrincipalPrivacy.visible])
  have active : CredentialBinding.Uses (events (steps xs)) k := .inl ⟨.browser d,seen⟩
  have mem := List.mem_of_getElem? capture
  obtain ⟨saved,fresh⟩ := TransactionOnce.accepted.mp reserved
  have included := List.mem_map_of_mem (f := stamp PayloadHash.digest) mem
  rw [saved] at fresh
  exact ⟨out,ran,d,sig,capture,body.symm,
    fun old => (List.nodup_append.mp fresh).2.2 _ old _ included rfl,
    by rw [saved]; exact List.mem_append_right _ included,proof,
    CredentialBinding.browser (SettlementPrivacy.credentials h.privacy) seen proof.authorized,
    NoticeSecurity.secureBy h.privacy h.shared loc tag tail origin,screened,
    fun part contained view read => (screened part contained view read).1 k (.inl active),
    fun _ later _ _ other => NoticeAudit.sharedUnused h.shared loc tag later other⟩

end SoraSwap.NoticeWire
