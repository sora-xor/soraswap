/- SPDX-License-Identifier: Apache-2.0 -/
import NativeIntent
import NativeCompactExample
import SoraSwap.AssetSignatures

/-! Synthetic Ed25519 owner, generated cover ABI, scaled amount from
    the submitted payload and a single configured reserve destination. -/
namespace SoraSwap.NativeIntent.Reserve
open NativePolicyExample (opening pay rows)
open NativeDisclosureExample (receipt)
open NativeOwnerPayment (users history allow accepted encoding protect)
open NativeOwnerDelivery (delivery account)
open PermitFunding (people payment)
open NativeScaleExamples (m)
open SignedFunding (start root unit)
open NativeFunding (transfer)
open NativeCompact.Reserve (exposed other)
open AssetAccess (Entry)
open AssetPath (Rule Certified)
open AssetSignatures (all)
open AssetPermit (permits)
open CanonicalRequest (Request)

def request := (accepted delivery).val
def ticket : AssetIntent.Ticket :=
  ⟨0,request,SignedExample.address,"cover.policy_manager",SignedExample.method,
    ⟨root,[⟨"amount",.quantity⟩]⟩,[("amount","1")]⟩
def approval : AssetPermit.Approval 2 :=
  ⟨ticket,[.transfer (.fixed 7) .authority (.fixed 1) (.param "amount")]⟩
def forAccount (who : String) : AssetInstruction.Resolution 2 :=
  ⟨fun s => if s = who then some 0 else none,fun _ => none,
    { imported := fun _ _ => none
      accountAt := fun addr key =>
        if addr = SignedExample.address ∧ key = "CoverAccount" then some 1 else none
      assetAt := fun addr key =>
        if addr = SignedExample.address ∧ key = "CoverSettlementAsset" then some 7 else none
      subject := fun _ => none
      mapAt := fun _ _ _ => none
      observed := fun _ _ _ _ => none
      scale := m.scale
      amountAt := fun _ _ _ _ _ => none }⟩
def resolver := forAccount account

theorem valid : AssetIntent.Valid request.network users all ticket := by
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted delivery
  obtain ⟨method,path,pairs⟩ := bound.evidence.route
  refine ⟨rfl,method,path,pairs,bound.authority,bound.address,?_,bound.entry,?_,rfl,?_,?_⟩
  · change BrowserExample.context.fields delivery.sent.req.body "contract_alias" = none
    rw [bound.evidence.body]
    rfl
  · change (if SignedExample.address = SignedExample.address then some "cover.policy_manager"
      else none) = _
    rw [ite_eq_left rfl]
    rfl
  · decide +kernel
  · change AssetPayload.read _ (BrowserExample.context.fields delivery.sent.req.body "payload") = _
    refine (congrArg (AssetPayload.read ticket.signature) bound.payload).trans ?_
    change AssetPayload.read ticket.signature (some SignedExample.arguments) = some ticket.args
    decide +kernel

theorem compiled : AssetPermit.compile request.network users all resolver approval = some [payment] := by
  apply AssetPermit.compile_iff.mpr
  refine ⟨valid,[("amount",.quantity unit)],?_,?_⟩
  · change AssetValues.decode [("amount","1")] [⟨"amount",.quantity⟩] = _
    decide +kernel
  · have actor : resolver.account (users approval.ticket.key).account = some 0 := by
      have self (s : String) : (forAccount s).account s = some 0 := by
        simp [forAccount]
      exact self account
    simp only [approval,List.mapM_cons,AssetInstruction.issue,AssetInstruction.Account.get,
      AssetInstruction.Asset.get] at actor ⊢
    rw [actor]
    rfl

private theorem same (q r : Request) :
    (q.network = r.network ∧ q.method = r.method ∧ q.path = r.path ∧ q.pairs = r.pairs ∧
     q.body = r.body ∧ q.timestamp = r.timestamp ∧ q.nonce = r.nonce) ↔ q = r := by
  cases q; cases r; simp

def approved := permits request.network users all resolver [approval]

theorem exact_book : approved = allow (accepted delivery) := by
  funext k q
  simp only [approved,permits,List.filter_cons,List.filter_nil,AssetPermit.matchesRequest,
    decide_eq_true_eq,allow,same]
  have agree : (approval.ticket.key = k ∧ approval.ticket.request = q) ↔
      (k = 0 ∧ q = (accepted delivery).val) := and_congr eq_comm eq_comm
  simp only [agree]
  by_cases h : k = 0 ∧ q = (accepted delivery).val
  · simp only [ite_eq_left h]
    exact compiled
  · simp only [ite_eq_right h]


def run (table : List Rule) (chain : UInt16) (x : NativeDisclosure.Receipt 2) :=
  NativeCompact.produce table true (NativeDisclosure.verifier people) users approved
    chain encoding protect m x

def Example (entries : List Entry) (table : List Rule) : Prop :=
  ∃ e ∈ entries, e.name = root ∧
    AssetPath.internal table start (MultiSigner.invocations (history e delivery)) = true ∧
    ∃ out, run table 369 (receipt e) = some out ∧
      (∀ r, run table 369 (other r (receipt e)) = some out) ∧
      run table 369 (exposed (receipt e)) = none ∧
      (∀ chain, chain ≠ 369 → run table chain (receipt e) = none) ∧
      NativeCompact.inspect table out = true ∧
      Linked entries table all request.network users resolver [approval] start
        (history e delivery) 369 encoding protect m [] transfer [] ∧
      ∃ v, NativePhysical.Located opening [pay] rows v [] transfer [] ∧
        NativeCompact.reconstruct opening.numeric.ledger out = .ok v.numeric.ledger

theorem accepted_payment {entries : List Entry} {table : List Rule}
    (checked : AssetAccess.approved entries) (cert : Certified entries table)
    (abi : AssetABI.Complete entries all)
    (found : NativePath.Reserve.present table = true) : Example entries table := by
  obtain ⟨e,mem,name,host,out,made,_,_,_,extra,denied,wrong,_⟩ :=
    NativeCompact.Reserve.accepted_payment checked cert found
  have eq : run = NativeCompact.Reserve.run := by
    funext t c x
    rw [run,exact_book]
    rfl
  have same : MultiSigner.invocations (history e delivery) =
      MultiSigner.invocations (PermitFunding.history e) :=
    Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  obtain ⟨v,exec,_⟩ := NativePolicyExample.executed
  rw [← eq] at made extra denied wrong
  have result := verified checked cert abi request.network users resolver [approval] start
    (history e delivery) 369 encoding protect m opening [pay] rows v out
    (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe
    (by rw [same]; exact NativeFunding.budget e) (NativePhysical.fixed exec) (by rw [host]; exact made)
  obtain ⟨inspect,groups,stored,_,each⟩ := result
  rw [groups] at each
  obtain ⟨located,linked⟩ := each [] transfer [] rfl (by decide +kernel)
  exact ⟨e,mem,name,host,out,made,extra,denied,wrong,inspect,linked,v,located,stored⟩

end SoraSwap.NativeIntent.Reserve
