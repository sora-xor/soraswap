/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletSelection

/-! Every positive debit names the public key of the selected wallet,
including when different signer profiles share a key. The whole invocation
is subject to one limit, even when it pays in several installments. -/
namespace SoraSwap.NativeWalletAuthority
open NativeSeries (Settings Block steps requests)
open NativeProgram (Store)
open NativePortfolio (Plan key)
open NativeCompact (Record)
open NativePortfolioProof (events)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open PrivateHistory (Observation)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (AssetKey LedgerEvent)
open NativeOperation (Receipt)
open NativeWallet (paid received volume)
open NativeWalletMovements (project delta keep)
open FundingPlan (Flow)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection} {b : Plan n}
  {pre post : List LedgerEvent} {e : LedgerEvent} {i : Nat}
  {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}

open SharedBudget (gross)
open MultiSigner (ledger)
open PostedHistory (posted batch)
open EdPublic (derive)

theorem included {ops : List (Ledger.Op n)} (member : op ∈ ops) :
    paid (key d b) (d.layout.event op) ≤ gross b.wallet.asset b.wallet.account ops := by
  rw [key,NativeSharedWallet.paid_eq]
  obtain ⟨first,last,split⟩ := List.append_of_mem member
  rw [split,gross,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

theorem charged {l r : List (MultiSigner.Step p n)} {x : MultiSigner.Call n}
    {t : Ledger.State n} {k : Nat} {req : CanonicalRequest.Accepted}
    (funded : SharedSeries.Funded s (steps bs) b.wallet (requests bs))
    (loc : steps bs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (tag : x.tag = some (k,req)) (member : op ∈ x.inv.ops)
    (positive : 0 < paid (key d b) (d.layout.event op)) :
    p.verification k = b.wallet.key ∧ req.val ∈ requests bs ∧
    paid (key d b) (d.layout.event op) ≤ gross b.wallet.asset b.wallet.account x.inv.ops ∧
    gross b.wallet.asset b.wallet.account x.inv.ops ≤ b.wallet.amount req.val := by
  have present : batch x ∈ posted s (steps bs) := by
    rw [PostedHistory.occurrence loc ran (List.ne_nil_of_mem member)]
    exact List.mem_append_right _ List.mem_cons_self
  have le := included (b := b) (d := d) member
  have pos := Nat.lt_of_lt_of_le positive le
  have eq : SharedCheck.request p.verification (batch x) = some (p.verification k,req.val) := by
    simp [SharedCheck.request,batch,tag]
  have same : p.verification k = b.wallet.key := by
    have chosen := funded.owner _ present pos
    simpa [SharedBudget.selected,eq] using chosen
  rw [same] at eq
  obtain ⟨book,bound⟩ := funded.prices (batch x) present req.val eq pos
  exact ⟨same,book,le,bound⟩

def Debited (d : Settings n) (plans : List (Plan n)) (b : Plan n) (s : Ledger.State n)
    (bs : List (Block p n)) (xs : List (Observation p)) (pre : List LedgerEvent)
    (e : LedgerEvent) (root : Entry) (op : Ledger.Op n) (u v : Ledger.State n) :=
  ∃ l x r first last t k req j delivery sig,
    steps bs = l ++ .invoke x :: r ∧ x.inv.entry = root ∧
    x.inv.ops = first ++ op :: last ∧
    (PostedLeg.log s l).length + first.length = (pre.filter NativePhysicalTrace.relevant).length ∧
    OperationDelta.At x.inv.auth (ledger s l) first op last t u v ∧
    x.tag = some (k,req) ∧ SharedSafety.Earliest l k req j delivery ∧
    NativeRequest.Read d plans s bs xs pre e l r k req j delivery ∧
    BrowserSubmission.Bound delivery sig ∧ RequestDigests.Verified delivery.sent sig ∧
    (∃ args, ArgumentDelivery.Approved delivery args ∧
      AssetPayload.encode args = p.fields j req.val.body "payload" ∧
      ArgumentHash.text (ArgumentObject.bytes args) = delivery.prep.stable.payloadDigest ∧
      ∃ t : AssetIntent.Ticket, ∃ vs, t.args = args ∧ t.request = delivery.sent.req ∧
        RecordBinding.Certified delivery t vs ∧ MixedBinding.Certified d.chain delivery t vs ∧
        CallBinding.Certified d.chain delivery t vs ∧
        PayloadBinding.Certificate d.chain delivery t vs sig) ∧
    p.verification k = b.wallet.key ∧ derive (p.secret j) = b.wallet.key ∧
    (key d b).account = NativeOwnerRules.owner d.encoding b.wallet.key ∧
    p.fields j req.val.body "authority" =
      some (Authority.Projection.authority d.chain b.wallet.key) ∧
    req.val ∈ requests bs ∧
    0 < paid (key d b) e ∧
    paid (key d b) e ≤ gross b.wallet.asset b.wallet.account x.inv.ops ∧
    gross b.wallet.asset b.wallet.account x.inv.ops ≤ b.wallet.amount req.val

theorem debit (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (member : b ∈ plans) (proof : Receipt table fs d plans s bs xs os i pre e post root op u v)
    (positive : 0 < paid (key d b) e) : Debited d plans b s bs xs pre e root op u v := by
  have audit := report.requests.payment.signed.payment.signed.payment.history.credentials.portfolio
  have protectedKey := (NativeDebitCover.covered_iff.mp audit.coverage).2.1 (key d b)
    (List.mem_map.mpr ⟨b,member,rfl⟩)
  obtain ⟨l,x,r,first,last,t,k,req,j,delivery,sig,prior,block,later,approval,vs,line,site,binding,
    _,_,loc,entry,leg,rank,step,tag,early,_,_,_,_,_,bound,_,_,_,_,_,pk,authority,via,digested,records,mixed,call,transaction,_,verified,_,_,owner⟩ :=
    proof.signed
  have approved := digested.verified
  have ran := OperationDelta.run_iff.mpr ⟨u,v,step⟩
  rw [← leg] at ran
  have present : op ∈ x.inv.ops := by rw [leg]; simp
  have cost : 0 < paid (key d b) (d.layout.event op) := by rw [proof.native]; exact positive
  have funded := (audit.each b member).assembled.funded
  obtain ⟨same,book,le,limit⟩ := charged (b := b) funded loc ran tag present cost
  have signer := pk.symm.trans same
  have owns := owner _ positive protectedKey
  rw [signer] at owns authority
  rw [proof.native] at le
  refine ⟨l,x,r,first,last,t,k,req,j,delivery,sig,loc,entry,leg,rank,step,tag,early,via,
    bound,verified,⟨_,approved,?_,approved.stable,_,_,rfl,digested.input,records,mixed,call,transaction⟩,same,signer,owns,authority,book,positive,le,limit⟩
  rw [early.1.2.2.1]
  exact approved.inputs.wire

end SoraSwap.NativeWalletAuthority
