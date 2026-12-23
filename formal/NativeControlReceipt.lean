/- SPDX-License-Identifier: Apache-2.0 -/
import NativeControlLeg

/-!
Use the original credential, approved line, operand binding and image
selection at the event's physical occurrence. Uniqueness of the approval
for those signed bytes fixes the ticket used for external reads as well.
-/
namespace SoraSwap.NativeControlReceipt
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps packets review)
open NativePortfolio (Plan select)
open NativeProgram (Store)
open NativeCompact (Record)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetIntent (Ticket)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ComparedImages (Image Report)
open NativeImageIndex (Point Leg Match Bijection Joined Transition)
open NativeSeriesProof (physical)
open PostedLeg (log)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {plan : ImageCatalog.Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {x : Snapshot} {store : WriterArtifact.Snapshot} {b : Block p n} {out : Record}
  {m : NativeScale.Layout n}

open NativeImageSeries (Ticks Indexed environment)
open NativeImagePosition (Located inspect)
open NativePortfolioProof (events)
open NativeSeriesProof (approvals)
open MultiSigner (Call)
open BrowserSubmission (Delivery)
open CanonicalRequest (Accepted)

variable {pre post : List LedgerEvent} {e : LedgerEvent}
  {i : Nat} {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}

open NativeControl (Series ticks)
open NativeControlLeg (Payment)
open NativeImageSigning (First Bound Authenticated)

def Sourced (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection)
    (os : List Record) (i : Nat) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent)
    (root : Entry) (op : Ledger.Op n) (u v : Ledger.State n) : Prop :=
  ∃ left b right head tail l call r first last t k req j delivery sig approval vs line site binding
      front back o z,
    let start := ledger s (steps left)
    let leg : Leg p n := ⟨front,call,back,t,first,op,last⟩
    let env := environment entries table fs ticks start b
    bs = left ++ b :: right ∧ pre = physical left ++ head ∧ post = tail ++ physical right ∧
    steps bs = l ++ .invoke call :: r ∧ call.inv.entry = root ∧
    l = steps left ++ front ∧ r = back ++ steps right ∧ os[left.length]? = some o ∧
    Match start b.steps d.layout o leg ⟨head,e,tail⟩ ∧
    (log s l).length + first.length = i ∧
    OperationDelta.At call.inv.auth (ledger s l) first op last t u v ∧
    call.tag = some (k,req) ∧ First bs l k req j delivery ∧
    NativeSignerSource.Protected d plans s bs xs a pre e l r k req j delivery ∧
    BrowserSubmission.Bound delivery sig ∧ RequestDigests.Verified delivery.sent sig ∧
    PayloadBinding.Certificate d.chain delivery approval.ticket vs sig ∧
    ApprovalSites.Line fs b.scope.word b.scope.resolve (b.scope.users k).account
      approval vs first.length line site binding op ∧
    NativeOperation.PrincipalKeys d.layout b.scope.resolve approval.ticket first.length binding op e ∧
    Bound (p := p) plan files reports ports x store env call k req j delivery approval.ticket binding ∧
    Payment start b leg approval z

theorem sourced (controls : Series s bs)
    (signed : Authenticated plan files reports ports entries table fs x store ticks d plans s bs xs a os
      i pre e post root op u v) :
    Sourced plan files reports ports entries table fs x store d plans s bs xs a os
      i pre e post root op u v := by
  obtain ⟨left,b,right,head,tail,l,call,r,first,last,t,k,req,j,delivery,sig,approval,vs,line,site,
    binding,split,preEq,postEq,_,loc,entry,_,rank,delta,tag,early,protectedKey,browser,digest,
    _,issued,source,payload,_,keys,_,position,bound⟩ := signed
  obtain ⟨front,back,_,o,_,_,before,after,record,pair,_,_⟩ := position
  obtain ⟨_,checked⟩ := controls _ _ _ split
  obtain ⟨z,payment⟩ := NativeControlLeg.approved checked pair.paid tag issued.issued
  exact ⟨left,b,right,head,tail,l,call,r,first,last,t,k,req,j,delivery,sig,approval,vs,line,site,
    binding,front,back,o,z,split,preEq,postEq,loc,entry,before,after,record,pair,rank,delta,
    tag,early,protectedKey,browser,digest,payload,source,keys,bound,payment⟩

end SoraSwap.NativeControlReceipt
