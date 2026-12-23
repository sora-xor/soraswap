/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImagePosition
import NativeSignerSource

/-!
A single witness connects the signed invocation, approved instruction,
compared file, imported call path and physical ledger cut. For retries
the credential and the selected artifact use the first browser delivery
in the full history, which can predate the local interval.
-/
namespace SoraSwap.NativeImageSigning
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

variable {ticks : Ticks p n} {pre post : List LedgerEvent} {e : LedgerEvent}
  {i : Nat} {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}

def First (bs : List (Block p n)) (l : List (Step p n)) (k : Nat) (req : Accepted)
    (j : Nat) (delivery : Delivery (p.context j)) :=
  SharedSafety.Earliest l k req j delivery ∧
  ∀ (other : List (Step p n)) key (alt : Delivery (p.context key)),
    List.IsPrefix (MultiSigner.events other) (MultiSigner.events (steps bs)) →
    SharedSafety.Earliest other k req key alt → j = key ∧ HEq delivery alt

def Bound (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (x : Snapshot) (store : WriterArtifact.Snapshot)
    (env : SourceBatch.Inputs n) (call : Call n) (k : Nat) (req : Accepted)
    (j : Nat) (delivery : Delivery (p.context j)) (ticket : Ticket)
    (binding : AssetBinding.Binding) :=
  ∃ rule instanceRow spec file choice bytes,
    call.inv.entry.name = rule.entry.name ∧
    ImagePrediction.Result plan files reports x env k req.val call.inv.ops
      ticket rule instanceRow spec file ∧
    ImageMethods.Selected plan files reports ports x ticket instanceRow file rule.entry ∧
    ImageFrames.Covers plan files reports x env.resolve.storage file ⟨ticket.address,none⟩
      ticket.signature.root ticket.contract binding.calls ∧
    ImageReceipt.Released (p := p) x store env k req ticket instanceRow file j delivery choice bytes

def Authenticated (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) (os : List Record)
    (i : Nat) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent)
    (root : Entry) (op : Ledger.Op n) (u v : Ledger.State n) : Prop :=
  ∃ left b right head tail l call r first last t k req j delivery sig approval vs line site binding,
    bs = left ++ b :: right ∧ pre = physical left ++ head ∧ post = tail ++ physical right ∧
    NativeEffects.trace (NativeDirect.segments b.rows) = head ++ e :: tail ∧
    steps bs = l ++ .invoke call :: r ∧ call.inv.entry = root ∧
    call.inv.ops = first ++ op :: last ∧ (log s l).length + first.length = i ∧
    OperationDelta.At call.inv.auth (ledger s l) first op last t u v ∧
    call.tag = some (k,req) ∧ First bs l k req j delivery ∧
    NativeSignerSource.Protected d plans s bs xs a pre e l r k req j delivery ∧
    BrowserSubmission.Bound delivery sig ∧ RequestDigests.Verified delivery.sent sig ∧
    approval ∈ b.scope.approvals ∧
    ApprovalSites.Checked table fs b.scope.word b.scope.network b.scope.users AssetSignatures.all
      b.scope.resolve (approvals (ledger s (steps left)) b) k req.val approval vs call.inv.ops ∧
    ApprovalSites.Line fs b.scope.word b.scope.resolve (b.scope.users k).account
      approval vs first.length line site binding op ∧
    PayloadBinding.Certificate d.chain delivery approval.ticket vs sig ∧
    ArgumentOperands.Bound delivery b.scope.resolve approval.ticket vs binding op ∧
    NativeOperation.PrincipalKeys d.layout b.scope.resolve approval.ticket first.length binding op e ∧
    (∀ key, 0 < NativeWallet.paid key e → d.protect key.account = true →
      key.account = NativeOwnerRules.owner d.encoding (derive (p.secret j))) ∧
    let env := environment entries table fs ticks (ledger s (steps left)) b
    Located plan files reports ports x store env s left b right d.layout os l call r
      first op last t u v k req ⟨head,e,tail⟩ ∧
    Bound (p := p) plan files reports ports x store env call k req j delivery approval.ticket binding

theorem authenticate (catalog : ImageCatalog.Catalog plan files reports)
    (snapshot : ImageEvidence.Accepted plan files x) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (prior : NativeRequest.Report entries table fs d plans s w bs z os xs a)
    (indexed : Indexed plan files reports ports entries table fs x store ticks s bs d.layout os)
    (pass : inspect plan files entries table fs x store ticks (MultiSigner.events (steps bs))
      s bs = true)
    (receipt : NativeOperation.Receipt table fs d plans s bs xs os i pre e post root op u v) :
    Authenticated plan files reports ports entries table fs x store ticks d plans s bs xs a os
      i pre e post root op u v := by
  obtain ⟨l,call,r,first,last,t,k,req,j,delivery,sig,left,b,right,approval,vs,line,site,binding,
    split,⟨head,tail,before,after,event⟩,cut,entry,leg,rank,delta,tag,early,listed,checked,
    atLine,_,_,bound,_,_,_,_,_,_,_,via,args,_,_,_,payload,_,verified,_,principals,owner⟩ :=
    receipt.signed
  have sub : List.IsPrefix (MultiSigner.events l) (MultiSigner.events (steps bs)) :=
    ⟨MultiSigner.events r,by simp [cut,MultiSigner.events]⟩
  have located := NativeImagePosition.locate indexed split before event receipt.event.live
    cut leg rank delta tag
  refine ⟨left,b,right,head,tail,l,call,r,first,last,t,k,req,j,delivery,sig,approval,vs,line,
    site,binding,split,before,after,event,cut,entry,leg,rank.trans receipt.event.rank,delta,tag,
    ⟨early,fun _ _ _ h next => ImageEarliest.unique_prefix sub h early next⟩,
    NativeSignerSource.protected_read prior via,bound,verified,listed,checked,atLine,payload,
    args,principals,owner,located,?_⟩
  obtain ⟨front,back,_,_,_,_,_,_,_,pair,localReceipt,_⟩ := located
  obtain ⟨_,_,ticket,rule,row,spec,file,_,_,_,_,_,name,predicted,method,_⟩ := localReceipt
  have same := predicted.source.unique approval.ticket checked.issued.valid
    checked.issued.record.2.1 checked.issued.record.2.2
  subst ticket
  have seen := ImageEarliest.passed (NativeImagePosition.inspected pass split)
    pair.paid.1 pair.paid.2.1 (by simp [leg]) tag
  obtain ⟨choice,bytes,release⟩ :=
    ImageEarliest.released catalog snapshot predicted (codec j) seen sub early
  obtain ⟨other,alt,pos,read,_,_,_,covered⟩ := predicted.positions _ _ _ leg
  have eq : other = site := Option.some.inj (pos.symm.trans atLine.position)
  subst other
  have eq : alt = binding := Option.some.inj (read.symm.trans atLine.binding)
  subst alt
  exact ⟨rule,row,spec,file,choice,bytes,name,predicted,method,covered,release⟩

end SoraSwap.NativeImageSigning
