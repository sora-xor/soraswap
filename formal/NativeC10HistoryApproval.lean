/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10History

/-!
Recover the charged browser profile by its batch tag. The posted
request identifies the profile even when other profiles share its
account. The output guarantee uses the entire chronological packet
list, including bytes preceding or following the paying invocation.
-/
namespace SoraSwap.NativeC10HistoryApproval

open Iroha (AssetKey LedgerEvent replay)
open NativeC10History (Span verify checked atDebit)
open NativeC10Consent (Users)
open NativeC10Package (Record)
open NativeC10Payment (configured)
open NativeC10Batch (Paid)
open NativeC10User (Attested)
open NativeC10EdPublisher (both)
open NativeC10Delegated (Writer Enforced)
open NativeC10Approval (Payment)
open NativeOwnerRules (Encoding owner)
open NativeProgram (Store)
open NativeScale (Layout)
open NativePosting (Tagged full)
open Native (debit)
open CodeC10Policy (Loaded)
open CodeC10Privacy (Packet Channel stream)
open MultiSigner (Step events ledger)
open SignerTimeline (Population)
open PostedHistory (Batch batch)
open SigningFiles (Bytes)
open CanonicalRequest (Accepted)
open ResponseTokens (Codecs)
open ClientEcho (Credentials)

variable {n : Nat}

/-- This particular profile supplied a browser request in the global
history. The output check covers its key by actual use, independently
of any list of additional idle profiles. -/
structure Signer (chain : UInt16) (p : Population) (initial : Ledger.State n)
    (steps : List (Step p n)) (ps : List Packet) (c : Codecs) (secrets : Credentials)
    (b : Batch n) (id : Nat) (req : Accepted) : Prop where
  paid : Paid chain p steps b id req
  before : ∃ front call rest last, steps = front ++ .invoke call :: rest ∧ b = batch call ∧
    call.tag = some (id,req) ∧
    Ledger.run call.inv.auth (ledger initial front) call.inv.ops = some last ∧
    call.inv.ops ≠ [] ∧ SharedSeries.Direct front id req ∧ EdHistory.NoReuse last rest id req
  used : CredentialBinding.Uses (events steps) id
  profile : p.verification id = EdPublic.derive (p.secret id)
  hidden : ∀ j, ¬ EdObserver.Before (events steps) j (.key id)
  included : PrivateCoverage.includes c secrets (p.secret id) = true
  output : ∀ ch : Channel, ∀ raw, List.IsPrefix raw (stream ch ps) →
    PrivateCoverage.Protected (p.secret id) raw ∧
    ∀ view part, CurlRelease.Reading raw view → List.IsInfix part view →
      ∀ word, SignerSpelling.Spelling (p.secret id) word → ¬ List.IsInfix word part

variable {files : List Loaded} {codes : List Nat} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {protect : Users} {strict : Bool} {network : Bytes} {p : Population}
  {initial : Ledger.State n} {w v : Store} {steps : List (Step p n)} {ts : List Tagged}
  {bs : List (Batch n)} {ps : List Packet} {c : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String} {b : Batch n} {id : Nat} {req : Accepted}

theorem signer
    (runs : Span files codes bundle table messages enc chain m protect strict network p
      initial w v steps ts bs ps)
    (pass : verify enc initial steps c secrets idle texts ps = true)
    (member : b ∈ bs) (tag : b.tag = some (id,req.val)) :
    Signer chain p initial steps ps c secrets b id req := by
  obtain ⟨history,report,_,_,safe,_⟩ := checked runs pass
  have paid : Paid chain p steps b id req := by
    obtain ⟨index,request,witness,_⟩ := history.witness b member
    obtain ⟨same,eq⟩ := Prod.mk.inj (Option.some.inj (witness.tag.symm.trans tag))
    cases same
    cases Subtype.ext eq
    exact witness
  have used : CredentialBinding.Uses (events steps) id := by
    obtain ⟨delivery,_,mem,_⟩ := paid.evidence
    exact .inl ⟨.browser delivery,mem⟩
  have ready := PrivateCoverage.ready_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).2).1
  refine ⟨paid,?_,used,(CredentialBinding.accept_iff.mp history.credentials).2 id used,
    fun j => (report.protectedAll.1 j id).1,
    PrivateCoverage.includes_iff.mpr (ready.2.1 id (.inl used)),
    fun ch raw cut => (safe ch raw cut).key id (.inl used)⟩
  rw [← history.order] at member
  obtain ⟨front,call,rest,last,cut,rfl,run,active⟩ := EdHistory.occurrence member
  obtain ⟨index,request,identified,direct,unused,_⟩ :=
    report.postedCalls front call rest last cut run active
  simp only [batch,identified,Option.map_some,Option.some.injEq,Prod.mk.injEq] at tag
  obtain ⟨rfl,eq⟩ := tag
  cases Subtype.ext eq
  exact ⟨front,call,rest,last,cut,rfl,identified,run,active,direct,unused⟩

/-- Keep one and the same approval, image writer, native row, entry
world and global signer for the charged event. The mode of the native
permission check is the mode recorded in the span. -/
def Authorized (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) (enc : Encoding) (chain : UInt16)
    (m : Layout n) (protect : Users) (strict : Bool) (network : Bytes) (p : Population)
    (initial : Ledger.State n) (w : Store) (steps : List (Step p n)) (bs : List (Batch n))
    (ps : List Packet) (c : Codecs) (secrets : Credentials)
    (pre : List LedgerEvent) (k : AssetKey) (e : LedgerEvent) (u : Iroha.Ledger) : Prop :=
  ∃ ctx hist states i limit d start finish r xs tr captures names lit cs rs log call a req
      earlier front rest left item right event effect nativeCall native x y parents leaf,
    Record files codes bundle table messages ctx hist states i enc chain m protect limit strict
      d start finish r xs tr captures names lit cs rs log call a req ∧
    r.p = p ∧ r.d.network = network ∧ batch call ∈ bs ∧
    pre = earlier ++ front ∧ replay earlier w.numeric.ledger = .ok start.numeric.ledger ∧
    log = front ++ e :: rest ∧ replay front start.numeric.ledger = .ok u ∧
    a.ticket.request = req.val ∧ k.account = owner enc (p.verification a.ticket.key) ∧
    Signer chain p initial steps ps c secrets (batch call) a.ticket.key req ∧
    Attested i enc r call a req ∧
    Payment i enc chain m start r call a req rs k front u e left item right ∧
    Writer files codes messages (both hist) (configured files codes ctx enc hist) states i enc chain
      m d start r tr cs rs left item right event effect nativeCall native x y parents leaf ∧
    Enforced strict i.caller k e x nativeCall native

theorem authorized {k : AssetKey} {pre post : List LedgerEvent} {e : LedgerEvent} {u : Iroha.Ledger}
    (runs : Span files codes bundle table messages enc chain m protect strict network p
      initial w v steps ts bs ps)
    (pass : verify enc initial steps c secrets idle texts ps = true)
    (guard : protect k.account = true) (cut : full ts = pre ++ e :: post)
    (prior : replay pre w.numeric.ledger = .ok u) (charged : 0 < debit u k e) :
    Authorized files codes bundle table messages enc chain m protect strict network p
      initial w steps bs ps c secrets pre k e u := by
  obtain ⟨ctx,hist,states,i,limit,d,start,finish,r,xs,tr,captures,names,lit,cs,rs,log,call,a,req,
    earlier,front,rest,record,pop,net,member,whereAt,fromStart,location,before,
    left,item,right,event,effect,nativeCall,native,x,y,parents,leaf,payment,writer,grant,_⟩ :=
      atDebit runs guard cut prior charged
  have tag : (batch call).tag = some (a.ticket.key,req.val) := by
    simp [batch,record.receipt.browser.identified]
  have account : k.account = owner enc (p.verification a.ticket.key) := by
    rw [← pop]
    exact payment.key
  exact ⟨ctx,hist,states,i,limit,d,start,finish,r,xs,tr,captures,names,lit,cs,rs,log,call,a,req,
    earlier,front,rest,left,item,right,event,effect,nativeCall,native,x,y,parents,leaf,
    record,pop,net,member,whereAt,fromStart,location,before,record.receipt.browser.request,account,
    signer runs pass member tag,record.signatures,payment,writer,grant⟩

end SoraSwap.NativeC10HistoryApproval
