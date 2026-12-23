/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCompactResult
import SoraSwap.AssetPermit

/-!
A physical settlement, its possible source site, its instruction from an
independent approval and the browser preparation all share one occurrence.
No request or approval data needs to be added to the compact record.
-/
namespace SoraSwap.NativeIntent
open Iroha (AccountId LedgerEvent)
open NativeEffects (trace)
open NativeDirect (Row segments)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativePhysicalTrace (relevant)
open NativeDisclosure (capture verifier)
open NativeOwnerRules (Encoding owner)
open NativeSlice (rows)
open NativeCompact (Record produce inspect reconstruct)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Certified kinds AtSite Allowed)
open AssetABI (Signature Complete)
open AssetInstruction (Resolution Describes)
open AssetPermit (Approval Issued permits Uses)
open CanonicalRequest (Bytes)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {users : Directory} {s : Ledger.State n} {xs : List (Step p n)} {sigs : List Signature}
  {network : Bytes} {ρ : Resolution n} {book : List (Approval n)}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool} {m : Layout n}

def Linked (entries : List Entry) (table : List Rule) (sigs : List Signature)
    (network : Bytes) (users : Directory) (ρ : Resolution n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (pre : List LedgerEvent) (e : LedgerEvent)
    (post : List LedgerEvent) : Prop :=
  ∃ a x b first o last final k req, ∃ (approval : Approval n), ∃ left line right,
    ∃ (d : BrowserSubmission.Delivery (p.context k)) (sig : String),
    xs = a ++ .invoke x :: b ∧ x.inv.ops = first ++ o :: last ∧
    Ledger.run x.inv.auth (MultiSigner.ledger s a) x.inv.ops = some final ∧
    AssetTrace.Attributed entries x.inv.entry o ∧
    AtSite table x.inv first o last ∧ Allowed x.inv.entry (kinds x.inv.ops) ∧
    m.event o = e ∧
    pre.filter relevant = NativeScale.events m (AssetHistory.journal s (invocations a)) ++
      first.map m.event ∧
    post.filter relevant = last.map m.event ++
      NativeScale.events m (AssetHistory.journal final (invocations b)) ∧
    x.tag = some (k,req) ∧ SpendAudit.Origin k a req ∧
    Issued network users sigs ρ book k req.val x.inv.ops approval ∧
    Uses approval x ∧ approval.ticket.signature.root = x.inv.entry.name ∧
    approval.lines = left ++ line :: right ∧ left.length = first.length ∧
    right.length = last.length ∧ Describes ρ (users k).account approval.input line o ∧
    .send k (.browser d) ∈ MultiSigner.events a ∧ req.val = d.sent.req ∧
    BrowserSubmission.Bound d sig ∧ NativePermits.WireEvidence d ∧
    approval.ticket.address = d.prep.stable.target.address ∧
    approval.ticket.method = d.prep.stable.target.entrypoint ∧
    (users k).account = d.prep.raw.scope.account ∧
    AssetPayload.encode approval.ticket.args = d.prep.payload ∧
    (∀ i, ¬ SignerTimeline.Before (MultiSigner.events xs) i (.key k)) ∧
    p.fields k req.val.body "authority" = some (Authority.Projection.authority chain (p.verification k)) ∧
    ∀ key, 0 < NativeWallet.paid key e → protect key.account = true →
      key.account = owner enc (p.verification k)

theorem link {pre post : List LedgerEvent} {e : LedgerEvent}
    (cert : Certified entries table) (abi : Complete entries sigs)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : AssetPath.audit table s (invocations xs) = true)
    (h : NativePhysical.Signed entries users s xs (permits network users sigs ρ book)
      chain enc protect m pre e post) :
    Linked entries table sigs network users ρ book s xs chain enc protect m pre e post := by
  obtain ⟨a,x,b,first,o,last,final,k,req,history,split,run,attr,here,before,after,tag,
    permitted,origin,delivery,hidden,authority,payer⟩ := h
  have partition : invocations xs = invocations a ++ x.inv :: invocations b := by
    rw [history,invocations,List.filterMap_append]
    rfl
  have path := AssetPath.committed ok partition run
  obtain ⟨approval,issued⟩ := AssetPermit.permits_iff.mp permitted
  obtain ⟨_,key,reqEq⟩ := issued.record
  obtain ⟨left,line,right,seq,start,finish,meaning⟩ := issued.locate split
  obtain ⟨d,sig,moduleName,mem,sent,bound,wire,_,resolved,name⟩ := delivery
  obtain ⟨root,address,method,account,payload⟩ :=
    issued.valid.preparation abi (codec k) key (reqEq.trans sent) bound resolved
  exact ⟨a,x,b,first,o,last,final,k,req,approval,left,line,right,d,sig,history,split,run,attr,
    path.locate split,cert.allowed path,here,before,after,tag,origin,issued,
    ⟨req,by rw [key,tag],reqEq⟩,issued.valid.name.trans (root.trans name.symm),
    seq,start,finish,meaning,mem,sent,bound,wire,address,method,account,payload,
    hidden,authority,payer⟩

def Checked (entries : List Entry) (table : List Rule) (sigs : List Signature) : Prop :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (book : List (Approval n)) (s : Ledger.State n) (xs : List (Step p n))
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (z : Store) (out : Record),
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    produce table (AssetPath.internal table s (invocations xs)) (verifier p) users
      (permits network users sigs ρ book)
      chain enc protect m (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    inspect table out = true ∧ rows out.groups = segments rs ∧
    reconstruct w.numeric.ledger out = .ok z.numeric.ledger ∧
    (∀ (front : List (MultiSigner.Call n)) x middle y back (approval : Approval n),
      EffectAudit.batches s (inputs xs) = front ++ x :: middle ++ y :: back →
      Uses approval x → Uses approval y → False) ∧
    ∀ pre e post, trace (rows out.groups) = pre ++ e :: post → relevant e = true →
      NativePhysical.Located w cs rs z pre e post ∧
      Linked entries table sigs network users ρ book s xs chain enc protect m pre e post

theorem verified (approved : AssetAccess.approved entries)
    (cert : Certified entries table) (abi : Complete entries sigs) : Checked entries table sigs := by
  intro n p network users ρ book s xs chain enc protect m w cs rs z out codec start safe budget exec made
  obtain ⟨check,same,storage,report,_⟩ := NativeCompact.verified approved cert users s xs _
    chain enc protect m w cs rs z out start safe budget exec made
  have paths := (NativePath.equivalent.mp (NativeCompact.accepted.mp made).1).1
  refine ⟨check,same,storage,fun _ _ _ _ _ _ => AssetPermit.single report.unique,?_⟩
  intro pre e post cut hit
  rw [same] at cut
  obtain ⟨loc,signed⟩ := report.each pre e post cut hit
  exact ⟨loc,link cert abi codec paths signed⟩

end SoraSwap.NativeIntent
