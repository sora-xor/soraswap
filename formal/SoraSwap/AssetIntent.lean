/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPayload
import SoraSwap.EffectAudit

/-!
Local approvals pin a complete HTTP request and independently expected
entry and argument strings. The signer index selects a directory entry.
This layer checks the target, envelope and exact payload. The surrounding
receipt proof supplies the browser delivery and signature evidence.
-/
namespace SoraSwap.AssetIntent
open CanonicalRequest (Bytes Request Accepted)
open AssetABI (Signature Complete)
open AssetAccess (Entry)
open MultiSigner (Directory)
open AssetPayload (Fields)

deriving instance DecidableEq for Request

structure Ticket where
  key : Nat
  request : Request
  address : String
  contract : String
  method : String
  signature : Signature
  args : Fields

def Ticket.fields (t : Ticket) := BodyCodec.decode t.request.body
def Ticket.root (t : Ticket) := t.contract ++ "." ++ t.method

def Ticket.check (network : Bytes) (users : Directory) (signatures : List Signature)
    (t : Ticket) : Bool :=
  decide (t.request.network = network ∧ t.request.method = Submission.post ∧
    t.request.path = Submission.callPath ∧ t.request.pairs = [] ∧
    t.fields "authority" = some (users t.key).account ∧
    t.fields "contract_address" = some t.address ∧ t.fields "contract_alias" = none ∧
    t.fields "entrypoint" = some t.method ∧
    (users t.key).resolve t.address = some t.contract ∧
    t.signature.root = t.root ∧ t.signature ∈ signatures ∧
    AssetPayload.read t.signature (t.fields "payload") = some t.args)

structure Valid (network : Bytes) (users : Directory) (signatures : List Signature)
    (t : Ticket) : Prop where
  net : t.request.network = network
  method : t.request.method = Submission.post
  path : t.request.path = Submission.callPath
  query : t.request.pairs = []
  authority : t.fields "authority" = some (users t.key).account
  address : t.fields "contract_address" = some t.address
  aliasFree : t.fields "contract_alias" = none
  entry : t.fields "entrypoint" = some t.method
  resolver : (users t.key).resolve t.address = some t.contract
  name : t.signature.root = t.root
  declared : t.signature ∈ signatures
  read : AssetPayload.read t.signature (t.fields "payload") = some t.args

variable {network : Bytes} {users : Directory} {sigs : List Signature}
  {entries : List Entry} {t : Ticket}

theorem check_iff : t.check network users sigs = true ↔ Valid network users sigs t := by
  rw [Ticket.check,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩

theorem Valid.payload (h : Valid network users sigs t) (cert : Complete entries sigs) :
    AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm t.signature.keys ∧ (t.args.map Prod.fst).Nodup ∧
    (∀ k, (∃ v, (k,v) ∈ t.args) ↔ k ∈ t.signature.keys) ∧
    (t.fields "payload" = none ↔ t.signature.params = []) := by
  obtain ⟨nd,safe⟩ := cert.safe _ h.declared
  obtain ⟨shape,spelling⟩ := (AssetPayload.read_iff safe).mp h.read
  exact ⟨spelling,shape,AssetPayload.exact_fields nd safe h.read⟩

/-- One request and key cannot be interpreted using two different
    accepted directory targets, parameter signatures or payloads. -/
theorem Valid.unique {u : Ticket} (cert : Complete entries sigs)
    (ht : Valid network users sigs t) (hu : Valid network users sigs u)
    (key : t.key = u.key) (req : t.request = u.request) : t = u := by
  have fields : t.fields = u.fields := by rw [Ticket.fields,req]; rfl
  have address := Option.some.inj (ht.address.symm.trans (by rw [fields,hu.address]))
  have method := Option.some.inj (ht.entry.symm.trans (by rw [fields,hu.entry]))
  have contract := Option.some.inj (ht.resolver.symm.trans (by rw [key,address,hu.resolver]))
  have sig := AssetABI.unique cert.distinct ht.declared hu.declared (by
    rw [ht.name,hu.name,Ticket.root,Ticket.root,contract,method])
  have args := Option.some.inj (ht.read.symm.trans (by rw [sig,fields,hu.read]))
  cases t; cases u
  simp_all only

/-- The signature, request and resolved root are those of the same
    invocation. In particular the arguments come from its preparation. -/
theorem Valid.preparation {p : SignerTimeline.Population} {k : Nat}
    {d : BrowserSubmission.Delivery (p.context k)} {sig moduleName : String}
    (h : Valid network users sigs t) (cert : Complete entries sigs)
    (codec : p.fields k = BodyCodec.decode) (key : t.key = k) (req : t.request = d.sent.req)
    (bound : BrowserSubmission.Bound d sig)
    (resolved : (users k).resolve d.prep.stable.target.address = some moduleName) :
    t.root = moduleName ++ "." ++ d.prep.stable.target.entrypoint ∧
    t.address = d.prep.stable.target.address ∧
    t.method = d.prep.stable.target.entrypoint ∧
    (users k).account = d.prep.raw.scope.account ∧
    AssetPayload.encode t.args = d.prep.payload := by
  have fields : t.fields = (p.context k).fields d.sent.req.body := by
    rw [Ticket.fields,req,← codec]; rfl
  have address := Option.some.inj (h.address.symm.trans (by rw [fields,bound.address]))
  have method := Option.some.inj (h.entry.symm.trans (by rw [fields,bound.entry]))
  have contract := Option.some.inj (h.resolver.symm.trans (by rw [key,address,resolved]))
  refine ⟨by rw [Ticket.root,contract,method],address,method,?_,?_⟩
  · conv => lhs; rw [← key]
    exact Option.some.inj (h.authority.symm.trans (by rw [fields,bound.authority]))
  · rw [(h.payload cert).1,fields,bound.payload]

end SoraSwap.AssetIntent
