/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestKey
import SoraSwap.ManifestFees
import SoraSwap.SignerCommitment

/-!
Manifest publication after argument parsing. Operate on one ordinary
RegisterPinManifest instruction, without alias or successor. Environment
functions represent codecs, key derivation, typed and HTTP signing. A
successful POST here means a constructed send attempt. The remote ledger,
transport, parsing and backend implementations are outside this model.
-/
namespace SoraSwap.ManifestSigning

open ManifestFees (Intent Quote Authorized)
open CredentialBinding (Derive)
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open SignerCommitment.Projection (Hash account ed binds)
open CanonicalRequest (Request signed Valid)

structure Registration where
  network : RequestSigning.Projection.Network
  authority : Bytes
  manifest : Bytes
  -- Other unchanged builder fields, including creation time.
  generated : Bytes

structure Payload where
  registration : Registration
  fee : Intent

structure Endpoint where
  scheme : String
  host : String
  username : String
  password : Option String
  query : Option String
  fragment : Option String
  -- URL paths after joining the two relative paths to the parsed base.
  quotePath : Bytes
  pinPath : Bytes

structure Job where
  pin : Registration
  base : Endpoint
  time : Nat
  nonce : Bytes

structure Tools where
  derive : Derive
  commitment : Hash
  sha : Bytes → Bytes
  quoteJson : Payload → Seed → Bytes
  txSign : Seed → Payload → Option Bytes
  httpSign : Seed → Bytes → Option Bytes
  versioned : Payload → Seed → Bytes → Bytes

structure Ask where
  request : Request
  authority : Bytes
  publicKey : Seed
  signature : Bytes

structure Post where
  ask : Ask
  path : Bytes
  payload : Payload
  witness : Seed
  signature : Bytes
  body : Bytes

def destination (b : Endpoint) :=
  b.username == "" && b.password.isNone && b.query.isNone && b.fragment.isNone &&
    (b.scheme == "https" || (b.scheme == "http" && ["127.0.0.1","[::1]","::1"].contains b.host))

def printable (nonce : Bytes) :=
  !nonce.isEmpty && nonce.all fun b => 33 ≤ b.toNat && b.toNat ≤ 126

def message (tools : Tools) (j : Job) (pk : Seed) : Request :=
  ⟨j.pin.network.bytes,[80,79,83,84],j.base.quotePath,[],
    tools.quoteJson ⟨j.pin,ManifestFees.draft⟩ pk,j.time,j.nonce⟩

def sign (tools : Tools) (k : Seed) (p : Payload) :=
  if binds tools.commitment (some p.registration.authority) (some (ed (tools.derive k))) then
    tools.txSign k p
  else none

def prepare (tools : Tools) (j : Job) (k : Seed) : Option Ask := do
  let _ ← sign tools k ⟨j.pin,ManifestFees.draft⟩
  if !(destination j.base && printable j.nonce) then none else
  let pk := tools.derive k
  let req := message tools j pk
  let sig ← tools.httpSign k (signed tools.sha req)
  return ⟨req,j.pin.authority,pk,sig⟩

def envelope (tools : Tools) (j : Job) (pk : Seed) (ask : Ask)
    (intent : Intent) (signature : Bytes) : Post :=
  let p : Payload := ⟨j.pin,intent⟩
  ⟨ask,j.base.pinPath,p,pk,signature,tools.versioned p pk signature⟩

def register (tools : Tools) (j : Job) (k : Seed) (q : Quote) : Option Post := do
  let ask ← prepare tools j k
  if !ManifestFees.validate j.pin.authority q then none else
  let signature ← sign tools k ⟨j.pin,q.intent⟩
  return envelope tools j (tools.derive k) ask q.intent signature

def submit (tools : Tools) (j : Job) (file : Bytes) (q : Quote) : Option Post :=
  (ManifestKey.read tools.derive file).bind fun k => register tools j k q

variable {t : Tools} {k : Seed} {p : Payload} {file sig : Bytes}
  {j : Job} {q : Quote} {a : Ask} {post : Post}

def Bound (t : Tools) (j : Registration) (k : Seed) :=
  account t.commitment (ed (t.derive k)) = some j.authority

theorem sign_iff : sign t k p = some sig ↔
    Bound t p.registration k ∧ t.txSign k p = some sig := by
  have binding : binds t.commitment (some p.registration.authority) (some (ed (t.derive k))) =
      true ↔ Bound t p.registration k := by
    simp [SignerCommitment.bound_iff,Bound]
  unfold sign
  split <;> simp_all

theorem prepare_iff : prepare t j k = some a ↔
    Bound t j.pin k ∧ (∃ first, t.txSign k ⟨j.pin,ManifestFees.draft⟩ = some first) ∧
    destination j.base = true ∧ printable j.nonce = true ∧
    ∃ auth, t.httpSign k (signed t.sha (message t j (t.derive k))) = some auth ∧
      a = ⟨message t j (t.derive k),j.pin.authority,t.derive k,auth⟩ := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,sign_iff,
    Option.pure_def]
  by_cases ready : destination j.base && printable j.nonce
  · simp only [ready,Bool.not_true,Bool.false_eq_true,↓reduceIte,Option.bind_eq_some_iff,Option.some.injEq]
    rw [Bool.and_eq_true] at ready
    grind
  · simp [ready]
    grind

theorem request_valid (sent : prepare t j k = some a) (path : 10 ∉ j.base.quotePath) :
    Valid a.request ∧ a.request.nonce ≠ [] ∧ a.authority = j.pin.authority ∧
    a.publicKey = t.derive k := by
  obtain ⟨_,_,_,ok,_,_,rfl⟩ := prepare_iff.mp sent
  simp [printable] at ok
  exact ⟨⟨j.pin.network.size,path,ok.2⟩,ok.1,rfl,rfl⟩

theorem secure_route (sent : prepare t j k = some a) :
    j.base.username = "" ∧ j.base.password = none ∧ j.base.query = none ∧
    j.base.fragment = none ∧ (j.base.scheme = "https" ∨
      j.base.scheme = "http" ∧ j.base.host ∈ ["127.0.0.1","[::1]","::1"]) := by
  simpa [destination,and_assoc] using (prepare_iff.mp sent).2.2.1

theorem same_message {other : Job} {b : Ask} {s : Seed}
    (first : prepare t j k = some a) (next : prepare t other s = some b)
    (clean : 10 ∉ j.base.quotePath) (clean' : 10 ∉ other.base.quotePath)
    (same : signed t.sha a.request = signed t.sha b.request) :
    j.pin.network.bytes = other.pin.network.bytes ∧ j.base.quotePath = other.base.quotePath ∧
    t.sha a.request.body = t.sha b.request.body ∧ j.time = other.time ∧ j.nonce = other.nonce := by
  have h := (CanonicalRequest.signed_iff (request_valid first clean).1
    (request_valid next clean').1 t.sha).mp same
  obtain ⟨_,_,_,_,_,_,rfl⟩ := prepare_iff.mp first
  obtain ⟨_,_,_,_,_,_,rfl⟩ := prepare_iff.mp next
  exact ⟨h.1,h.2.2.1,h.2.2.2.2⟩

theorem register_iff : register t j k q = some post ↔
    (∃ ask, prepare t j k = some ask ∧ Authorized j.pin.authority q ∧
     ∃ finalSig, t.txSign k ⟨j.pin,q.intent⟩ = some finalSig ∧
       post = envelope t j (t.derive k) ask q.intent finalSig) := by
  simp only [register,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def]
  apply exists_congr
  intro ask
  apply and_congr_right
  intro ready
  have binding := (prepare_iff.mp ready).1
  cases guard : ManifestFees.validate j.pin.authority q <;>
    simp [← ManifestFees.exact,guard,Option.bind_eq_some_iff,sign_iff,binding] <;> grind

theorem submitted : submit t j file q = some post ↔
    ∃ k, ManifestKey.read t.derive file = some k ∧ register t j k q = some post := by
  exact Option.bind_eq_some_iff

theorem accepted (sent : register t j k q = some post) :
    Authorized j.pin.authority q ∧ Bound t j.pin k ∧ prepare t j k = some post.ask ∧
    post.payload = ⟨j.pin,q.intent⟩ ∧ post.path = j.base.pinPath ∧
    post.witness = t.derive k ∧ t.txSign k post.payload = some post.signature ∧
    post.body = t.versioned post.payload post.witness post.signature := by
  obtain ⟨ask,ready,valid,signature,signed,rfl⟩ := register_iff.mp sent
  exact ⟨valid,(prepare_iff.mp ready).1,ready,rfl,rfl,rfl,signed,rfl⟩

theorem refusal (bad : ¬ Authorized j.pin.authority q) : submit t j file q = none := by
  cases h : submit t j file q with
  | none => rfl
  | some post =>
    obtain ⟨_,_,sent⟩ := submitted.mp h
    exact (bad (accepted sent).1).elim

theorem signed_limits (sent : submit t j file q = some post) :
    post.payload.registration = j.pin ∧ post.payload.fee.sponsor = none ∧
    post.payload.fee.gas = none ∧ post.payload.fee.limits = q.components ∧
    ∀ charges, ManifestFees.Within charges post.payload.fee.limits →
      ∀ asset, ManifestFees.total asset charges ≤ ManifestFees.total asset q.components := by
  obtain ⟨_,_,reg⟩ := submitted.mp sent
  obtain ⟨ok,_,_,payload,_⟩ := accepted reg
  rw [payload]
  exact ⟨rfl,by rw [ok.1]; rfl,by rw [ok.1]; rfl,congrArg Intent.limits ok.1,
    fun _ paid asset => ManifestFees.ceiling (ManifestFees.exact.mpr ok) paid asset⟩

end SoraSwap.ManifestSigning
