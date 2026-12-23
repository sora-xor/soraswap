import SoraSwap.CanonicalRequest

/-!
The HTTP signature on a detached call submission. Preparation and submission
share a route, but only the latter carries a top-level signature_b64. Compose
the extracted submission dictionary and signing gates with canonical framing
and the ideal single-signer observer, even with unrelated requests in history.

Trust successful JSON and Base64 codecs, the selected key's signing primitive
and a faithful local verifier. The account, fee, public key and signature here
are field values, not claims about Torii acceptance or execution. Replay and
hash collisions remain explicit. No property of arbitrary proxy callers is
inferred from the console, trader and shell preparation schemas.
-/
namespace SoraSwap.Submission
open Privacy hiding Bytes
open Privacy.Source CanonicalRequest

/-- The outer JSON object only. Values of structured fields such as fees
    stand for their serialized JSON. A nested key is never a top-level key. -/
abbrev Fields := String → Option String

structure Parts where
  original : Fields
  payload64 : String
  fee : String
  publicHex : String
  signature64 : String

/-- Follow the extracted dictionary in order. Each entry overwrites previous
    values at its own key. The only unpacked input is request_payload. -/
def assemble (p : Parts) : Fields :=
  let source : Input → String
    | .visible "prepared['transaction_payload_b64']" => p.payload64
    | .visible "prepared['stable']['fee_payment']" => p.fee
    | .visible "public_key_hex" => p.publicHex
    | .transactionSignature => p.signature64
    | _ => ""
  submission.foldl (fun current field name =>
    if field == ("**", .visible "request_payload") then p.original name <|> current name
    else if name == field.1 then some (source field.2) else current name) (fun _ => none)

theorem overwrite (p : Parts) :
    assemble p "transaction_payload_b64" = some p.payload64 ∧
    assemble p "fee_payment" = some p.fee ∧
    assemble p "public_key_hex" = some p.publicHex ∧
    assemble p "signature_b64" = some p.signature64 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem unchanged (p : Parts) (name : String)
    (other : name ∉ ["transaction_payload_b64", "fee_payment", "public_key_hex", "signature_b64"]) :
    assemble p name = p.original name := by
  simp at other
  simp [assemble, submission, other.1, other.2.1, other.2.2.1, other.2.2.2]

structure Codec where
  fields : Bytes → Fields
  decode64 : String → Option Bytes
  network : String → Bytes
  publicHex : String
  sign64 : Bytes → String

def Codec.authority (c : Codec) (body : Bytes) := c.fields body "authority"
abbrev Dispatch (c : Codec) := Dispatched c.authority c.network
def callPath : Bytes := "/v1/contracts/call".toUTF8.data.toList
def post : Bytes := "POST".toUTF8.data.toList

/-- Union of allowed fields after the call's selector, gas and timing
    preparation. The shell also allows contract_alias on input. -/
def preparationKeys := ["authority", "contract_address", "contract_alias", "entrypoint",
  "payload", "fee_payment", "creation_time_ms", "transaction_ttl_ms"]

variable {c : Codec} {digest : Bytes → Bytes}

structure Submitted (c : Codec) (digest : Bytes → Bytes) where
  tx : Protocol.Exchange digest
  sent : reaches (passed digest tx.draft) .send stages = true
  request : Dispatch c
  sameSigner : request.scope = tx.draft.scope
  method : request.val.method = post
  path : request.val.path = callPath
  noQuery : request.val.pairs = []
  original : Fields
  payload64 : String
  fee : String
  decoded : c.decode64 payload64 = some tx.draft.payload
  serialized : c.fields request.val.body = assemble
    ⟨original, payload64, fee, c.publicHex, c.sign64 tx.draft.signingMessage⟩

/-- Include all other signed routes and the preparation on the *same* path.
    No constraints on the contents of nested payloads or non-call bodies. -/
inductive Event (c : Codec) (digest : Bytes → Bytes) where
  | other (r : Dispatch c) (different : r.val.path ≠ callPath)
  | prepare (r : Dispatch c)
      (schema : ∀ name v, c.fields r.val.body name = some v → name ∈ preparationKeys)
  | submit (s : Submitted c digest)

def Event.request : Event c digest → Dispatch c
  | .other r _ | .prepare r _ => r
  | .submit s => s.request

def Event.exchange : Event c digest → Option (Protocol.Exchange digest)
  | .submit s => some s.tx
  | _ => none

/-- Additional transaction signatures can be available even if their
    submissions never reached the proxy. -/
def transcript (sha : Bytes → Bytes) (events : List (Event c digest))
    (extra : List (Protocol.Exchange digest)) : Protocol.History digest :=
  ⟨(events.map Event.request).map (record sha), events.filterMap Event.exchange ++ extra⟩

/-- A single witness for the two layers. The network, account, signature,
    decoded transaction and fee all refer to the same verified exchange. -/
structure Bound (r : Request) (sig : String) (s : Submitted c digest) : Prop where
  exactRequest : r = s.request.val
  route : r.method = post ∧ r.path = callPath ∧ r.pairs = []
  network : r.network = c.network s.tx.nativeNetwork
  caller : s.tx.draft.scope.Bound
  account : c.authority r.body = some s.tx.selected
  originalAccount : s.original "authority" = some s.tx.selected
  payload : (c.fields r.body "transaction_payload_b64").bind c.decode64 = some s.tx.draft.payload
  fee : c.fields r.body "fee_payment" = some s.fee
  publicKey : c.fields r.body "public_key_hex" = some c.publicHex
  signature : sig = c.sign64 (digest s.tx.localPayload)
  verified : s.tx.draft.signatureVerified ∧ s.tx.keyBound ∧ s.tx.feeValid
  live : s.tx.draft.beforeSign < s.tx.draft.expires ∧ s.tx.draft.beforeSend < s.tx.draft.expires
  payloadMatch : s.tx.draft.payload = s.tx.localPayload

/-- Bind the bytes actually serialized for the authenticated request. -/
theorem bind_submission (s : Submitted c digest) {sig : String}
    (attached : c.fields s.request.val.body "signature_b64" = some sig) :
    Bound s.request.val sig s := by
  let e := s.tx
  obtain ⟨reached, verified, _, _, live⟩ := (reaches_submission digest e.draft).mp s.sent
  obtain ⟨_, account, network, key, fee, _, _, computed, _, same, _⟩ :=
    intent_before_signature digest e.draft e.size e.selected e.nativeNetwork e.code e.artifact
      e.canonical e.arguments (digest e.localPayload) e.keyBound e.feeValid e.native reached
  obtain ⟨_, _, _, _, _, _, atSign, caller, _⟩ := (reaches_signing digest e.draft).mp reached
  have outbound := ((http_binding ..).mp s.request.reached).2.2
  have authority : c.authority s.request.val.body = some s.tx.selected := by
    rw [s.request.bodyAccount, outbound, s.sameSigner, account]
  let p : Parts := ⟨s.original, s.payload64, s.fee, c.publicHex, c.sign64 e.draft.signingMessage⟩
  obtain ⟨payload, quote, pubKey, txSig⟩ := overwrite p
  refine ⟨rfl, ⟨s.method, s.path, s.noQuery⟩, ?_, caller, authority, ?_, ?_, ?_, ?_, ?_,
    ⟨verified, key, fee⟩, ⟨atSign, live⟩, ?_⟩
  · rw [s.request.networkBytes, s.sameSigner, network]
  · unfold Codec.authority at authority
    rw [s.serialized, unchanged _ _ (by decide)] at authority
    exact authority
  · rw [s.serialized, payload]
    exact s.decoded
  · rw [s.serialized]
    exact quote
  · rw [s.serialized]
    exact pubKey
  · rw [s.serialized] at attached
    rw [computed]
    exact Option.some.inj (attached.symm.trans txSig)
  · exact same.symm

private theorem sameRequest {a b : Request} (network : a.network = b.network)
    (method : a.method = b.method) (path : a.path = b.path) (pairs : a.pairs = b.pairs)
    (body : a.body = b.body) (time : a.timestamp = b.timestamp) (nonce : a.nonce = b.nonce) :
    a = b := by
  cases a
  cases b
  simp_all

/-- Observe an ideal outer signature on a call with a top-level transaction
    signature. Either its body digest collides with that of an actual HTTP
    request, or one recorded submission accounts for *all* the signed fields.
    Neither an HTTP preparation nor any number of standalone transaction
    signatures can stand in for the submission. The same request may replay. -/
theorem submission_origin {sha : Bytes → Bytes} (events : List (Event c digest))
    (extra : List (Protocol.Exchange digest)) (r : Accepted) (sig : String)
    (path : r.val.path = callPath)
    (present : c.fields r.val.body "signature_b64" = some sig)
    (known : Protocol.Known (transcript sha events extra) (.signature (signed sha r.val))) :
    (∃ event ∈ events, r.val.body ≠ event.request.val.body ∧
      sha r.val.body = sha event.request.val.body) ∨
    ∃ s, Event.submit s ∈ events ∧ Bound r.val sig s := by
  obtain ⟨actual, member, _, _, _, net, method, targetPath, params, time, nonce, bodies⟩ :=
    observed_request (events.map Event.request) (events.filterMap Event.exchange ++ extra) r known
  obtain ⟨event, seen, rfl⟩ := List.mem_map.mp member
  rcases bodies with ⟨body, _⟩ | collision
  · have eq := sameRequest net method targetPath params body time nonce
    rw [eq] at present path ⊢
    cases event with
    | other _ different => exact False.elim (different path)
    | prepare _ schema =>
      exact False.elim ((by decide : "signature_b64" ∉ preparationKeys) (schema _ _ present))
    | submit s => exact .inr ⟨s, seen, bind_submission s present⟩
  · exact .inl ⟨event, seen, collision⟩

end SoraSwap.Submission
