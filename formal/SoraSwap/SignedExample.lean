/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BodyCodec
import SoraSwap.EdVectors
import SoraSwap.PayloadVectors
import SoraSwap.BodyHash

/-!
A closed witness for the detached submission model. The key pair is the first public test vector from RFC 8032 Section 7.1.
The two deterministic test tools recognize only their exact expected
messages. Both 64-byte fixtures are Ed25519 signatures for the synthetic
messages below. Lean computes the marked BLAKE2b-256 transaction digest and
the SHA-256 body digest. Host responses and network data are simulated.
-/
namespace SoraSwap.SignedExample

open SigningFiles (Bytes)
open SigningBoundary (Seed der)
open SigningResult.Projection (RunTool publicDer)
open SignatureEncoding (encode codec)
open RequestSigning.Projection (Network message request build)
open DetachedSigning.Projection (Call Wire digest prepare parts target submit)
open SignedCalls (Context Sent Event)
open SignerIsolation (Known)
open CanonicalRequest (Accepted signed)

def sk : Seed := SeedHash.vector
def pk : Seed := EdVectors.public1
def network : Network := ⟨List.replicate 32 51,by simp⟩

def account := "alice"
def address := "fixture-cover"
def method := "fund_reserve"
def argumentDigest := "f4c579858f567c505b44e7c3faae08b00eef6af8a7cef5940b4152c6deb032a5"
def artifactHash := String.ofList (List.replicate 64 'a')
def arguments := "{\"amount\":\"1\"}"

def original : Submission.Fields
  | "authority" => some account
  | "contract_address" => some address
  | "entrypoint" => some method
  | "payload" => some arguments
  | _ => none

def payload : Bytes := arguments.toUTF8.data.toList

def blake : Bytes → Bytes := PayloadHash.digest

def sha : Bytes → Bytes := BodyHash.digest

def transaction := digest blake payload

theorem transaction_size : transaction.length = 32 := by
  exact PayloadHash.signing_length payload

def call : Call :=
  ⟨original, "{}", encode payload, encode transaction,
   SigningKeys.encode .secret false sk, SigningKeys.encode .verification false pk,
   RequestSigning.identifier network, 3, [65,66,67]⟩

def inner : Bytes :=
  [0xd6, 0x1d, 0xe4, 0xd4, 0x68, 0x43, 0x9a, 0xe1,
   0x51, 0x18, 0x05, 0x7b, 0x51, 0xe4, 0xb4, 0x92,
   0xa5, 0x6a, 0x74, 0x85, 0x81, 0x86, 0x79, 0xd9,
   0xe2, 0x2d, 0x02, 0x4b, 0x60, 0x9d, 0x83, 0xcd,
   0x39, 0x3a, 0x08, 0x82, 0xd4, 0xdf, 0xe1, 0xa8,
   0x12, 0x58, 0x96, 0x02, 0xf3, 0xd5, 0x78, 0x17,
   0x81, 0xe3, 0xff, 0x71, 0x0b, 0x75, 0x64, 0xc2,
   0x11, 0x59, 0x02, 0xe9, 0xc1, 0xa6, 0xa5, 0x0e]
def outer : Bytes :=
  [0x6a, 0xb6, 0xd9, 0x43, 0xe1, 0x82, 0xa8, 0x62,
   0xb9, 0xa0, 0x27, 0xc6, 0xd7, 0xe6, 0xb2, 0x57,
   0x68, 0x33, 0x9e, 0x33, 0xb8, 0xc8, 0xcc, 0x2b,
   0x55, 0x2e, 0x14, 0x5a, 0xac, 0x77, 0x34, 0xc3,
   0x1b, 0x95, 0x6c, 0x3c, 0x1d, 0xc4, 0xbd, 0x05,
   0x9d, 0x14, 0x68, 0x0e, 0x0a, 0x99, 0x22, 0xa1,
   0xd7, 0xe3, 0x34, 0xa9, 0xc9, 0x66, 0xa8, 0xf7,
   0xba, 0x3a, 0xbe, 0x55, 0xf9, 0x5f, 0x73, 0x04]
def sig := encode inner
def submitted := Submission.assemble (parts call sig)

theorem valid : BodyCodec.Valid submitted := by
  apply BodyCodec.valid_submission
  · change BodyCodec.Valid original
    intro k s h
    unfold original at h
    split at h
    · exact ⟨by decide, by intro hn; contradiction⟩
    · exact ⟨by decide, by intro hn; contradiction⟩
    · exact ⟨by decide, by intro hn; contradiction⟩
    · cases h
      exact ⟨by decide, fun _ => by decide⟩
    · contradiction
  · change BodyCodec.framed "{}"
    decide

def body := BodyCodec.encode submitted

def context : Context := ⟨sk,pk,blake,sha,BodyCodec.encode,BodyCodec.decode⟩

theorem concrete : BodyCodec.Codec context := ⟨rfl, rfl⟩

def httpMessage := signed sha (request network (target call body))

def tool (expected raw : Bytes) : RunTool
  | [key,m] =>
    if key = der sk ∧ m = expected then .exited 0 raw [] else .exited 1 [] []
  | [pub,m,candidate] =>
    if pub = publicDer pk ∧ m = expected ∧ candidate = raw then .exited 0 [] []
    else .exited 1 [] []
  | _ => .exited 1 [] []

theorem transaction_ok : SigningKeys.Projection.sign codec (tool transaction inner)
    "detached transaction signing" call.secret (some call.pub) transaction = .ok sig := by
  apply (SigningResult.released_iff (c := codec) SignatureEncoding.round_trip).mpr
  refine ⟨sk,pk,inner,[],[],[],SigningKeys.parse_encode ..,SigningKeys.parse_encode ..,
    ?_,by simp [inner],?_,rfl⟩ <;> simp [tool]

def wire : Wire := ⟨submitted, body, RequestSigning.fields pk outer (target call body)⟩

theorem headers_ok : build sha (tool httpMessage outer) call.network call.secret call.pub
    (target call body) = some wire.headers := by
  refine RequestSigning.build_iff.mpr
    ⟨httpMessage,sk,pk,outer,[],[],[],?_,SigningKeys.parse_encode ..,SigningKeys.parse_encode ..,
      ?_,by simp [outer],?_,by decide, rfl⟩
  · unfold message
    rw [show RequestSigning.Projection.network call.network = some network from
      RequestSigning.network_iff.mpr rfl]
    rfl
  · simp [tool]
  · simp [tool]

theorem prepared : prepare blake call.payload64 call.message64 = some (payload,transaction) :=
  DetachedSigning.prepare_iff.mpr
    ⟨by decide,by decide,rfl,transaction_size,rfl,rfl⟩

theorem submitted_ok : submit blake sha BodyCodec.encode (tool transaction inner) (tool httpMessage outer)
    call = some wire := by
  unfold submit
  refine Option.bind_eq_some_iff.mpr ⟨_,prepared,?_⟩
  have tx := congrArg Except.toOption transaction_ok
  refine Option.bind_eq_some_iff.mpr ⟨sig,tx,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,headers_ok,rfl⟩

def draft : Privacy.Draft where
  scope := ⟨.browser (some account),true,true,true,account,call.network,"test","test"⟩
  initialAccount := account
  outbound := account
  payload := payload
  signingMessage := transaction
  wellFormed := true
  simulationMatches := true
  localIntentVerified := true
  signatureVerified := true
  publicKeyDecoded := true
  assembled := true
  beforeVerify := 1
  beforeSign := 2
  beforeSend := 3
  expires := 4

theorem network_present : call.network ≠ "" := by
  intro empty
  have eq := congrArg String.toList empty
  change (RequestSigning.identifier network).toList = [] at eq
  rw [RequestSigning.identifier, String.toList_ofList] at eq
  have nonempty (xs : List Char) : RequestSigning.Projection.format xs ≠ [] := by
    apply List.ne_nil_of_length_pos
    simp [RequestSigning.Projection.format,List.length_append]
  exact nonempty _ eq

theorem reached : Privacy.reaches (Privacy.passed (digest blake) draft) .sign
    Privacy.Source.stages = true := by
  refine (Privacy.reaches_signing ..).mpr
    ⟨rfl,transaction_size,?_,rfl,by decide,rfl,by decide,?_,by decide,rfl,rfl⟩
  · dsimp only [draft,transaction]
  exact ⟨rfl,rfl,rfl,by decide,network_present,rfl,Or.inr rfl⟩

def exchange : Protocol.Exchange (digest blake) where
  draft := draft
  reached := reached
  localPayload := payload
  size := payload.length
  selected := account
  nativeNetwork := call.network
  code := artifactHash
  artifact := artifactHash
  canonical := argumentDigest
  arguments := argumentDigest
  keyBound := true
  feeValid := true
  native := by
    intro _
    have lower : 0 < payload.length := by decide
    have size : payload.length ≤ 2097152 := by decide
    have upper : payload.length ≤ 16777216 := by decide
    simp [Privacy.Source.intentChecks,draft,transaction, size, lower, upper]

def sent : Sent context where
  exchange := exchange
  call := call
  tx := tool transaction inner
  http := tool httpMessage outer
  wire := wire
  sent := (Privacy.reaches_submission ..).mpr ⟨reached,rfl,rfl,rfl,by decide⟩
  ok := submitted_ok
  secret := SigningKeys.parse_encode ..
  controller := SigningKeys.parse_encode ..
  prepared := SignatureEncoding.round_trip payload
  authority := rfl
  selected := rfl
  nonce := by
    intro x mem
    change x ∈ ([65,66,67] : Bytes) at mem
    simp at mem
    rcases mem with rfl|rfl|rfl <;> decide
  decoded := concrete.recover (f := wire.fields) valid

def accepted : Accepted := ⟨sent.req,sent.valid⟩

def key : Nat := 0

def events : List (Event context) := [.call sent]

/-- A different ideal key is exposed. Only the synthetic selected key has
    a signing history, with no extra transaction-only signatures. -/
def world : SignerIsolation.World (digest context.blake) where
  history i := if i = key then SignedCalls.history events [] else ⟨[],[]⟩
  exposedKey i := i = 1
  exposedPassword _ := False

theorem recorded : world.history key = SignedCalls.history events [] := rfl

theorem safe : ¬ world.exposedKey key := by change (0 : Nat) ≠ 1; decide

theorem secret_unknown : ¬ Known world (.key key) :=
  fun proof => safe (SignerIsolation.key_iff.mp proof)

theorem released :
    Known world (.signature key (signed context.sha accepted.val)) ∧
    Known world (.signature key (digest context.blake sent.exchange.localPayload)) :=
  SignedCalls.released recorded (s := sent) List.mem_cons_self

theorem path : accepted.val.path = Submission.callPath := rfl

theorem decoded : context.fields accepted.val.body = submitted := by
  obtain ⟨_,evidence⟩ := sent.evidence
  exact evidence.body

theorem attached : context.fields accepted.val.body "signature_b64" = some sig := by
  rw [decoded]
  exact (Submission.overwrite (parts call sig)).2.2.2

theorem bound :
    context.fields accepted.val.body "authority" = some account ∧
    context.fields accepted.val.body "contract_address" = some address ∧
    context.fields accepted.val.body "entrypoint" = some method := by
  rw [decoded]
  exact ⟨rfl,rfl,rfl⟩

theorem no_collision :
    ¬∃ e ∈ events, accepted.val.body ≠ e.req.body ∧
      context.sha accepted.val.body = context.sha e.req.body := by
  rintro ⟨e,seen,ne,_⟩
  obtain rfl := List.mem_singleton.mp seen
  exact ne rfl

/-- The origin alternative is resolved using the actual one-event history,
    without assuming an injective hash function. -/
theorem origin : Sent.Evidence sent sig := by
  obtain ⟨s,seen,_,evidence⟩ :=
    (SignedCalls.origin recorded safe accepted sig path attached released.1).resolve_left no_collision
  have same : s = sent := Event.call.inj (List.mem_singleton.mp seen)
  exact same ▸ evidence

end SoraSwap.SignedExample
