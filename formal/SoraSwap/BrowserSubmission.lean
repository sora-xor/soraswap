/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignedCalls
import SoraSwap.BrowserSignatures

/-!
Browser mutations using gas estimation, after address resolution. Assemble
the input of the detached signer from the same fields as the budget check.
The native intent checker, normalized environments, clocks, decoded replies,
configured credentials, fee codec, JSON and tool observations are inputs.
A sent request can precede a rejected response. Nothing here implies user
consent, cryptographic validity, execution, actual charges or replay safety.
-/
namespace SoraSwap.BrowserSubmission

open SignedCalls (Context Sent)
open BrowserSignatures (Attempt record)
open MutationConsent (Endpoint Deployment Flags Allowed)
open CallBudget (Target Reply Stable Fee)
open DetachedSigning.Projection (Call Wire digest submit)
open SigningResult.Projection (RunTool)
open SignatureEncoding (encode)
open Privacy (Draft reaches passed)
open Privacy.Source (stages)

variable {c : Context}

/-- Inputs to the estimated browser branch. The prepared fee and code
    arrive from upstream and need not agree with the simulations. -/
structure Preparation where
  raw : Draft
  target : Target
  payload : Option String
  replies : List Reply
  created : Nat
  stable : Stable

def Preparation.draft (p : Preparation) : Draft :=
  CallBudget.checkedDraft p.raw p.target p.replies p.created p.stable

/-- A failed estimate leaves no usable gas budget. The checked draft
    prevents that case from reaching the signer. -/
def Preparation.gas (p : Preparation) :=
  ((CallBudget.estimate p.target p.replies).map Prod.snd).getD 0

structure Input (c : Context) where
  prep : Preparation
  norm : String → String
  flags : Flags
  deployment : Deployment
  signer : Option Endpoint
  native : ∀ url, MutationConsent.reachesKey norm flags deployment signer (digest c.blake)
    prep.draft = some url → {e : Protocol.Exchange (digest c.blake) // e.draft = prep.draft}
  writeFee : Fee → String
  readFee : String → Option Fee
  feeCodec : readFee (writeFee prep.stable.fee) = some prep.stable.fee
  tx : RunTool
  http : RunTool
  secret : String
  pub : String
  secretKey : SigningKeys.Projection.parse .secret secret = some c.sk
  controller : SigningKeys.Projection.parse .verification pub = some c.pk
  timestamp : Nat
  nonce : List UInt8

namespace Input

def attempt (i : Input c) : Attempt (digest c.blake) :=
  ⟨i.norm, i.flags, i.deployment, i.signer, i.prep.draft, i.native⟩

/-- Initial gas intent has empty limits. Only the later submission
    dictionary can replace it with the quoted limits. -/
def original (i : Input c) : Submission.Fields
  | "authority" => some i.prep.raw.initialAccount
  | "contract_address" => some i.prep.target.address
  | "entrypoint" => some i.prep.target.entrypoint
  | "payload" => i.prep.payload
  | "creation_time_ms" => some (toString i.prep.created)
  | "transaction_ttl_ms" => some (toString CallBudget.window)
  | "fee_payment" => some (i.writeFee ⟨"authority", i.prep.gas, []⟩)
  | _ => none

def call (i : Input c) : Call :=
  ⟨i.original, i.writeFee i.prep.stable.fee, encode i.prep.raw.payload,
    encode i.prep.raw.signingMessage, i.secret, i.pub, i.prep.raw.scope.network,
    i.timestamp, i.nonce⟩

/-- The canonical request validator accepts nonempty printable ASCII
    without spaces, up to 256 bytes. The nonce generator is external. -/
def nonceAllowed (bs : List UInt8) : Bool :=
  decide (0 < bs.length ∧ bs.length ≤ 256) &&
    bs.all fun b => decide (33 ≤ b.toNat ∧ b.toNat ≤ 126)

/-- Retain the actual exchange selected by the browser attempt, even
    when another attempt could have signed an identical message. -/
def send (i : Input c) : Option (Protocol.Exchange (digest c.blake) × Wire) := do
  let e ← record i.attempt
  if reaches (passed (digest c.blake) e.draft) .send stages ∧ nonceAllowed i.nonce then
    let wire ← submit c.blake c.sha c.json i.tx i.http i.call
    some (e, wire)
  else none

theorem send_iff (i : Input c) (e : Protocol.Exchange (digest c.blake)) (w : Wire) :
    i.send = some (e, w) ↔
      record i.attempt = some e ∧
      (reaches (passed (digest c.blake) e.draft) .send stages ∧ nonceAllowed i.nonce) ∧
      submit c.blake c.sha c.json i.tx i.http i.call = some w := by
  unfold send
  simp only [Option.bind_eq_bind]
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, seen, result⟩
    split at result
    · rename_i live
      obtain ⟨wire, ok, eq⟩ := Option.bind_eq_some_iff.mp result
      cases eq
      exact ⟨seen, live, ok⟩
    · contradiction
  · rintro ⟨seen, live, ok⟩
    exact ⟨e, seen, by simp [live, ok]⟩

end Input

/-- Assume the decoder round-trips only the actual submitted object. -/
structure Delivery (c : Context) where
  input : Input c
  exchange : Protocol.Exchange (digest c.blake)
  wire : Wire
  success : input.send = some (exchange, wire)
  decoded : c.fields (c.json wire.fields) = wire.fields

namespace Delivery

theorem recorded (d : Delivery c) : record d.input.attempt = some d.exchange :=
  ((Input.send_iff ..).mp d.success).1

theorem draft (d : Delivery c) : d.exchange.draft = d.input.prep.draft :=
  (BrowserSignatures.recorded d.recorded).1

theorem gates (d : Delivery c) :
    reaches (passed (digest c.blake) d.input.prep.draft) .send stages := by
  rw [← d.draft]
  exact ((Input.send_iff ..).mp d.success).2.1.1

theorem nonce_ok (d : Delivery c) :
    (0 < d.input.nonce.length ∧ d.input.nonce.length ≤ 256) ∧
      ∀ b ∈ d.input.nonce, 33 ≤ b.toNat ∧ b.toNat ≤ 126 := by
  simpa only [Input.nonceAllowed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using
    ((Input.send_iff ..).mp d.success).2.1.2

/-- The two independent authority checks imply that the account used to
    construct the original request is also the outbound account. -/
def sent (d : Delivery c) : Sent c where
  exchange := d.exchange
  call := d.input.call
  tx := d.input.tx
  http := d.input.http
  wire := d.wire
  sent := ((Input.send_iff ..).mp d.success).2.1.1
  ok := ((Input.send_iff ..).mp d.success).2.2
  secret := d.input.secretKey
  controller := d.input.controller
  prepared := by rw [d.draft]; exact SignatureEncoding.round_trip _
  authority := by
    obtain ⟨_, _, _, _, _, _, _, _, _, first, last⟩ :=
      (Privacy.reaches_signing ..).mp ((Privacy.reaches_submission ..).mp d.gates).1
    rw [d.draft]
    exact congrArg some (first.trans last.symm)
  selected := by rw [d.draft]; rfl
  nonce := d.nonce_ok.2
  decoded := d.decoded

end Delivery

theorem disabled {i : Input c} (off : BrowserSignatures.enabled i.attempt = false) :
    i.send = none := by
  rw [Input.send, BrowserSignatures.disabled_record off]
  rfl

abbrev Delivery.prep (d : Delivery c) := d.input.prep

def Authorized (i : Input c) : Prop :=
  ∃ url, i.attempt.destination = some url ∧
    Allowed i.norm i.flags i.deployment i.signer i.prep.raw.scope url ∧
    ∀ cfg, i.signer = some cfg → url.origin = cfg.origin

theorem authorized (d : Delivery c) : Authorized d.input := by
  obtain ⟨_, url, reached, allowed⟩ := BrowserSignatures.recorded d.recorded
  refine ⟨url, reached, allowed, ?_⟩
  intro cfg chosen
  have dispatch := MutationConsent.dispatched.mpr allowed
  change d.input.attempt.signer = some cfg at chosen
  rw [chosen] at dispatch
  exact MutationConsent.configured_origin dispatch

/-- Preserve all original fields except the four overwritten by the
    detached signing dictionary. This is derived from the actual output. -/
theorem unchanged (d : Delivery c) (key : String)
    (keep : key ∉ ["transaction_payload_b64", "fee_payment", "public_key_hex", "signature_b64"]) :
    c.fields d.sent.req.body key = d.input.original key := by
  obtain ⟨_, evidence⟩ := d.sent.evidence
  obtain ⟨_, _, _, _, _, _, _, link⟩ := DetachedSigning.linked d.sent.ok
  rw [evidence.body, link.original key keep]
  rfl

/-- A single delivery witnesses the permission, simulation, quote,
    pre-send clock checks, both signing tools and the decoded wire fields. -/
structure Bound (d : Delivery c) (sig : String) : Prop where
  permission : Authorized d.input
  budget : CallBudget.Bound d.prep.target d.prep.replies d.prep.created d.prep.stable
  estimate : CallBudget.estimate d.prep.target d.prep.replies =
    some (d.prep.stable.code, d.prep.stable.gas)
  gas : d.prep.gas = d.prep.stable.fee.gas
  verifyTime : d.prep.raw.beforeVerify < d.prep.stable.created + d.prep.stable.ttl
  signTime : d.prep.raw.beforeSign < d.prep.stable.created + d.prep.stable.ttl
  sendTime : d.prep.raw.beforeSend < d.prep.stable.created + d.prep.stable.ttl
  evidence : d.sent.Evidence sig
  authority : c.fields d.sent.req.body "authority" = some d.prep.raw.scope.account
  selected : d.exchange.selected = d.prep.raw.scope.account
  network : d.exchange.nativeNetwork = d.prep.raw.scope.network
  address : c.fields d.sent.req.body "contract_address" = some d.prep.stable.target.address
  entry : c.fields d.sent.req.body "entrypoint" = some d.prep.stable.target.entrypoint
  payload : c.fields d.sent.req.body "payload" = d.prep.payload
  transaction : c.fields d.sent.req.body "transaction_payload_b64" = some (encode d.prep.raw.payload)
  created : c.fields d.sent.req.body "creation_time_ms" = some (toString d.prep.stable.created)
  ttl : c.fields d.sent.req.body "transaction_ttl_ms" = some (toString d.prep.stable.ttl)
  fee : c.fields d.sent.req.body "fee_payment" = some (d.input.writeFee d.prep.stable.fee)
  decodedFee : (c.fields d.sent.req.body "fee_payment").bind d.input.readFee =
    some d.prep.stable.fee

theorem bound {d : Delivery c} {sig : String} (signed : d.sent.Evidence sig) : Bound d sig := by
  obtain ⟨sign, _, _, _, last⟩ := (Privacy.reaches_submission ..).mp d.gates
  obtain ⟨budget, verifyTime, signTime, _⟩ := CallBudget.signing sign
  obtain ⟨_, _, _, simulated, _, _, _, _, _, first, _⟩ := (Privacy.reaches_signing ..).mp sign
  have estimate : CallBudget.estimate d.prep.target d.prep.replies =
      some (d.prep.stable.code, d.prep.stable.gas) := of_decide_eq_true simulated
  obtain ⟨_, account, network, _⟩ :=
    Privacy.intent_before_signature _ _ _ _ _ _ _ _ _ _ _ _ d.exchange.native d.exchange.reached
  rw [d.draft] at account network
  have same : d.prep.stable.target = d.prep.target := budget.1
  have created : d.prep.stable.created = d.prep.created := budget.2.1
  have ttl : d.prep.stable.ttl = CallBudget.window := budget.2.2.2.1
  refine ⟨authorized d, budget, estimate, ?_, verifyTime, signTime, ?_, signed, ?_, account.symm,
    network.symm, ?_, ?_, unchanged d "payload" (by decide), ?_, ?_, ?_, signed.fee, ?_⟩
  · have quote : CallBudget.SafeQuote d.prep.stable.gas d.prep.stable.fee :=
      budget.2.2.2.2.2.2.2.2.2
    rw [Preparation.gas, estimate, quote.2.1]
    rfl
  · rw [created, ttl]
    exact last
  · rw [unchanged _ _ (by decide)]
    exact congrArg some first
  · rw [same, unchanged _ _ (by decide)]
    rfl
  · rw [same, unchanged _ _ (by decide)]
    rfl
  · have sent := signed.payload
    change _ = some (encode d.exchange.draft.payload) at sent
    rw [d.draft] at sent
    exact sent
  · rw [created, unchanged _ _ (by decide)]
    rfl
  · rw [ttl, unchanged _ _ (by decide)]
    rfl
  · rw [signed.fee]
    exact d.input.feeCodec

theorem submitted (d : Delivery c) : ∃ sig, Bound d sig := by
  obtain ⟨sig, signed⟩ := d.sent.evidence
  exact ⟨sig, bound signed⟩

/-! Admission is a subsequent check on decoded response fields. The
    expected hash is the result supplied by the local intent verifier. -/

structure Response where
  stable : Stable
  tx : String
  entry : String
  receiptTx : String
  receiptEntry : String

def checks (d : Delivery c) (expected : String) (r : Response) : Bool :=
  decide (r.stable = d.prep.stable) &&
    !Privacy.Source.denyReceipt r.tx r.entry r.receiptTx r.receiptEntry &&
    !Privacy.Source.denyAdmission r.tx r.entry expected

/-- A successful response binds both pairs of hashes to the local result
    and the receipted fee to the one in the signed request. -/
theorem admitted (d : Delivery c) (expected : String) (r : Response) :
    checks d expected r ↔
      (∃ sig, Bound d sig) ∧ r.stable = d.prep.stable ∧
      CallBudget.Bound d.prep.target d.prep.replies d.prep.created r.stable ∧
      (c.fields d.sent.req.body "fee_payment").bind d.input.readFee = some r.stable.fee ∧
      d.prep.raw.beforeSend < r.stable.created + r.stable.ttl ∧
      r.tx = expected ∧ r.entry = expected ∧
        r.receiptTx = expected ∧ r.receiptEntry = expected := by
  simp only [checks, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨same, receipt⟩, localHash⟩
    obtain ⟨budget, stable, time, hashes⟩ :=
      CallBudget.accepted d.gates same receipt localHash
    obtain ⟨sig, proof⟩ := submitted d
    refine ⟨⟨sig, proof⟩, stable, budget, ?_, time, hashes⟩
    rw [stable]
    exact proof.decodedFee
  · rintro ⟨_, same, _, _, _, hashes⟩
    obtain ⟨receipt, localHash⟩ := (Privacy.admission_hash_binding ..).mpr hashes
    exact ⟨⟨decide_eq_true same, receipt⟩, localHash⟩

/-- A single key can also sign calls outside this estimated browser path.
    Preserve interleaving and allow transaction-only signatures in extra. -/
inductive Event (c : Context) where
  | browser (d : Delivery c)
  | other (e : SignedCalls.Event c)

def Event.project : Event c → SignedCalls.Event c
  | .browser d => .call d.sent
  | .other e => e

def history (events : List (Event c)) (extra : SignedCalls.Extra c) :=
  SignedCalls.history (events.map Event.project) extra

open SignerIsolation (Known World)
open CanonicalRequest (Accepted signed)

variable {world : World (digest c.blake)} {key : Nat} {events : List (Event c)}
  {extra : SignedCalls.Extra c}

/-- Both domains are released, irrespective of the admission response. -/
theorem released (complete : world.history key = history events extra)
    {d : Delivery c} (seen : .browser d ∈ events) :
    Known world (.signature key (signed c.sha d.sent.req)) ∧
    Known world (.signature key (digest c.blake d.exchange.localPayload)) :=
  SignedCalls.released complete (s := d.sent) (List.mem_map.mpr ⟨_, seen, rfl⟩)

/-- A known HTTP signature for a submission with an unexposed key has
    three possible explanations. If it comes from the estimated browser
    path, recover all the checks for the very same request. -/
theorem origin (complete : world.history key = history events extra)
    (safe : ¬ world.exposedKey key) (r : Accepted) (sig : String)
    (path : r.val.path = Submission.callPath)
    (attached : c.fields r.val.body "signature_b64" = some sig)
    (known : Known world (.signature key (signed c.sha r.val))) :
    (∃ e ∈ events, r.val.body ≠ e.project.req.body ∧
      c.sha r.val.body = c.sha e.project.req.body) ∨
    (∃ s : Sent c, .other (.call s) ∈ events ∧ r.val = s.req ∧ s.Evidence sig) ∨
    ∃ d : Delivery c, .browser d ∈ events ∧ r.val = d.sent.req ∧ Bound d sig := by
  rcases SignedCalls.origin complete safe r sig path attached known with
    ⟨e, seen, collision⟩ | ⟨s, seen, eq, proof⟩
  · obtain ⟨event, mem, rfl⟩ := List.mem_map.mp seen
    exact .inl ⟨event, mem, collision⟩
  · obtain ⟨event, mem, matched⟩ := List.mem_map.mp seen
    cases event with
    | browser d =>
      have same : d.sent = s := SignedCalls.Event.call.inj matched
      subst s
      exact .inr (.inr ⟨d, mem, eq, bound proof⟩)
    | other e =>
      change e = .call s at matched
      subst e
      exact .inr (.inl ⟨s, mem, eq, proof⟩)

end SoraSwap.BrowserSubmission
