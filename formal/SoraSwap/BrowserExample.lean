/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserIdentity
import SoraSwap.BrowserTransport
import SoraSwap.SignedExample

/-!
A closed browser delivery with an explicit public-environment permission,
a successful estimate after retry and a nonempty charge quote. The key pair
is a published test vector. The HTTP signature covers this fixture's
message, including its SHA-256 body digest.
The outer object uses BodyCodec. The nested fee codec covers only this fixture.
-/
namespace SoraSwap.BrowserExample

open BrowserSubmission (Input Preparation Delivery Response)
open SignedExample (sk pk blake sha tool payload arguments account address method
  network inner sig transaction)
open CallBudget (Target Fee)
open SigningResult.Projection (RunTool)
open DetachedSigning.Projection (Wire digest parts target submit)
open RequestSigning.Projection (request build)
open MutationConsent (Endpoint Flags)

def endpoint : Endpoint := ⟨"https://browser.invalid/api", "https://browser.invalid"⟩

def flags : Flags := fun name =>
  if name = MutationConsent.Projection.testnet then some "1" else none

def selector : Target := ⟨address, method⟩
def code : CallBudget.Code :=
  ⟨String.ofList (List.replicate 64 'a'), String.ofList (List.replicate 64 'b')⟩

def replies : List CallBudget.Reply :=
  [⟨selector, code, 50_000_000, some 100⟩,
   ⟨selector, code, 1_500_000, none⟩,
   ⟨selector, code, 1_875_000, some 1_600_000⟩]

def initial : Fee := ⟨"authority", 1_875_000, []⟩
def quoted : Fee := { initial with charges := [⟨.nexus, "fixture-asset", 0, 1, 1⟩] }

def stable : CallBudget.Stable :=
  ⟨selector, code, "fixture", 100, 900_000, 1_875_000, quoted, SignedExample.argumentDigest⟩

def raw : Privacy.Draft :=
  { SignedExample.draft with
    scope := { SignedExample.draft.scope with requestedEnv := "testnet", signerEnv := "testnet" }
    simulationMatches := false
    beforeVerify := 101
    beforeSign := 102
    beforeSend := 103 }

def prep : Preparation := ⟨raw, selector, some arguments, replies, 100, stable⟩

theorem estimate : CallBudget.estimate selector replies = some (code, 1_875_000) := by
  simp [CallBudget.estimate, CallBudget.quote, replies, CallBudget.candidate, CallBudget.cap,
    CallBudget.minimum, CallBudget.grow]
  <;> decide

theorem scope : prep.draft.scope.Bound :=
  ⟨rfl, rfl, rfl, by decide, SignedExample.network_present, rfl, Or.inr rfl⟩

set_option exponentiation.threshold 512 in
theorem fee_ok : CallBudget.feeOK 1_875_000 quoted := by decide

theorem reached : Privacy.reaches (Privacy.passed (digest blake) prep.draft)
    .sign Privacy.Source.stages := by
  refine (Privacy.reaches_signing ..).mpr
    ⟨?_, SignedExample.transaction_size, ?_, ?_, by decide, rfl, by decide, scope,
      by decide, rfl, rfl⟩
  · simp only [prep, Preparation.draft, CallBudget.checkedDraft, Bool.and_eq_true]
    exact ⟨⟨rfl, decide_eq_true ⟨rfl, rfl, by decide, rfl⟩⟩, fee_ok⟩
  · dsimp only [prep,Preparation.draft,CallBudget.checkedDraft,raw,SignedExample.draft,transaction]
  · exact decide_eq_true estimate

def exchange : Protocol.Exchange (digest blake) :=
  { SignedExample.exchange with
    draft := prep.draft
    reached := reached
    native := SignedExample.exchange.native }

/-- The only charge in this example has integer amount one. -/
def writeFee (fee : Fee) :=
  let limits := if fee.charges.isEmpty then "[]" else
    "[{\"asset_definition_id\":\"fixture-asset\",\"kind\":{\"kind\":\"nexus\",\"value\":null},\"max_amount\":\"1\"}]"
  "{\"payer\":\"authority\",\"value\":{\"charge_limits\":" ++ limits ++
    ",\"gas_limit\":" ++ toString fee.gas ++ "}}"

def readFee (text : String) : Option Fee :=
  if text = writeFee quoted then some quoted else
  if text = writeFee initial then some initial else none

def context : SignedCalls.Context :=
  ⟨sk, pk, blake, sha, BodyCodec.encode, BodyCodec.decode⟩

theorem concrete : BodyCodec.Codec context := ⟨rfl, rfl⟩

def make (http : RunTool) (permit : Flags) : Input context where
  prep := prep
  norm := id
  flags := permit
  deployment := .valid endpoint
  signer := some endpoint
  native := fun _ _ => ⟨exchange, rfl⟩
  writeFee := writeFee
  readFee := readFee
  feeCodec := by change readFee (writeFee quoted) = some quoted; simp [readFee]
  tx := tool transaction inner
  http := http
  secret := SignedExample.call.secret
  pub := SignedExample.call.pub
  secretKey := SignedExample.sent.secret
  controller := SignedExample.sent.controller
  timestamp := 103
  nonce := SignedExample.call.nonce

/-- The placeholder HTTP tool has no influence on the call. -/
def outer : SigningFiles.Bytes :=
  [0xf0, 0x0c, 0xdf, 0x5c, 0xca, 0x5d, 0x85, 0x4d,
   0x3a, 0x30, 0x5e, 0x10, 0xb4, 0xe1, 0x1a, 0x7e,
   0x2c, 0x06, 0xf2, 0xae, 0x54, 0xbb, 0x13, 0x73,
   0x64, 0x57, 0x90, 0x58, 0xcb, 0xd3, 0x74, 0xea,
   0xe5, 0x2d, 0x19, 0x6d, 0x9c, 0xaa, 0x83, 0x4f,
   0xb1, 0x41, 0x2f, 0x51, 0x5f, 0xc7, 0xb0, 0xf7,
   0x8b, 0x12, 0x1c, 0x1f, 0x31, 0xb8, 0x95, 0xf6,
   0x79, 0xf4, 0x0c, 0x8e, 0xae, 0x34, 0x93, 0x04]

def call := (make (tool [] outer) flags).call
def submitted := Submission.assemble (parts call sig)
def body := BodyCodec.encode submitted
def httpMessage := CanonicalRequest.signed sha (request network (target call body))
def input : Input context := make (tool httpMessage outer) flags
def wire : Wire := ⟨submitted, body, RequestSigning.fields pk outer (target call body)⟩

theorem call_eq : input.call = call := rfl

theorem headers_ok : build sha (tool httpMessage outer) call.network call.secret call.pub
    (target call body) = some wire.headers := by
  refine RequestSigning.build_iff.mpr
    ⟨httpMessage, sk, pk, outer, [], [], [], ?_, SigningKeys.parse_encode ..,
      SigningKeys.parse_encode .., ?_, by simp [outer], ?_, by decide, rfl⟩
  · unfold RequestSigning.Projection.message
    rw [show RequestSigning.Projection.network call.network = some network from
      RequestSigning.network_iff.mpr rfl]
    rfl
  · simp [tool]
  · simp [tool]

theorem submitted_ok : submit context.blake context.sha context.json input.tx input.http
    input.call = some wire := by
  rw [call_eq, concrete.json]
  unfold submit
  refine Option.bind_eq_some_iff.mpr ⟨_, SignedExample.prepared, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨sig, congrArg Except.toOption SignedExample.transaction_ok, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, headers_ok, rfl⟩

theorem destination : input.attempt.destination = some endpoint := by
  refine MutationConsent.key_iff.mpr ⟨?_, reached⟩
  refine ⟨⟨some account, rfl⟩, .inr ⟨rfl, ?_⟩, ?_, scope, ?_⟩
  · intro cfg h
    have same : endpoint = cfg := Option.some.inj h
    rw [same]
  · change "testnet" ≠ ""
    decide
  · change MutationConsent.Consent flags "testnet"
    exact ⟨fun eq => (by contradiction), fun _ => rfl⟩

theorem recorded : BrowserSignatures.record input.attempt = some exchange := by
  unfold BrowserSignatures.record
  split
  · rename_i missing
    rw [destination] at missing
    contradiction
  · rfl

theorem success : input.send = some (exchange, wire) :=
  (Input.send_iff ..).mpr
    ⟨recorded, ⟨(Privacy.reaches_submission ..).mpr
      ⟨reached, rfl, rfl, rfl, by decide⟩, rfl⟩, submitted_ok⟩

-- Kernel reduction scans the full serialized nested fee, including the charge list.
set_option maxRecDepth 4096 in
theorem fragments : BodyCodec.Fragments input where
  payload := by
    intro s eq
    change some arguments = some s at eq
    cases eq
    decide
  fee := by
    change BodyCodec.framed (writeFee quoted)
    decide

def delivery : Delivery context := BodyCodec.delivery concrete success fragments

/-- Resolve the fixture authority to the public controller's commitment
    and exercise both lookup premises on an actual successful delivery. -/
theorem header :
    AccountHeader.ValidV1 delivery.wire.headers.account ∧
    delivery.wire.headers.account.utf8ByteSize = 102 ∧
    delivery.wire.headers.account = AccountHeader.encode pk.val := by
  let resolve := fun name : String =>
    if name = account then some (AccountHeader.identifier pk.val) else none
  have cli : resolve delivery.input.prep.raw.scope.account =
      SignerCommitment.Projection.account AccountHeader.blake (SignerCommitment.Projection.ed pk) :=
    (SignerCommitment.header_derivation pk).symm
  have native : delivery.exchange.keyBound = SignerCommitment.Projection.binds
      AccountHeader.blake (resolve delivery.exchange.selected)
      (some (SignerCommitment.Projection.ed pk)) := by
    symm
    exact SignerCommitment.bound_iff.mpr ⟨_, _, rfl, rfl, SignerCommitment.header_derivation pk⟩
  obtain ⟨_, _, _, valid, len, _, text, _⟩ :=
    BrowserIdentity.delivered (d := delivery) (resolve := resolve) cli native
  exact ⟨valid, len, text⟩

theorem recovered :
    BrowserTransport.observe (BrowserDisclosure.transport wire) =
      BrowserTransport.disclosed delivery :=
  (BrowserTransport.sent concrete success fragments).1

theorem bound : BrowserSubmission.Bound delivery sig := by
  obtain ⟨s, evidence⟩ := delivery.sent.evidence
  have attached : context.fields delivery.sent.req.body "signature_b64" = some sig := by
    rw [evidence.body]
    exact (Submission.overwrite (parts call sig)).2.2.2
  have same : s = sig := Option.some.inj (evidence.signature.symm.trans attached)
  exact BrowserSubmission.bound (same ▸ evidence)

/-- The optional payload is present and the charge quote is used in place
    of the initial empty charge list. -/
theorem quoted_call :
    context.fields delivery.sent.req.body "payload" = some "{\"amount\":\"1\"}" ∧
    input.original "fee_payment" = some (writeFee initial) ∧
    (context.fields delivery.sent.req.body "fee_payment").bind readFee = some quoted ∧
    quoted.charges ≠ [] := by
  refine ⟨bound.payload, ?_, bound.decodedFee, by decide⟩
  change some (writeFee ⟨"authority", prep.gas, []⟩) = _
  have gas : prep.gas = 1_875_000 := bound.gas
  rw [gas]
  rfl

def expected := String.ofList (List.replicate 64 'd')
def response : Response := ⟨stable, expected, expected, expected, expected⟩

theorem admitted : BrowserSubmission.checks delivery expected response := by
  simp only [BrowserSubmission.checks, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨decide_eq_true rfl, rfl⟩, rfl⟩

/-- The same four hashes cannot make a different quote acceptable. -/
theorem changed_fee {fee : Fee} (different : fee ≠ quoted) :
    BrowserSubmission.checks delivery expected
      { response with stable := { stable with fee := fee } } = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have same := ((BrowserSubmission.admitted ..).mp ok).2.1
  exact different (congrArg CallBudget.Stable.fee same)

/-- Leaving the public flag unset stops the very same browser request. -/
theorem disabled :
    (make (tool httpMessage outer) (fun _ => none)).send = none :=
  BrowserSubmission.disabled (by rfl)

end SoraSwap.BrowserExample
