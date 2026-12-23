/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverWire

/-! Check the browser path with the synthetic network and timestamp,
the fixed RFC 8032 test controller, and the signed cover transaction.
The simulated tools recognize only the expected outputs. Public
signature verification is independent of those tools. -/
namespace CoverPayment
open SoraSwap
open SignedExample (blake sha sk pk network tool)
open BrowserExample (context concrete flags)
open BrowserSubmission (Input Delivery Preparation)
open DetachedSigning.Projection (digest target submit Wire)
open RequestSigning.Projection (request build)
open SignatureEncoding (encode codec)
open CanonicalRequest (Accepted signed)
open SigningFiles (Bytes)

set_option exponentiation.threshold 512
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def selector : CallBudget.Target := ⟨address,method⟩
def revision : CallBudget.Code :=
  ⟨ArgumentHash.hex code,"53704f53d8ca5eef21077f3f678b89dcd3d248a7ad25eb5e33514743dcd72ca5"⟩
def raw : Privacy.Draft :=
  {BrowserExample.raw with
   scope := {BrowserExample.raw.scope with caller := .browser (some account), account := account}
   initialAccount := account, outbound := account, payload := payload, signingMessage := transaction}
def prep : Preparation :=
  ⟨raw,selector,some args,
   BrowserExample.replies.map (fun r => {r with target := selector,code := revision}),100,
   {BrowserExample.stable with target := selector, code := revision, payloadDigest := commitment, fee := BrowserExample.initial}⟩

theorem scope : prep.draft.scope.Bound :=
  ⟨rfl,rfl,rfl,accountReady,SignedExample.network_present,rfl,Or.inr rfl⟩

theorem reached : Privacy.reaches (Privacy.passed (digest blake) prep.draft)
    .sign Privacy.Source.stages := by
  refine (Privacy.reaches_signing ..).mpr
    ⟨?_,PayloadHash.signing_length payload,rfl,?_,by decide,rfl,by decide,
     scope,by decide,rfl,rfl⟩
  · simp only [prep,Preparation.draft,CallBudget.checkedDraft,Bool.and_eq_true]
    exact ⟨⟨rfl,decide_eq_true ⟨trivial,rfl,by decide,rfl⟩⟩,rfl⟩
  · apply decide_eq_true
    simp [prep,BrowserExample.replies,CallBudget.estimate,CallBudget.quote,CallBudget.candidate,
      CallBudget.cap,CallBudget.minimum,CallBudget.grow,BrowserExample.stable] <;> decide

def exchange : Protocol.Exchange (digest blake) where
  draft := prep.draft
  reached := reached
  localPayload := payload
  size := payload.length
  selected := account
  nativeNetwork := SignedExample.call.network
  code := revision.codeHash
  artifact := revision.codeHash
  canonical := commitment
  arguments := commitment
  keyBound := true
  feeValid := true
  native := by
    intro _
    simp [Privacy.Source.intentChecks,prep,Preparation.draft,CallBudget.checkedDraft,raw,
      BrowserExample.raw,SignedExample.draft,transaction,payloadLength]

def make (http : SigningResult.Projection.RunTool) : Input context :=
  {BrowserExample.make http flags with
   prep := prep
   native := fun _ _ => ⟨exchange,rfl⟩
   feeCodec := by change BrowserExample.readFee (BrowserExample.writeFee BrowserExample.initial) = _
                  decide +kernel
   tx := tool transaction inner}

def submission := (make (tool [] [])).call
def bodyFields := Submission.assemble (DetachedSigning.Projection.parts submission (encode inner))
def body := BodyCodec.encode bodyFields
def message := signed sha (request network (target submission body))

def outer : Bytes := [
  199,8,70,118,181,255,10,108,43,218,20,218,
  185,221,205,30,197,166,63,110,168,201,227,58,
  92,32,187,131,253,127,226,241,254,253,146,150,
  106,220,47,10,196,236,201,208,169,163,38,172,
  1,96,149,71,62,248,19,201,100,244,40,153,
  7,91,20,15]

def input := make (tool message outer)
def wire : Wire := ⟨bodyFields,body,RequestSigning.fields pk outer (target submission body)⟩

theorem destination : input.attempt.destination = some BrowserExample.endpoint := by
  refine MutationConsent.key_iff.mpr ⟨?_,reached⟩
  refine ⟨⟨some account, rfl⟩, .inr ⟨rfl, ?_⟩, ?_, scope, ?_⟩
  · intro cfg h
    have same : BrowserExample.endpoint = cfg := Option.some.inj h
    rw [same]
  · change "testnet" ≠ ""
    decide
  · change MutationConsent.Consent flags "testnet"
    exact ⟨fun eq => (by contradiction),fun _ => rfl⟩

theorem submitted : input.send = some (exchange,wire) := by
  have recorded : BrowserSignatures.record input.attempt = some exchange := by
    unfold BrowserSignatures.record
    split
    · rename_i missing
      rw [destination] at missing
      contradiction
    · rfl
  have innerOK : SigningKeys.Projection.sign codec (tool transaction inner)
      "detached transaction signing" submission.secret (some submission.pub)
      transaction = .ok (encode inner) := by
    apply (SigningResult.released_iff (c := codec) SignatureEncoding.round_trip).mpr
    refine ⟨sk,pk,inner,[],[],[],SigningKeys.parse_encode ..,SigningKeys.parse_encode ..,
      ?_,by simp [inner],?_,rfl⟩ <;> simp [tool]
  have headers : build sha (tool message outer) submission.network submission.secret submission.pub
      (target submission body) = some wire.headers := by
    refine RequestSigning.build_iff.mpr
      ⟨message,sk,pk,outer,[],[],[],?_,SigningKeys.parse_encode ..,SigningKeys.parse_encode ..,
        ?_,by simp [outer],?_,by decide,rfl⟩
    · unfold RequestSigning.Projection.message
      rw [show RequestSigning.Projection.network submission.network = some network from
        RequestSigning.network_iff.mpr rfl]
      rfl
    · simp [tool]
    · simp [tool]
  refine (Input.send_iff ..).mpr
    ⟨recorded,⟨(Privacy.reaches_submission ..).mpr ⟨reached,rfl,rfl,rfl,by decide⟩,rfl⟩,?_⟩
  have prepared : DetachedSigning.Projection.prepare blake submission.payload64 submission.message64 =
      some (payload,transaction) := DetachedSigning.prepare_iff.mpr
    ⟨List.ne_nil_of_length_pos limits.2.2,by rw [payloadLength]; decide,rfl,
      PayloadHash.signing_length payload,rfl,rfl⟩
  rw [show input.call = submission from rfl,concrete.json]
  unfold submit
  refine Option.bind_eq_some_iff.mpr ⟨_,prepared,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,congrArg Except.toOption innerOK,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,headers,rfl⟩

def delivery : Delivery context := BodyCodec.delivery concrete submitted
  ⟨by
     intro s h
     change some args = some s at h
     cases h
     decide +kernel,
   by change BodyCodec.framed (BrowserExample.writeFee BrowserExample.initial); decide +kernel⟩

def accepted : Accepted := ⟨delivery.sent.req,delivery.sent.valid⟩

theorem decoded : BodyCodec.decode delivery.sent.req.body = delivery.wire.fields := by
  obtain ⟨_,ok⟩ := BrowserSubmission.submitted delivery
  exact ok.evidence.body

theorem attached : context.fields delivery.sent.req.body "signature_b64" = some (encode inner) := by
  rw [concrete.fields,decoded]
  rfl

end CoverPayment
