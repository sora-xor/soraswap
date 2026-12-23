/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmAuditExamples
import SoraSwap.KeyContinuityExamples

/-!
Synthetic browser fixture for signed escrow and intent approvals.
The target, nonempty JSON payload and nonce vary. Gas replies, signer
configuration and argument-sensitive mock signing tools are fixed.
No cryptographic validity of their fixture bytes is asserted.
-/
namespace SoraSwap.EscrowBrowser

open SignedExample (blake sha sk pk network tool)
open BrowserExample (context concrete flags)
open BrowserSubmission (Input Delivery Preparation)
open DetachedSigning.Projection (digest target parts submit Wire)
open RequestSigning.Projection (request build)
open SignatureEncoding (encode codec)
open DlmmAuditExamples (inner outer)
open CanonicalRequest (Accepted signed)
open KeyContinuityExamples (decode file key frozen)

set_option maxRecDepth 16384

inductive Phase where
  | deposit | fill
  deriving DecidableEq

def targetIntent : Phase → CallBudget.Target
  | .deposit => ⟨"intents.settlement_router","open_intent"⟩
  | .fill => ⟨"intents.settlement_router","fill_intent"⟩

def text : Phase → String
  | .deposit => "{\"intent_id\":\"order\",\"input_asset\":\"base\",\"output_asset\":\"sale\",\"amount_in\":\"11\",\"min_out\":\"4\",\"solver_fee_bps\":\"1500\",\"deadline_slot\":\"10\",\"nonce\":\"5\"}"
  | .fill => "{\"intent_id\":\"order\",\"amount_out\":\"4\"}"

def nonce : Phase → SigningFiles.Bytes
  | .deposit => [71]
  | .fill => [72]

def payload (r : Phase) := (text r).toUTF8.data.toList
def tx (r : Phase) := digest blake (payload r)

def prep (r : Phase) : Preparation :=
  ⟨{ BrowserExample.raw with payload := payload r, signingMessage := tx r },targetIntent r,some (text r),
    BrowserExample.replies.map (fun x => {x with target := targetIntent r}),100,
    { BrowserExample.stable with target := targetIntent r, payloadDigest := "synthetic" }⟩

theorem reached (r : Phase) : Privacy.reaches (Privacy.passed (digest blake) (prep r).draft)
    .sign Privacy.Source.stages := by
  refine (Privacy.reaches_signing ..).mpr
    ⟨?_,PayloadHash.signing_length (payload r),rfl,?_,by cases r <;> decide,rfl,by cases r <;> decide,
      BrowserExample.scope,by cases r <;> decide,rfl,rfl⟩
  · simp only [prep,Preparation.draft,CallBudget.checkedDraft,Bool.and_eq_true]
    exact ⟨⟨rfl,decide_eq_true ⟨trivial,rfl,by decide,rfl⟩⟩,BrowserExample.fee_ok⟩
  · cases r <;> decide +kernel

def exchange (r : Phase) : Protocol.Exchange (digest blake) :=
  { BrowserExample.exchange with
    draft := (prep r).draft
    reached := reached r
    localPayload := payload r
    size := (payload r).length
    canonical := "synthetic"
    arguments := "synthetic"
    native := by
      intro _
      have lower : 0 < (payload r).length := by cases r <;> decide
      have size : (payload r).length ≤ 2097152 := by cases r <;> decide
      have upper : (payload r).length ≤ 16777216 := by cases r <;> decide
      simp [Privacy.Source.intentChecks,prep,Preparation.draft,CallBudget.checkedDraft,
        BrowserExample.exchange,BrowserExample.raw,SignedExample.exchange,SignedExample.draft,
        tx,size,lower,upper] }

def make (r : Phase) (http : SigningResult.Projection.RunTool) : Input context :=
  { BrowserExample.make http flags with
    prep := prep r
    native := fun _ _ => ⟨exchange r,rfl⟩
    nonce := nonce r
    tx := tool (tx r) inner }

def call (r : Phase) := (make r (tool [] outer)).call
def bodyFields (r : Phase) := Submission.assemble (parts (call r) (encode inner))
def body (r : Phase) := BodyCodec.encode (bodyFields r)
def message (r : Phase) := signed sha (request network (target (call r) (body r)))
def input (r : Phase) := make r (tool (message r) outer)
def wire (r : Phase) : Wire :=
  ⟨bodyFields r,body r,RequestSigning.fields pk outer (target (call r) (body r))⟩

theorem success (r : Phase) : (input r).send = some (exchange r,wire r) := by
  have sent : (input r).attempt.destination = some BrowserExample.endpoint := by
    refine MutationConsent.key_iff.mpr ⟨?_,reached r⟩
    exact (MutationConsent.key_iff.mp BrowserExample.destination).1
  have recorded : BrowserSignatures.record (input r).attempt = some (exchange r) := by
    unfold BrowserSignatures.record
    split
    · rename_i missing
      rw [sent] at missing
      contradiction
    · rfl
  have innerOK : SigningKeys.Projection.sign codec (tool (tx r) inner)
      "detached transaction signing" (call r).secret (some (call r).pub) (tx r) = .ok (encode inner) := by
    apply (SigningResult.released_iff (c := codec) SignatureEncoding.round_trip).mpr
    refine ⟨sk,pk,inner,[],[],[],SigningKeys.parse_encode ..,SigningKeys.parse_encode ..,
      ?_,by simp [inner],?_,rfl⟩ <;> simp [tool]
  have headers : build sha (tool (message r) outer) (call r).network (call r).secret (call r).pub
      (target (call r) (body r)) = some (wire r).headers := by
    refine RequestSigning.build_iff.mpr
      ⟨message r,sk,pk,outer,[],[],[],?_,SigningKeys.parse_encode ..,SigningKeys.parse_encode ..,
        ?_,by simp [outer],?_,by decide,rfl⟩
    · unfold RequestSigning.Projection.message
      rw [show RequestSigning.Projection.network (call r).network = some network from
        RequestSigning.network_iff.mpr rfl]
      rfl
    · simp [tool]
    · simp [tool]
  have allowed : Input.nonceAllowed (input r).nonce = true := by cases r <;> rfl
  refine (Input.send_iff ..).mpr
    ⟨recorded,⟨(Privacy.reaches_submission ..).mpr ⟨reached r,rfl,rfl,rfl,by cases r <;> decide⟩,allowed⟩,?_⟩
  have prepared : DetachedSigning.Projection.prepare blake (call r).payload64 (call r).message64 =
      some (payload r,tx r) := DetachedSigning.prepare_iff.mpr
    ⟨by cases r <;> decide,by cases r <;> decide,rfl,PayloadHash.signing_length (payload r),rfl,rfl⟩
  rw [show (input r).call = call r from rfl,concrete.json]
  unfold submit
  refine Option.bind_eq_some_iff.mpr ⟨_,prepared,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,congrArg Except.toOption innerOK,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,headers,rfl⟩

def delivery (r : Phase) : Delivery context := BodyCodec.delivery concrete (success r)
  ⟨by
     intro s h
     change some (text r) = some s at h
     cases h
     cases r <;> decide +kernel,
   by change BodyCodec.framed (BrowserExample.writeFee BrowserExample.quoted); decide +kernel⟩

def accepted (r : Phase) : Accepted := ⟨(delivery r).sent.req,(delivery r).sent.valid⟩

theorem loaded (r : Phase) :
    KeyContinuity.Loaded decode false file file key (delivery r) :=
  ⟨frozen.client,frozen.browser,frozen.order,frozen.literal,frozen.present,frozen.selected⟩

theorem samePhase {r q : Phase}
    (eq : signed sha (accepted r).val = signed sha (accepted q).val) :
    r = q := by
  have same : nonce r = nonce q :=
    ((CanonicalRequest.signed_iff (accepted r).property (accepted q).property sha).mp eq).2.2.2.2.2.2
  clear eq
  cases r <;> cases q <;> first | rfl | contradiction

end SoraSwap.EscrowBrowser
