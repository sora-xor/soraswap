/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmTicket
import SoraSwap.FarmPostedExamples
import SoraSwap.PermitFunding

/-!
A synthetic browser stake with modeled host replies. Both signing tools
accept only the exact expected inputs and return artificial 64-byte
outputs. No cryptographic validity of those outputs is asserted.
-/
namespace SoraSwap.FarmTicketExamples

open SignedExample (account blake sha sk pk network tool)
open BrowserExample (context concrete flags)
open BrowserSubmission (Input Delivery Preparation)
open DetachedSigning.Projection (digest target parts submit Wire)
open RequestSigning.Projection (request build)
open SignatureEncoding (encode codec)
open PermitFunding (people)
open FarmPostedExamples (unit start staked manager venue opening first stake)
open FarmPosted (clean step)
open PostedHistory (batch posted scan)
open PostedExamples (allow)
open FarmTicket (decode price)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384

def farm : CallBudget.Target := ⟨"farms.farm","stake"⟩
def args : AssetPayload.Fields := [("position","alpha"),("amount","2")]
def text := "{\"position\":\"alpha\",\"amount\":\"2\"}"
def payload := text.toUTF8.data.toList
def tx := digest blake payload

def prep : Preparation :=
  ⟨{ BrowserExample.raw with payload, signingMessage := tx },farm,some text,
    BrowserExample.replies.map (fun r => {r with target := farm}),100,
    { BrowserExample.stable with target := farm, payloadDigest := "synthetic" }⟩

theorem reached : Privacy.reaches (Privacy.passed (digest blake) prep.draft)
    .sign Privacy.Source.stages := by
  refine (Privacy.reaches_signing ..).mpr
    ⟨?_,PayloadHash.signing_length payload,rfl,?_,by decide,rfl,by decide,
      BrowserExample.scope,by decide,rfl,rfl⟩
  · simp only [prep,Preparation.draft,CallBudget.checkedDraft,Bool.and_eq_true]
    exact ⟨⟨rfl,decide_eq_true ⟨trivial,rfl,by decide,rfl⟩⟩,BrowserExample.fee_ok⟩
  · decide +kernel

def exchange : Protocol.Exchange (digest blake) :=
  { BrowserExample.exchange with
    draft := prep.draft
    reached := reached
    localPayload := payload
    size := payload.length
    canonical := "synthetic"
    arguments := "synthetic"
    native := by
      intro _
      have lower : 0 < payload.length := by decide
      have size : payload.length ≤ 2097152 := by decide
      have upper : payload.length ≤ 16777216 := by decide
      simp [Privacy.Source.intentChecks,prep,Preparation.draft,CallBudget.checkedDraft,
        BrowserExample.exchange,BrowserExample.raw,SignedExample.exchange,SignedExample.draft,
        tx,size,lower,upper] }

def inner : SigningFiles.Bytes := List.replicate 64 11
def outer : SigningFiles.Bytes := List.replicate 64 22
def make (http : SigningResult.Projection.RunTool) : Input context :=
  { BrowserExample.make http flags with
    prep := prep
    native := fun _ _ => ⟨exchange,rfl⟩
    tx := tool tx inner }

def call := (make (tool [] outer)).call
def bodyFields := Submission.assemble (parts call (encode inner))
def body := BodyCodec.encode bodyFields
def message := CanonicalRequest.signed sha (request network (target call body))
def input := make (tool message outer)
def wire : Wire := ⟨bodyFields,body,RequestSigning.fields pk outer (target call body)⟩

theorem success : input.send = some (exchange,wire) := by
  have sent : input.attempt.destination = some BrowserExample.endpoint := by
    refine MutationConsent.key_iff.mpr ⟨?_,reached⟩
    exact (MutationConsent.key_iff.mp BrowserExample.destination).1
  have recorded : BrowserSignatures.record input.attempt = some exchange := by
    unfold BrowserSignatures.record
    split
    · rename_i missing
      rw [sent] at missing
      contradiction
    · rfl
  have innerOK : SigningKeys.Projection.sign codec (tool tx inner)
      "detached transaction signing" call.secret (some call.pub) tx = .ok (encode inner) := by
    apply (SigningResult.released_iff (c := codec) SignatureEncoding.round_trip).mpr
    refine ⟨sk,pk,inner,[],[],[],SigningKeys.parse_encode ..,SigningKeys.parse_encode ..,
      ?_,by simp [inner],?_,rfl⟩ <;> simp [tool]
  have headers : build sha (tool message outer) call.network call.secret call.pub
      (target call body) = some wire.headers := by
    refine RequestSigning.build_iff.mpr
      ⟨message,sk,pk,outer,[],[],[],?_,SigningKeys.parse_encode ..,SigningKeys.parse_encode ..,
        ?_,by simp [outer],?_,by decide,rfl⟩
    · unfold RequestSigning.Projection.message
      rw [show RequestSigning.Projection.network call.network = some network from
        RequestSigning.network_iff.mpr rfl]
      rfl
    · simp [tool]
    · simp [tool]
  refine (Input.send_iff ..).mpr
    ⟨recorded,⟨(Privacy.reaches_submission ..).mpr ⟨reached,rfl,rfl,rfl,by decide⟩,rfl⟩,?_⟩
  have prepared : DetachedSigning.Projection.prepare blake call.payload64 call.message64 =
      some (payload,tx) := DetachedSigning.prepare_iff.mpr
    ⟨by decide,by decide,rfl,PayloadHash.signing_length payload,rfl,rfl⟩
  rw [show input.call = call from rfl,concrete.json]
  unfold submit
  refine Option.bind_eq_some_iff.mpr ⟨_,prepared,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,congrArg Except.toOption innerOK,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,headers,rfl⟩

def delivery : Delivery context := BodyCodec.delivery concrete success
  ⟨by intro s h; change some text = some s at h; cases h; decide +kernel,
   by change BodyCodec.framed (BrowserExample.writeFee BrowserExample.quoted); decide +kernel⟩

def accepted : CanonicalRequest.Accepted := ⟨delivery.sent.req,delivery.sent.valid⟩
def approval : AssetPermit.Approval 3 :=
  {stake.approval with ticket := {stake.approval.ticket with request := accepted.val}}
def policy : PostedHistory.Policy 3 :=
  {FarmPostedExamples.policy with network := accepted.val.network, approvals := [approval]}
def purchase : MultiSigner.Call 3 := {first with tag := some (0,accepted)}
def before : List (MultiSigner.Step people 3) := [.observe (.send 0 (.browser delivery))]
def history := before ++ [.invoke purchase]

private theorem sole (a : AssetPermit.Approval 3) :
    [a].filter (AssetPermit.matchesRequest a.ticket.key a.ticket.request) = [a] := by
  simp [AssetPermit.matchesRequest]

theorem picked : PostedHistory.lookup policy (batch purchase) = some approval := by
  obtain ⟨_,_,_,_,old⟩ := PostedHistory.lookup_iff.mp FarmPostedExamples.picked.1
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted delivery
  have path := bound.evidence.route
  have aliasFree := BrowserSubmission.unchanged delivery "contract_alias" (by decide)
  have parsed : AssetPayload.read approval.ticket.signature (approval.ticket.fields "payload") =
      some approval.ticket.args := by
    change AssetPayload.read (FarmPosted.signature .stake)
      (context.fields delivery.sent.req.body "payload") = some args
    rw [bound.payload]
    change AssetPayload.read (FarmPosted.signature .stake) (some text) = some args
    decide +kernel
  refine PostedHistory.lookup_iff.mpr ⟨0,accepted.val,rfl,rfl,?_,
    ⟨rfl,path.1,path.2.1,path.2.2,bound.authority,bound.address,aliasFree,bound.entry,
      rfl,rfl,old.valid.declared,parsed⟩,old.issued⟩
  exact sole approval

theorem timed : MultiSigner.Timed policy.users history := by
  intro l x r split k req tag
  simp [history,before,List.cons_eq_append_iff] at split
  rcases split with ⟨_,rfl,rfl,rfl,rfl⟩
  cases tag
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted delivery
  exact ⟨bound.evidence.route.2.1,(SignerTimeline.request _ 0 accepted).mpr
    (.inr ⟨.browser delivery,List.mem_cons_self,rfl⟩),
    sig,"farms.farm","farms.farm","stake",bound.evidence.signature,
    bound.authority,bound.address,bound.entry,rfl,rfl⟩

theorem replay :
    scan (step policy (manager 7)) (clean start) (posted opening history) = some (clean staked) := by
  have list : posted opening history = [batch purchase] := rfl
  have route : FarmPosted.route (batch purchase).name = some .stake := rfl
  have input : FarmPosted.read approval.ticket .stake = some (.stake "alpha" (2 * unit)) := rfl
  simp only [list,scan,step,picked,route,input,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem decoded :
    decode policy 0 accepted.val.body = some (0,.stake,.stake "alpha" (2 * unit)) := by
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted delivery
  change FarmTicket.resolve policy 0 (context.fields delivery.sent.req.body "authority")
    (context.fields delivery.sent.req.body "contract_address")
    (context.fields delivery.sent.req.body "entrypoint")
    (context.fields delivery.sent.req.body "payload") = _
  rw [bound.authority,bound.address,bound.entry,bound.payload]
  have parsed : AssetPayload.read (FarmPosted.signature .stake) (some text) = some args := by
    decide +kernel
  have route : FarmPosted.route ("farms.farm" ++ "." ++ "stake") = some .stake := rfl
  change FarmTicket.resolve policy 0 (some "alice") (some "farms.farm")
    (some "stake") (some text) = _
  have who : policy.resolve.account "alice" = some 0 := rfl
  have addr : (policy.users 0).resolve "farms.farm" = some "farms.farm" := rfl
  simp only [FarmTicket.resolve,Option.bind_eq_bind,Option.bind_some,who,addr,route,parsed]
  rfl

theorem onlyBrowser :
    ¬ SignedBudget.Alternative (MultiSigner.signer policy.users 0)
      (MultiSigner.project 0 before) accepted := by
  rintro ⟨l,e,t,sig,split,_,cause,_⟩
  rw [MultiSigner.observations] at split
  have seen : e ∈ MultiSigner.events before := by rw [split]; simp
  have same : e = .send 0 (.browser delivery) := List.mem_singleton.mp seen
  subst e
  rcases cause with key | ⟨event,eq,_,other,_⟩ | ⟨other,eq,_⟩
  · contradiction
  · cases eq
    exact other rfl
  · cases eq

/-- The browser branch is forced by this actual prefix. No alternative
    signing event or key exposure is present. -/
theorem submitted :
    FarmTicket.Released policy before 0 accepted 0 .stake (.stake "alpha" (2 * unit)) ∧
    FarmBudget.Matches (price policy 0) ⟨.stake,0,2 * unit,allow⟩ (purchase.project 0) ∧
    ∃ s v a, FarmPosted.Applied policy (manager 7) s purchase v a .stake 0
      (.stake "alpha" (2 * unit)) (2 * unit) ∧
      FarmCalls.address v.positions "alpha" = some (0,0) := by
  obtain ⟨s,v,a,r,actor,i,q,req,_,_,app,tag,_,input,cost,owner,source⟩ :=
    FarmTicket.checked (FarmPosted.initial _ _) replay timed (fun _ => rfl)
      (front := before) (x := purchase) (back := []) rfl (out := staked.ledger) rfl
      (by intro h; contradiction)
  change some (0,accepted) = some (a.ticket.key,req) at tag
  obtain ⟨key,rfl⟩ := Prod.mk.inj (Option.some.inj tag)
  rw [← key,decoded] at input
  cases input
  obtain ⟨eq,matchPayment⟩ := cost (by decide)
  cases eq
  obtain ⟨j,atCall,closing⟩ := owner "alpha" rfl
  have slot : (0 : Nat) = j := congrArg Prod.snd (Option.some.inj
    (show some ((0 : Fin 3),0) = some (0,j) from closing))
  subst j
  rw [← key] at source matchPayment
  exact ⟨source.resolve_left onlyBrowser,matchPayment,s,v,a,app,atCall⟩

def otherOpening : Ledger.State 3 :=
  {opening with balance := fun a i =>
     if a ≠ 10 then 0 else if i = 0 then 4 * unit else if i = 1 then unit else 2 * unit}
def otherOwner := FarmCalls.commit venue (FarmCalls.initial otherOpening 3)
  ⟨4,2,allow,.stake "alpha" (2 * unit)⟩

/-- The same approved, funded and signed transfer fails the replay when
    a different user has already registered this name. -/
theorem rejected :
    FarmPosted.Ready {manager 7 with origin := otherOpening} otherOwner ∧
    FarmCalls.address otherOwner.positions "alpha" = some (2,0) ∧
    (Ledger.run purchase.inv.auth otherOwner.ledger purchase.inv.ops).isSome = true ∧
    step policy {manager 7 with origin := otherOpening} (clean otherOwner) (batch purchase) = none := by
  have owned : FarmCalls.address otherOwner.positions "alpha" = some (2,0) := rfl
  have trace := FarmCalls.traced venue otherOpening 3 [⟨4,2,allow,.stake "alpha" (2 * unit)⟩]
  exact ⟨⟨trace.1,trace.2,FarmPosted.reserve trace.1 (by decide +kernel)⟩,owned,rfl,
    FarmTicket.nonOwner (x := purchase) rfl decoded rfl owned (by decide) _⟩

def beta : PostedExamples.Item :=
  ⟨AssetPermitExamples.approve "farms.farm" "stake" (FarmPosted.signature .stake).params
    [("position","beta"),("amount","2")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 (2 * unit)⟩],⟨rfl,by decide,
    by simp [AssetPermitExamples.approve,AssetPermitExamples.request]⟩,
   by rw [AssetPermitExamples.instantiate] <;> decide +kernel⟩

def ticket (item : PostedExamples.Item) : CanonicalRequest.Accepted :=
  ⟨item.approval.ticket.request,item.accepted⟩

private theorem readName (name : String) :
    let fields := [("position",name),("amount","2")]
    let req := AssetPermitExamples.request "farms.farm" "stake" (AssetPayload.encode fields)
    decode policy 0 req.body = some (0,.stake,.stake name (2 * unit)) := by
  intro fields req
  have valid : ∀ s, AssetPayload.encode fields = some s → BodyCodec.framed s :=
    fun _ => AssetPayload.framed
  have parsed : AssetPayload.read (FarmPosted.signature .stake) (AssetPayload.encode fields) =
      some fields := by
    refine (AssetPayload.read_iff ?_).mpr ⟨List.Perm.refl _,rfl⟩
    intro key seen
    change key ∈ ["position","amount"] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl <;> decide +kernel
  have route : FarmPosted.route ("farms.farm" ++ "." ++ "stake") = some .stake := rfl
  have who : policy.resolve.account "alice" = some 0 := rfl
  have addr : (policy.users 0).resolve "farms.farm" = some "farms.farm" := rfl
  simp only [decode,req,AssetPermitExamples.body _ _ _ valid,AssetPermitExamples.fields,
    FarmTicket.resolve,Option.bind_eq_bind,Option.bind_some,who,addr,route,parsed]
  rfl

private theorem different (s t : CanonicalRequest.Accepted)
    (left : decode policy 0 s.val.body = some (0,.stake,.stake "alpha" (2 * unit)))
    (right : decode policy 0 t.val.body = some (0,.stake,.stake "beta" (2 * unit))) :
    price policy 0 s.val = price policy 0 t.val ∧ s.val.body ≠ t.val.body ∧
    ∀ hash, CanonicalRequest.signed hash s.val = CanonicalRequest.signed hash t.val →
      hash s.val.body = hash t.val.body := by
  have separation := FarmTicket.distinct (req := s) (other := t) left right (by decide +kernel)
  refine ⟨?_,(separation id).1,fun hash => (separation hash).2⟩
  simp only [price,left,right]
  rfl

/-- Same account, quantity, ledger invocation and all other submitted
    fields. The different name alone separates the two HTTP bodies. -/
theorem separate :
    first.inv = (PostedExamples.call beta).inv ∧
    price policy 0 (ticket stake).val = price policy 0 (ticket beta).val ∧
    (ticket stake).val.body ≠ (ticket beta).val.body ∧
    ∀ hash, CanonicalRequest.signed hash (ticket stake).val =
      CanonicalRequest.signed hash (ticket beta).val →
      hash (ticket stake).val.body = hash (ticket beta).val.body := by
  refine ⟨?_,different (ticket stake) (ticket beta) (readName "alpha") (readName "beta")⟩
  simp only [FarmPostedExamples.first,PostedExamples.call]
  rfl

end SoraSwap.FarmTicketExamples
