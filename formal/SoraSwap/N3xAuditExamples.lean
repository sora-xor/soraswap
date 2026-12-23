/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xContinuityExamples
import SoraSwap.WriterAudit
import SoraSwap.DlmmAuditExamples

/-!
A single fixture signing profile deposits, burns the minted n3x and
claims fees to a separate account. Each call has a different printable
nonce. The signing tools check their arguments and return synthetic
bytes. The host replies and fee codec are local examples.
-/
namespace SoraSwap.N3xAuditExamples

open SignedExample (blake sha sk pk network tool)
open BrowserExample (context concrete flags)
open BrowserSubmission (Input Delivery Preparation)
open DetachedSigning.Projection (digest target parts submit Wire)
open RequestSigning.Projection (request build)
open SignatureEncoding (encode codec)
open PermitFunding (people)
open DlmmAuditExamples (inner outer)
open N3xIntent (Route)
open N3xIntentExamples (ctx opening deposit burn funded redeemed fees
  mintedPlan burnedPlan paidPlan)
open N3xContinuity (Valid step)
open N3xContinuityExamples (hub start minted burned paid payout)
open PostedHistory (batch posted scan)
open MultiSigner (Step Call)
open EffectAudit (accept batches)
open SignerAudit (inputs)
open WriterAudit (permits)
open AssetPermit (Approval)
open AssetPermitExamples (users resolve)
open CanonicalRequest (Accepted signed)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384

def ticket : Route → Approval 3
  | .deposit => deposit 36
  | .burn => burn
  | .claim => payout

def text : Route → String
  | .deposit => "{\"kusd_in\":\"20\",\"usdt_in\":\"10\",\"usdc_in\":\"10\"}"
  | .burn => "{\"n3x_amount\":\"36\"}"
  | .claim => "{\"recipient\":\"treasury\"}"

def nonce : Route → SigningFiles.Bytes
  | .deposit => [65]
  | .burn => [66]
  | .claim => [67]

def targetHub (r : Route) : CallBudget.Target := ⟨"n3x.n3x_hub",(ticket r).ticket.method⟩
def payload (r : Route) := (text r).toUTF8.data.toList
def tx (r : Route) := digest blake (payload r)

def prep (r : Route) : Preparation :=
  ⟨{ BrowserExample.raw with payload := payload r, signingMessage := tx r },targetHub r,some (text r),
    BrowserExample.replies.map (fun x => {x with target := targetHub r}),100,
    { BrowserExample.stable with target := targetHub r, payloadDigest := "synthetic" }⟩

theorem reached (r : Route) : Privacy.reaches (Privacy.passed (digest blake) (prep r).draft)
    .sign Privacy.Source.stages := by
  refine (Privacy.reaches_signing ..).mpr
    ⟨?_,PayloadHash.signing_length (payload r),rfl,?_,by cases r <;> decide,rfl,by cases r <;> decide,
      BrowserExample.scope,by cases r <;> decide,rfl,rfl⟩
  · simp only [prep,Preparation.draft,CallBudget.checkedDraft,Bool.and_eq_true]
    exact ⟨⟨rfl,decide_eq_true ⟨trivial,rfl,by decide,rfl⟩⟩,BrowserExample.fee_ok⟩
  · cases r <;> decide +kernel

def exchange (r : Route) : Protocol.Exchange (digest blake) :=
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

def make (r : Route) (http : SigningResult.Projection.RunTool) : Input context :=
  { BrowserExample.make http flags with
    prep := prep r
    native := fun _ _ => ⟨exchange r,rfl⟩
    nonce := nonce r
    tx := tool (tx r) inner }

def call (r : Route) := (make r (tool [] outer)).call
def bodyFields (r : Route) := Submission.assemble (parts (call r) (encode inner))
def body (r : Route) := BodyCodec.encode (bodyFields r)
def message (r : Route) := signed sha (request network (target (call r) (body r)))
def input (r : Route) := make r (tool (message r) outer)
def wire (r : Route) : Wire :=
  ⟨bodyFields r,body r,RequestSigning.fields pk outer (target (call r) (body r))⟩

theorem success (r : Route) : (input r).send = some (exchange r,wire r) := by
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

theorem payloadText (r : Route) :
    AssetPayload.encode (ticket r).ticket.args = some (text r) := by cases r <;> decide +kernel

def delivery (r : Route) : Delivery context := BodyCodec.delivery concrete (success r)
  ⟨by
     intro s h
     change some (text r) = some s at h
     exact AssetPayload.framed ((payloadText r).trans h),
   by change BodyCodec.framed (BrowserExample.writeFee BrowserExample.quoted); decide +kernel⟩

def accepted (r : Route) : Accepted := ⟨(delivery r).sent.req,(delivery r).sent.valid⟩

def approval (r : Route) : Approval 3 :=
  {ticket r with ticket := {(ticket r).ticket with request := (accepted r).val}}

def plan : Route → N3xExecution.Projection.Plan 3
  | .deposit => mintedPlan
  | .burn => burnedPlan
  | .claim => paidPlan

def invoke (r : Route) : Call 3 :=
  N3xContinuityExamples.call (approval r) (plan r) ctx.auth (accepted r).property

def routes := [Route.deposit,.burn,.claim]
def policy : PostedHistory.Policy 3 :=
  ⟨(accepted .deposit).val.network,users,resolve,routes.map approval⟩
def action (r : Route) : List (Step people 3) :=
  [.observe (.send 0 (.browser (delivery r))),.invoke (invoke r)]
def history := routes.flatMap action

theorem tagged (r : Route) : (invoke r).tag = some (0,accepted r) := by cases r <;> rfl

theorem sameRoute {r q : Route} (eq : signed sha (accepted r).val = signed sha (accepted q).val) :
    r = q := by
  have same : nonce r = nonce q :=
    ((CanonicalRequest.signed_iff (accepted r).property (accepted q).property sha).mp eq).2.2.2.2.2.2
  clear eq
  cases r <;> cases q <;> first | rfl | contradiction

private theorem isRoute (r q : Route) :
    AssetPermit.matchesRequest 0 (accepted r).val (approval q) = decide (q = r) := by
  apply Bool.eq_iff_iff.mpr
  rw [AssetPermit.matchesRequest,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro h
    exact sameRoute (congrArg (signed sha) (show (accepted q).val = (accepted r).val from h.2))
  · rintro rfl
    exact ⟨by cases q <;> rfl,rfl⟩

private theorem sole (r : Route) :
    policy.approvals.filter (AssetPermit.matchesRequest 0 (accepted r).val) = [approval r] := by
  simp only [policy,routes,List.map_cons,List.map_nil,List.filter_cons,isRoute,List.filter_nil]
  cases r <;> rfl

theorem issued (r : Route) :
    AssetPermit.Issued policy.network policy.users AssetSignatures.all policy.resolve
      policy.approvals 0 (accepted r).val (invoke r).inv.ops (approval r) := by
  have previous : AssetPermit.Issued AssetPermitExamples.network users AssetSignatures.all resolve
      [ticket r] (ticket r).ticket.key (ticket r).ticket.request (plan r).ops (ticket r) := by
    cases r
    · exact funded.issued
    · exact redeemed.issued
    · exact fees.issued
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted (delivery r)
  have path := bound.evidence.route
  have aliasFree := BrowserSubmission.unchanged (delivery r) "contract_alias" (by decide)
  have parsed : AssetPayload.read (approval r).ticket.signature ((approval r).ticket.fields "payload") =
      some (approval r).ticket.args := by
    change AssetPayload.read (ticket r).ticket.signature
      (context.fields (delivery r).sent.req.body "payload") = some (ticket r).ticket.args
    rw [bound.payload]
    change AssetPayload.read (ticket r).ticket.signature (some (text r)) = _
    exact (AssetPayload.read_iff (by cases r <;> decide)).mpr
      ⟨by cases r <;> decide +kernel,payloadText r⟩
  have address : (approval r).ticket.address = "n3x.n3x_hub" := by cases r <;> rfl
  exact ⟨sole r,
    ⟨rfl,path.1,path.2.1,path.2.2,bound.authority,by rw [address]; exact bound.address,
      aliasFree,bound.entry,previous.valid.resolver,previous.valid.name,previous.valid.declared,parsed⟩,
    previous.issued⟩

theorem selected (r : Route) :
    PostedHistory.lookup policy (batch (invoke r)) = some (approval r) :=
  PostedHistory.lookup_iff.mpr ⟨0,(accepted r).val,by simp [batch,tagged],rfl,issued r⟩

theorem initial : Valid hub start opening :=
  N3xExecution.start rfl (fun _ => rfl)

theorem projected : posted opening history =
    [batch (invoke .deposit),batch (invoke .burn),batch (invoke .claim)] :=
  rfl

theorem steps : step policy hub start (batch (invoke .deposit)) = some minted ∧
    step policy hub minted (batch (invoke .burn)) = some burned ∧
    step policy hub burned (batch (invoke .claim)) = some paid := by
  obtain ⟨x,y,z⟩ := N3xContinuityExamples.selected
  have old := N3xContinuityExamples.steps
  simp only [step,x,y,z] at old
  simp only [step,selected]
  exact old

private theorem three {n : Nat} {α : Type} (f : α → PostedHistory.Batch n → Option α)
    {s a b t : α} {x y z : PostedHistory.Batch n}
    (first : f s x = some a) (second : f a y = some b) (third : f b z = some t) :
    scan f s [x,y,z] = some t := by
  simp only [scan,first,second,third,Option.bind_some]

theorem replay : scan (step policy hub) start (posted opening history) = some paid := by
  rw [projected]
  exact three _ steps.1 steps.2.1 steps.2.2

private theorem ordered (rs : List Route) {l tail : List (Step people 3)} {x : Call 3}
    (split : rs.flatMap action = l ++ .invoke x :: tail) :
    ∃ r, x = invoke r ∧ .send 0 (.browser (delivery r)) ∈ MultiSigner.events l := by
  induction rs generalizing l with
  | nil => simp at split
  | cons r rs ih =>
    cases l with
    | nil => cases (List.cons.inj split).1
    | cons e l =>
      obtain ⟨rfl,more⟩ := List.cons.inj split
      cases l with
      | nil =>
        exact ⟨r,(Step.invoke.inj (List.cons.inj more).1).symm,List.mem_cons_self⟩
      | cons y l =>
        obtain ⟨rfl,rest⟩ := List.cons.inj more
        obtain ⟨q,eq,hit⟩ := ih rest
        exact ⟨q,eq,List.mem_cons_of_mem _ hit⟩

theorem timed : MultiSigner.Timed policy.users history := by
  intro l x tail split k req tag
  obtain ⟨r,rfl,hit⟩ := ordered routes split
  rw [tagged] at tag
  cases tag
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted (delivery r)
  exact ⟨bound.evidence.route.2.1,(SignerTimeline.request _ 0 (accepted r)).mpr
    (.inr ⟨.browser (delivery r),hit,rfl⟩),sig,"n3x.n3x_hub","n3x.n3x_hub",
    (ticket r).ticket.method,bound.evidence.signature,bound.authority,bound.address,bound.entry,
    rfl,by cases r <;> rfl⟩

private theorem consistent (r q : Route) :
    SpendAudit.consistent (n := 3) people.sha 0 (accepted r).val
      (.release 0 (accepted q).val true) = true := by
  rw [SpendAudit.consistent]
  split
  · rename_i eq
    have same := sameRoute (r := r) (q := q) eq.2
    subst q
    let a := (accepted r).val
    change (true && decide (a.network = a.network ∧ a.method = a.method ∧ a.path = a.path ∧
      a.pairs = a.pairs ∧ a.body = a.body ∧ a.timestamp = a.timestamp ∧ a.nonce = a.nonce)) = true
    simp
  rfl

theorem permitted (r : Route) :
    EffectAudit.permitted people.sha (inputs history) (permits policy) (invoke r) = true := by
  have permit : permits policy 0 (accepted r).val = some (invoke r).inv.ops :=
    AssetPermit.permits_iff.mpr ⟨_,issued r⟩
  have seen : inputs history =
      [.release 0 (accepted .deposit).val true,.invoke (invoke .deposit),
       .release 0 (accepted .burn).val true,.invoke (invoke .burn),
       .release 0 (accepted .claim).val true,.invoke (invoke .claim)] := rfl
  rw [EffectAudit.permitted,tagged,seen]
  have yes (q : Route) : SpendAudit.consistent people.sha 0 (accepted r).val
      (.invoke (invoke q)) = true := rfl
  simp only [List.all_cons,List.all_nil,SpendAudit.unexposed,consistent,yes,Bool.true_and,permit,
    decide_true]

private theorem distinct {r q : Route} (ne : r ≠ q) :
    EffectAudit.message people.sha (invoke r) ≠ EffectAudit.message people.sha (invoke q) := by
  intro eq
  simp only [EffectAudit.message,tagged,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
  exact ne (sameRoute eq.2)

theorem ok :
    accept policy.users opening history (permits policy) = true := by
  have valid := (SignerAudit.accept_iff ..).mpr timed
  have bs : batches opening (inputs history) = [invoke .deposit,invoke .burn,invoke .claim] := rfl
  rw [accept,EffectAudit.replay,SignerAudit.replay_eq,valid,bs]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true ?_⟩,?_⟩
  · simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      not_false_eq_true,List.nodup_nil,not_or,or_false,and_true]
    exact ⟨⟨distinct (by decide),distinct (by decide)⟩,distinct (by decide)⟩
  simp only [List.all_cons,List.all_nil,permitted,Bool.and_true]

end SoraSwap.N3xAuditExamples
