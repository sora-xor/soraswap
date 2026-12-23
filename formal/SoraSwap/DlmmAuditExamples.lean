/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmAudit
import SoraSwap.LiquidityPostedExamples
import SoraSwap.PermitFunding

/-!
A browser request for seed_bin, a typed approval and the first deposit
into the pool fixture. The two signing tools check their inputs and
return synthetic outputs. No cryptographic validity is claimed.
-/
namespace SoraSwap.DlmmAuditExamples

open SignedExample (blake sha sk pk network tool)
open BrowserExample (context concrete flags)
open BrowserSubmission (Input Delivery Preparation)
open DetachedSigning.Projection (digest target parts submit Wire)
open RequestSigning.Projection (request build)
open SignatureEncoding (encode codec)
open PermitFunding (people)
open LiquidityPostedExamples (unit start manager seed fund funded opening ready)
open LiquidityPosted (step Route)
open PostedHistory (batch posted scan)
open EffectAudit (accept batches)
open SignerAudit (inputs)
open WriterAudit (permits)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384

def targetPool : CallBudget.Target := ⟨"dlmm.dlmm_pool","seed_bin"⟩
def args := seed.approval.ticket.args
def text := "{\"position_id\":\"position\",\"bin_id\":\"5\",\"base_amount\":\"0\",\"quote_amount\":\"6\"}"
def payload := text.toUTF8.data.toList
def tx := digest blake payload

def prep : Preparation :=
  ⟨{ BrowserExample.raw with payload, signingMessage := tx },targetPool,some text,
    BrowserExample.replies.map (fun r => {r with target := targetPool}),100,
    { BrowserExample.stable with target := targetPool, payloadDigest := "synthetic" }⟩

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
  ⟨by
     intro s h
     change some text = some s at h
     cases h
     exact AssetPayload.framed (ps := args) (by decide +kernel),
   by change BodyCodec.framed (BrowserExample.writeFee BrowserExample.quoted); decide +kernel⟩

def accepted : CanonicalRequest.Accepted := ⟨delivery.sent.req,delivery.sent.valid⟩
def approval : AssetPermit.Approval 3 :=
  {seed.approval with ticket := {seed.approval.ticket with request := accepted.val}}
def policy : PostedHistory.Policy 3 :=
  {LiquidityPostedExamples.policy with network := accepted.val.network, approvals := [approval]}
def deposit : MultiSigner.Call 3 := {fund with tag := some (0,accepted)}
def before : List (MultiSigner.Step people 3) := [.observe (.send 0 (.browser delivery))]
def history := before ++ [.invoke deposit]

private theorem sole (a : AssetPermit.Approval 3) :
    [a].filter (AssetPermit.matchesRequest a.ticket.key a.ticket.request) = [a] := by
  simp [AssetPermit.matchesRequest]

theorem picked : PostedHistory.lookup policy (batch deposit) = some approval := by
  obtain ⟨_,_,_,_,old⟩ := PostedHistory.lookup_iff.mp LiquidityPostedExamples.picked.1
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted delivery
  have path := bound.evidence.route
  have aliasFree := BrowserSubmission.unchanged delivery "contract_alias" (by decide)
  have parsed : AssetPayload.read approval.ticket.signature (approval.ticket.fields "payload") =
      some approval.ticket.args := by
    change AssetPayload.read (Route.signature .seed)
      (context.fields delivery.sent.req.body "payload") = some args
    rw [bound.payload]
    change AssetPayload.read (Route.signature .seed) (some text) = some args
    exact (AssetPayload.read_iff (by decide)).mpr ⟨.refl _,by decide +kernel⟩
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
    sig,"dlmm.dlmm_pool","dlmm.dlmm_pool","seed_bin",bound.evidence.signature,
    bound.authority,bound.address,bound.entry,rfl,rfl⟩

/-- Replace the old fixture's unsigned HTTP fields by the new delivery.
    Both requests select the same position, quantities and transfer. -/
theorem replay :
    scan (step policy manager) start (posted opening history) = some funded := by
  have list : posted opening history = [batch deposit] := rfl
  have no : (SwapIntent.route (batch deposit).name).isSome = false := rfl
  have r : LiquidityPosted.route (batch deposit).name = some .seed := rfl
  have original := LiquidityPostedExamples.created
  have old : (batch fund).name = (batch deposit).name := rfl
  have same : LiquidityPosted.read manager seed.approval.ticket .seed =
      LiquidityPosted.read manager approval.ticket .seed := rfl
  simp only [step,old,no,Bool.false_eq_true,ite_false,LiquidityPostedExamples.picked.1,
    r,same,Option.bind_eq_bind,Option.bind_some] at original
  have stepOk : step policy manager start (batch deposit) = some funded := by
    simp only [step,no,Bool.false_eq_true,ite_false,picked,r,Option.bind_eq_bind,Option.bind_some]
    exact original
  rw [list,scan,stepOk]
  rfl

private theorem permit : permits policy 0 accepted.val = some deposit.inv.ops := by
  obtain ⟨k,req,tag,_,issued⟩ := PostedHistory.lookup_iff.mp picked
  change some (0,accepted.val) = some (k,req) at tag
  cases tag
  exact AssetPermit.permits_iff.mpr ⟨approval,issued⟩

theorem paidOnce :
    accept policy.users opening history (permits policy) = true := by
  have valid := (SignerAudit.accept_iff ..).mpr timed
  have one : batches opening (inputs history) = [deposit] := rfl
  rw [accept,EffectAudit.replay,SignerAudit.replay_eq,valid,one]
  have tag : deposit.tag = some (0,accepted) := rfl
  have seen : inputs history = [.release 0 accepted.val true,.invoke deposit] := rfl
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_self,decide_true,Bool.true_and,List.all_cons,List.all_nil,Bool.and_true,
    EffectAudit.permitted,tag,seen,SpendAudit.unexposed,SpendAudit.consistent,ite_true,permit]
  let a := accepted.val
  change decide (a.network = a.network ∧ a.method = a.method ∧ a.path = a.path ∧
    a.pairs = a.pairs ∧ a.body = a.body ∧ a.timestamp = a.timestamp ∧ a.nonce = a.nonce) = true
  simp

theorem released :
    WriterBody.decode policy.users 0 accepted.val.body = some (WriterBody.input approval.ticket) ∧
    WriterBody.Released policy.users before 0 accepted (WriterBody.input approval.ticket) ∧
    ∀ j, ¬ SignerTimeline.Before (MultiSigner.events history) j (.key 0) := by
  obtain ⟨a,req,issued,tag,_,_,parsed,source,hidden⟩ := WriterAudit.released
    (x := deposit) (t := funded.ledger) (l := before) (r := []) paidOnce (fun _ => rfl)
    rfl rfl (by decide)
  have eq := Option.some.inj ((PostedHistory.lookup_iff.mpr issued).symm.trans picked)
  subst a
  change some (0,accepted) = some (0,req) at tag
  cases tag
  exact ⟨parsed,source,hidden⟩

private theorem decoded {b : BodyBook.Body} {i : WriterBody.Input}
    (who : policy.resolve.account (policy.users b.1).account = some 0)
    (read : WriterBody.decode policy.users b.1 b.2 = some i) :
    DlmmTerms.decode policy manager 0 b = DlmmTerms.terms policy.resolve manager i := by
  simp only [DlmmTerms.decode,who,ite_true,read,Option.bind_eq_bind,Option.bind_some]

theorem priced :
    DlmmTerms.decode policy manager 0 (0,accepted.val.body) =
      some (.deposit 0 (6 * unit)) := by
  refine (decoded (b := (0,accepted.val.body)) rfl released.1).trans ?_
  change DlmmTerms.terms policy.resolve manager (WriterBody.input seed.approval.ticket) = _
  decide +kernel

theorem cuts {l r : List (MultiSigner.Step people 3)} (split : history = l ++ r) :
    Ledger.Backed (MultiSigner.ledger opening l) ∧
    ∀ w, w ≠ manager.pool.market.vault → ∀ side,
      DlmmAudit.Bounds policy manager opening w side l :=
  DlmmAudit.every ready replay paidOnce split

private theorem single {p : SignerTimeline.Population} {xs : List (MultiSigner.Step p 3)}
    {t : RequestBook.Ticket} (one : RequestBook.book xs = [t])
    (price : DlmmTerms.decode policy manager 0 (RequestBook.body t) = some (.deposit 0 (6 * unit))) :
    RequestBook.limit (DlmmBudget.cap policy manager 0 false) xs = 6 * unit := by
  rw [RequestBook.limit,one]
  change DlmmBudget.cap policy manager 0 false (RequestBook.body t) + 0 = 6 * unit
  rw [DlmmBudget.cap,price]
  rfl

theorem audited :
    DlmmAudit.Bounds policy manager opening 0 false before ∧
    DlmmAudit.Bounds policy manager opening 0 false history ∧
    RequestBook.book history = [(0,accepted.val)] ∧
    RequestBook.limit (DlmmBudget.cap policy manager 0 false) history = 6 * unit ∧
    WalletBounds.spent opening 0 11 before = 0 ∧
    WalletBounds.spent opening 0 11 history = 6 * unit ∧
    (MultiSigner.ledger opening history).balance 11 0 = 0 ∧
    (MultiSigner.ledger opening history).balance 11 1 = 10 * unit := by
  have one : RequestBook.book history = [(0,accepted.val)] := rfl
  exact ⟨(cuts (l := before) (r := [.invoke deposit]) rfl).2 0 (by decide) false,
    (cuts (List.append_nil history).symm).2 0 (by decide) false,one,single one priced,
    rfl,rfl,rfl,rfl⟩

/-- Moving the browser send after the deposit leaves the posted batch
    and final request book unchanged. The chronology check still fails. -/
theorem late :
    let reversed := MultiSigner.Step.invoke deposit :: before
    posted opening reversed = posted opening history ∧
    RequestBook.book reversed = RequestBook.book history ∧
    accept policy.users opening reversed (permits policy) = false := by
  intro reversed
  refine ⟨rfl,rfl,?_⟩
  cases ok : accept policy.users opening reversed (permits policy) with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,⟨_,_,_,_,seen,_⟩,_⟩ := EffectAudit.atCall
      (l := []) (x := deposit) (r := before) (t := funded.ledger) ok rfl rfl (by decide)
    simp [MultiSigner.events] at seen

end SoraSwap.DlmmAuditExamples
