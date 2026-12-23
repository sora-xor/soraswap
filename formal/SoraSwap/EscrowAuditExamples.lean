/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowAudit
import SoraSwap.EscrowPostedExamples
import SoraSwap.EscrowBrowser
import SoraSwap.WriterKey
import SoraSwap.SharedSafety

/-!
One browser profile is maker, solver and fee recipient. It deposits 11
input units, fills for four output units and receives 10 plus one input
unit. It owns no output units. The self-fill has no output transfer.
-/
namespace SoraSwap.EscrowAuditExamples

open EscrowPosted (State Ready Manager Route step allowed)
open EscrowExecution.Projection (applyCall)
open EscrowPostedExamples (unit allow)
open EscrowBrowser (Phase accepted delivery text samePhase loaded)
open BrowserSubmission (Delivery)
open KeyContinuityExamples (key stage emittedKey)
open PermitFunding (people)
open AssetPermitExamples (approve users resolve)
open AssetPermit (Approval)
open PostedHistory (Policy batch scan posted)
open MultiSigner (Call Step ledger events)
open CanonicalRequest (signed)
open SignedExample (sha)
open EffectAudit (accept batches)
open SignerAudit (inputs)
open WriterAudit (permits)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384

def cfg : Escrow.Config 3 := {EscrowPostedExamples.cfg with fees := 0}
def manager : Manager 3 := {EscrowPostedExamples.Intent.manager with config := cfg}

def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 ∨ a = 20 then .closed else .absent,
   fun a => if a = 10 then 22 * unit else 0,
   fun a i => if a = 10 ∧ i ≠ 2 then 11 * unit else 0⟩

def start : State 3 := ⟨EscrowExecution.Projection.initial opening,9⟩
def ctx : EscrowExecution.Context 3 := ⟨0,10,true,none,none,allow⟩
def funded : State 3 :=
  ⟨applyCall .router cfg ctx start.book 1 EscrowPostedExamples.Intent.offer,10⟩
def paid : State 3 := ⟨applyCall .router cfg ctx funded.book 1 (.fill (4 * unit)),10⟩

theorem initial : Ready manager start := by
  have backed : Ledger.Backed opening := by
    intro a
    by_cases hit : a = 10
    · subst a; decide +kernel
    simp [opening,hit]; rfl
  obtain ⟨safe,_,rest⟩ := EscrowExecution.accounting (v := .router) (c := cfg) backed .start
  exact ⟨safe,rest⟩

def template : Phase → Approval 3
  | .deposit =>
    approve "intents.settlement_router" "open_intent" Route.openIntent.signature.params
      [("intent_id","order"),("input_asset","base"),("output_asset","sale"),("amount_in","11"),
       ("min_out","4"),("solver_fee_bps","1500"),("deadline_slot","10"),("nonce","5")]
      [.transfer (.param "input_asset") .authority (.fixed 1) (.param "amount_in")]
  | .fill =>
    approve "intents.settlement_router" "fill_intent" Route.fill.signature.params
      [("intent_id","order"),("amount_out","4")]
      [.transfer (.fixed 10) (.fixed 1) .authority (.quoted (10 * unit)),
       .transfer (.fixed 10) (.fixed 1) .authority (.quoted unit)]

def ops : Phase → List (Ledger.Op 3)
  | .deposit => [⟨10,.transfer 0 1 (11 * unit)⟩]
  | .fill => [⟨10,.transfer 1 0 (10 * unit)⟩,⟨10,.transfer 1 0 unit⟩]

def approval (r : Phase) : Approval 3 :=
  {template r with ticket := {(template r).ticket with request := (accepted r).val}}

def invoke (r : Phase) : Call 3 :=
  let plan : AssetAccess.Plan := match r with
    | .deposit => .write .transfer
    | .fill => .both (.write .transfer) (.write .transfer)
  EscrowPostedExamples.call (approval r) plan (ops r) (accepted r).property

def phases := [Phase.deposit,.fill]
def policy : Policy 3 := ⟨(accepted .deposit).val.network,users,resolve,phases.map approval⟩
def action (r : Phase) : List (Step people 3) :=
  [.observe (.send 0 (.browser (delivery r))),.invoke (invoke r)]
def history := phases.flatMap action

theorem tagged (r : Phase) : (invoke r).tag = some (0,accepted r) := by
  cases r <;> rfl

private theorem isPhase (r q : Phase) :
    AssetPermit.matchesRequest 0 (accepted r).val (approval q) = decide (q = r) := by
  apply Bool.eq_iff_iff.mpr
  rw [AssetPermit.matchesRequest,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro h
    exact samePhase (congrArg (signed sha) (show (accepted q).val = (accepted r).val from h.2))
  · rintro rfl
    exact ⟨by cases q <;> rfl,rfl⟩

private theorem sole (r : Phase) :
    policy.approvals.filter (AssetPermit.matchesRequest 0 (accepted r).val) = [approval r] := by
  simp only [policy,phases,List.map_cons,List.map_nil,List.filter_cons,isPhase,List.filter_nil]
  cases r <;> rfl

theorem issued (r : Phase) :
    AssetPermit.Issued policy.network policy.users AssetSignatures.all policy.resolve
      policy.approvals 0 (accepted r).val (invoke r).inv.ops (approval r) := by
  have ready : AssetPermitExamples.run (template r) = some (ops r) := by
    cases r <;> rw [template,AssetPermitExamples.instantiate] <;> decide +kernel
  rw [AssetPermitExamples.singleton] at ready
  obtain ⟨valid,issued⟩ := AssetPermit.compile_iff.mp ready
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted (delivery r)
  have path := bound.evidence.route
  have aliasFree := BrowserSubmission.unchanged (delivery r) "contract_alias" (by decide)
  have parsed : AssetPayload.read (approval r).ticket.signature ((approval r).ticket.fields "payload") =
      some (approval r).ticket.args := by
    change AssetPayload.read (template r).ticket.signature
      (BrowserExample.context.fields (delivery r).sent.req.body "payload") = some (template r).ticket.args
    rw [bound.payload]
    change AssetPayload.read (template r).ticket.signature (some (text r)) = _
    exact (AssetPayload.read_iff (by cases r <;> decide)).mpr
      ⟨by cases r <;> decide +kernel,by cases r <;> decide +kernel⟩
  have pos : (delivery r).prep.stable.target.address = (approval r).ticket.address := by
    cases r <;> rfl
  have method : (delivery r).prep.stable.target.entrypoint = (approval r).ticket.method := by
    cases r <;> rfl
  exact ⟨sole r,
    ⟨rfl,path.1,path.2.1,path.2.2,bound.authority,bound.address.trans (congrArg some pos),
      aliasFree,bound.entry.trans (congrArg some method),valid.resolver,valid.name,valid.declared,parsed⟩,
    issued⟩

theorem selected (r : Phase) :
    PostedHistory.lookup policy (batch (invoke r)) = some (approval r) :=
  PostedHistory.lookup_iff.mpr ⟨0,(accepted r).val,by simp [batch,tagged],rfl,issued r⟩

theorem projected : posted opening history = [batch (invoke .deposit),batch (invoke .fill)] :=
  rfl

theorem steps : step policy manager start (batch (invoke .deposit)) = some funded ∧
    step policy manager funded (batch (invoke .fill)) = some paid := by
  simp only [step,selected,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl⟩

private theorem two {n : Nat} {α : Type} (f : α → PostedHistory.Batch n → Option α)
    {s v t : α} {x y : PostedHistory.Batch n}
    (first : f s x = some v) (second : f v y = some t) :
    scan f s [x,y] = some t := by
  simp only [scan,first,second,Option.bind_some]

theorem replay : scan (step policy manager) start (posted start.ledger history) = some paid := by
  change scan _ _ (posted opening history) = _
  rw [projected]
  exact two _ steps.1 steps.2

private theorem ordered (rs : List Phase) {l tail : List (Step people 3)} {x : Call 3}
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
  obtain ⟨r,rfl,hit⟩ := ordered phases split
  rw [tagged] at tag
  cases tag
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted (delivery r)
  exact ⟨bound.evidence.route.2.1,(SignerTimeline.request _ 0 (accepted r)).mpr
    (.inr ⟨.browser (delivery r),hit,rfl⟩),sig,"intents.settlement_router","intents.settlement_router",
    (delivery r).prep.stable.target.entrypoint,bound.evidence.signature,bound.authority,
    by cases r <;> exact bound.address,bound.entry,rfl,by cases r <;> rfl⟩

private theorem consistent (r q : Phase) :
    SpendAudit.consistent (n := 3) people.sha 0 (accepted r).val
      (.release 0 (accepted q).val true) = true := by
  rw [SpendAudit.consistent]
  split
  · rename_i eq
    have same := samePhase (r := r) (q := q) eq.2
    subst q
    let a := (accepted r).val
    change (true && decide (a.network = a.network ∧ a.method = a.method ∧ a.path = a.path ∧
      a.pairs = a.pairs ∧ a.body = a.body ∧ a.timestamp = a.timestamp ∧ a.nonce = a.nonce)) = true
    simp
  rfl

theorem permitted (r : Phase) :
    EffectAudit.permitted people.sha (inputs history) (permits policy) (invoke r) = true := by
  have permit : permits policy 0 (accepted r).val = some (invoke r).inv.ops :=
    AssetPermit.permits_iff.mpr ⟨_,issued r⟩
  have seen : inputs history =
      [.release 0 (accepted .deposit).val true,.invoke (invoke .deposit),
       .release 0 (accepted .fill).val true,.invoke (invoke .fill)] := rfl
  rw [EffectAudit.permitted,tagged,seen]
  have yes (q : Phase) : SpendAudit.consistent people.sha 0 (accepted r).val
      (.invoke (invoke q)) = true := rfl
  simp only [List.all_cons,List.all_nil,SpendAudit.unexposed,consistent,yes,Bool.true_and,permit,
    decide_true]

theorem ok :
    accept policy.users opening history (permits policy) = true := by
  have valid := (SignerAudit.accept_iff ..).mpr timed
  have bs : batches opening (inputs history) = [invoke .deposit,invoke .fill] := rfl
  rw [accept,EffectAudit.replay,SignerAudit.replay_eq,valid,bs]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true ?_⟩,?_⟩
  · simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      not_false_eq_true,List.nodup_nil,or_false,and_true]
    intro eq
    simp only [EffectAudit.message,tagged,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    exact Phase.noConfusion (samePhase eq.2)
  simp only [List.all_cons,List.all_nil,permitted,Bool.and_true]

theorem coherent : SharedSafety.Coherent (events history) :=
  fun _ _ _ _ _ => rfl

private theorem safe (r q : Phase) :
    SharedCheck.safe (n := 3) people.verification people.sha 0 (accepted r).val
      (.release 0 (accepted q).val true) = true := by
  rw [SharedCheck.safe]
  split
  · rename_i eq
    have same := samePhase (r := q) (q := r) eq.2
    subst q
    simp
  rfl

private theorem test {ys : List (SignerAudit.Input 3)} {b : PostedHistory.Batch 3} {k : Nat} {req : CanonicalRequest.Request}
    (tag : b.tag = some (k,req))
    (pass : ys.all (SharedCheck.safe people.verification people.sha k req) = true) :
    SharedCheck.guard people.verification people.sha ys b = true := by
  rw [SharedCheck.guard,tag]
  exact pass

private theorem allInputs (f : SignerAudit.Input 3 → Bool)
    (released : ∀ q, f (.release 0 (accepted q).val true) = true)
    (used : ∀ q, f (.invoke (invoke q)) = true) : (inputs history).all f = true := by
  have seen : inputs history =
      [.release 0 (accepted .deposit).val true,.invoke (invoke .deposit),
       .release 0 (accepted .fill).val true,.invoke (invoke .fill)] := rfl
  rw [seen]
  simp only [List.all_cons,List.all_nil,released,used,Bool.true_and]

private theorem guard (r : Phase) :
    SharedCheck.guard people.verification people.sha (inputs history) (batch (invoke r)) = true := by
  have yes (q : Phase) : SharedCheck.safe people.verification people.sha 0 (accepted r).val
      (.invoke (invoke q)) = true := rfl
  have tag : (batch (invoke r)).tag = some (0,(accepted r).val) := by simp [batch,tagged]
  exact test tag (allInputs _ (safe r) yes)

private theorem fresh {α : Type} (f : PostedHistory.Batch 3 → α)
    (inj : ∀ r q, f (batch (invoke r)) = f (batch (invoke q)) → r = q) :
    ((posted opening history).map f).Nodup := by
  rw [projected]
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    not_false_eq_true,List.nodup_nil,or_false,and_true]
  exact fun e => Phase.noConfusion (inj _ _ e)

theorem checked :
    SharedSafety.accept policy.users opening history (WriterAudit.permits policy) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,ok⟩
  have first : ((posted opening history).map (SharedCheck.request people.verification)).Nodup := by
    apply fresh
    intro r q eq
    simp only [SharedCheck.request,batch,tagged,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    exact samePhase (congrArg (CanonicalRequest.signed SignedExample.sha) eq.2)
  have second :
      ((posted opening history).map (SharedCheck.message people.verification people.sha)).Nodup := by
    apply fresh
    intro r q eq
    simp only [SharedCheck.message,batch,tagged,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    exact samePhase eq.2
  rw [SharedCheck.accepted,SharedCheck.check,decide_eq_true first,decide_eq_true second,projected]
  simp only [List.all_cons,List.all_nil,guard,Bool.and_true]

theorem read (r : Phase) :
    WriterBody.decode policy.users 0 (accepted r).val.body =
      some (WriterBody.input (approval r).ticket) := by
  obtain ⟨req,tag,_,_,body⟩ := WriterBody.recovered (PostedHistory.lookup_iff.mp (selected r))
  rw [tagged] at tag
  obtain ⟨k,same⟩ := Prod.mk.inj (Option.some.inj tag)
  rw [← k,← same] at body
  exact body

private theorem location (r : Phase) :
    ∃ l tail t, history = l ++ .invoke (invoke r) :: tail ∧
      Ledger.run (invoke r).inv.auth (ledger opening l) (invoke r).inv.ops = some t ∧
      (invoke r).inv.ops ≠ [] := by
  cases r with
  | deposit =>
    exact ⟨[.observe (.send 0 (.browser (delivery .deposit)))],action .fill,
      funded.ledger,rfl,rfl,by decide⟩
  | fill =>
    exact ⟨action .deposit ++ [.observe (.send 0 (.browser (delivery .fill)))],[],
      paid.ledger,rfl,rfl,by decide⟩

/-- A release of a matching request must come from that route's own
    send. The other browser sends have distinct nonce fields. -/
theorem only {j : Nat} {msg : Delivery (people.context j)} {r : Phase}
    (hit : .send j (.browser msg) ∈ events history)
    (bound : SharedSafety.Released people 0 (accepted r) j msg) :
    j = 0 ∧ msg = delivery r := by
  change SignerTimeline.Event.send j (.browser msg) ∈
    [SignerTimeline.Event.send (p := people) 0 (.browser (delivery .deposit)),
     .send 0 (.browser (delivery .fill))] at hit
  have single (q : Phase) (same : SignerTimeline.Event.send (p := people) j (.browser msg) =
      .send 0 (.browser (delivery q))) : j = 0 ∧ msg = delivery r := by
    cases same
    have eq := samePhase (r := r) (q := q) bound.2.2.2.1
    subst q
    exact ⟨rfl,rfl⟩
  rcases List.mem_cons.mp hit with first | rest
  · exact single .deposit first
  exact single .fill (List.mem_singleton.mp rest)

theorem signing (r : Phase) :
    ∃ l tail t, history = l ++ .invoke (invoke r) :: tail ∧
      Ledger.run (invoke r).inv.auth (ledger opening l) (invoke r).inv.ops = some t ∧
      SharedSafety.Secure history l tail t 0 (accepted r) ∧
      SharedSafety.Earliest l 0 (accepted r) 0 (delivery r) ∧
      WriterKey.Signed (p := people) policy.users 0 (accepted r)
        (WriterBody.input (approval r).ticket) 0 (delivery r) := by
  obtain ⟨l,tail,t,split,ran,active⟩ := location r
  obtain ⟨k,req,tag,_,_,secure⟩ := SharedSafety.atCall coherent checked split ran active
  rw [tagged] at tag
  cases tag
  obtain ⟨j,msg,early⟩ := secure.first
  have hit : SignerTimeline.Event.send (p := people) j (.browser msg) ∈ events l := by
    obtain ⟨left,right,eq,_⟩ := early.2
    rw [eq]
    simp
  have all : events l ⊆ events history := by
    rw [split,show events (l ++ .invoke (invoke r) :: tail) = events l ++ events tail by simp [events]]
    exact List.subset_append_left _ _
  obtain ⟨rfl,rfl⟩ := only (all hit) early.1
  exact ⟨l,tail,t,split,ran,secure,early,WriterKey.signedBy (read r) early.1 rfl⟩

theorem exported (r : Phase) :
    PrivateRecord.chars (KeyContinuity.written (stage key)) = some (key ++ "\n") ∧
    ClientEcho.Projection.signerKey key = (delivery r).input.secret ∧
    SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
      some (people.secret 0) ∧
    WriterKey.Signed (p := people) policy.users 0 (accepted r)
      (WriterBody.input (approval r).ticket) 0 (delivery r) := by
  obtain ⟨_,_,_,_,_,_,_,signed⟩ := signing r
  obtain ⟨_,selected,parsed⟩ := KeyContinuity.selected (loaded r) rfl
  exact ⟨PrivateRecord.chars_iff.mpr (KeyContinuity.emitted emittedKey).1,selected,parsed,signed⟩

end SoraSwap.EscrowAuditExamples
