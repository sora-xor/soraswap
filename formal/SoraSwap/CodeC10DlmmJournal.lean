/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmInvocation
import SoraSwap.PostedCut
import SoraSwap.Accounting

/-!
Replay the same service requests on the enclosing signers' ledger. The
market history is a subsequence, so other successful batches can change
the pre-call balances. Match the changes for every account and asset
without identifying the two starting states or admission functions.
-/
namespace SoraSwap.CodeC10DlmmJournal
open CodeC10DlmmInvocation (Query check Linked Receipt)
open CodeC10DlmmOrigin (Source Guarded)
open CodeC10DlmmSequence (Bundle assumeRoots)
open CodeC10DlmmWitness (Frame project trusted)
open CodeC10DlmmDisclosure (Protected)
open CodeC10DlmmRelease (signers)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmPosting (Verified finish)
open CodeC10ArgumentBrowser (Seed prepare)
open CodeC10GuestLedger (Sound)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestDisclosure (stream)
open CodeC10Guest (execute)
open CodeC10ChildLaunch (Registry)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open AssetAccess (Entry)
open StatePoint (Store commitment)
open StateCell (Codec)
open LiquidityPosted (Manager State Ready)
open DlmmVerify (Observation scan)
open DlmmReturn (Notice)
open SignerTimeline (Population Event)
open MultiSigner (Step Call events ledger)
open PostedHistory (Policy batch)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

variable {n : Nat} {p : Population} {opening after : Ledger.State n} {xs l r : List (Step p n)}
    {x : Call n} {policy : Policy n} {os : List (Observation n)} {o : Observation n}
    {row : Notice n} {codec : Codec} {seed : Seed} {j : Invocation} {i : Nat}

structure Delta (a b s t : Ledger.State n) : Prop where
  accounts : ∀ asset owner, t.balance asset owner + a.balance asset owner =
    b.balance asset owner + s.balance asset owner
  supply : ∀ asset, t.supply asset + a.supply asset = b.supply asset + s.supply asset

theorem delta {a b s t : Ledger.State n} {f g : Ledger.Admit n} {ops : List (Ledger.Op n)}
    (localRun : Ledger.run f a ops = some b) (globalRun : Ledger.run g s ops = some t) :
    Delta a b s t := by
  constructor
  · intro asset owner
    have lhs := (Accounting.exact_batch asset owner localRun).1
    have rhs := (Accounting.exact_batch asset owner globalRun).1
    omega
  · intro asset
    have lhs := (CodeC10GuestLedger.exact localRun).assets asset
    have rhs := (CodeC10GuestLedger.exact globalRun).assets asset
    omega

/-- Recover the actual launch equation from the approved payload and
    the successful browser preparation. -/
theorem started (origin : CodeC10DlmmLaunch.Bound policy opening xs o row codec seed j) :
    CodeC10DlmmLaunch.start codec policy.users seed o.posted (events xs) = some j := by
  obtain ⟨_,_,_,_,_,v,_,_,_,_,_,_,_,_,_,_,_,_,_,chosen,init,_⟩ := origin.delivery
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff] at init
  obtain ⟨_,_,_,_,_,_,call,got,launched⟩ := init
  exact Option.bind_eq_some_iff.mpr ⟨_,chosen,Option.bind_eq_some_iff.mpr ⟨call,got,launched⟩⟩

def Earlier (policy : Policy n) (xs l : List (Step p n)) (x : Call n)
    (o : Observation n) (row : Notice n) (codec : Codec) (seed : Seed) (j : Invocation) :=
  ∃ req v sig, x.tag = some (row.ticket.key,req) ∧ row.ticket.request = req.val ∧
    Event.send row.ticket.key (.browser v) ∈ events l ∧ req.val = v.sent.req ∧
    BrowserSubmission.Bound v sig ∧
    WriterBody.prepared policy.users row.ticket.key v.prep = some (WriterBody.input row.ticket) ∧
    CodeC10ArgumentSelection.select codec.profile codec.network policy.users seed [o.posted]
      (events xs) = some v.exchange.localPayload ∧
    prepare codec.profile codec.network policy.users row.ticket.key v seed = some j

theorem prior (source : Source policy opening xs os)
    (origin : CodeC10DlmmLaunch.Bound policy opening xs o row codec seed j)
    (cut : PostedCut.At opening xs (os.map Observation.posted) i o.posted l x r after) :
    Earlier policy xs l x o row codec seed j := by
  obtain ⟨_,_,audit⟩ := source.audit
  obtain ⟨a,req,valid,tag,body,_,_,⟨v,sig,sent,same,proof,input⟩,_⟩ :=
    WriterAudit.released (d := policy) audit.audit audit.codec cut.split cut.commit cut.active
  obtain ⟨_,lookup,eq⟩ := origin.approval
  rw [cut.entry,PostedHistory.lookup_iff.mpr valid] at lookup
  cases Option.some.inj lookup
  have marked : o.posted.tag = some (a.ticket.key,req.val) := by rw [cut.entry,batch,tag]; rfl
  have seen : Event.send a.ticket.key (.browser v) ∈ events xs := by
    rw [cut.split]
    simpa [events] using Or.inl (b := Event.send a.ticket.key (.browser v) ∈ events r) sent
  have payload := CodeC10DlmmLaunch.prepared marked seen same (started origin)
  unfold Earlier
  rw [← eq]
  exact ⟨req,v,sig,tag,body,sent,same,proof,input,payload⟩

def Bound (files : List Loaded) (bundle : List Entry) (table : Table) :=
  ∀ {n} {p : Population} {xs : List (Step p n)} {opening : Ledger.State n}
    {policy : PostedHistory.Policy n} {names : Names} {manager : Manager n} {s : State n}
    {db : Store} {frames : List Frame} {bs : List Bundle} {ks : List Codec}
    {os : List (Observation n)} {c : Codecs} {keys : Credentials} {idle : List Nat}
    {texts : List String} {src : CodeC10ReturnAccess.Source} {resolve : Registry}
    {host : CodeC10DlmmPosting.Input n} {q : Query} {raw : Bytes},
    Source policy opening xs os → Ready manager s → trusted db frames → assumeRoots db frames bs →
    check files bundle table resolve names manager s (commitment db) (frames.map project)
      bs ks os c keys (events xs) idle texts src host q = some raw →
    Guarded policy opening xs c keys raw ∧
    ∃ z rs row codec o side amount minimum full j k,
      scan manager s os = some (z,rs) ∧ rs[q.index]? = some row ∧ ks[q.index]? = some codec ∧
      os[q.index]? = some o ∧ row.terms = .swap side amount minimum full ∧
      CodeC10DlmmLaunch.Bound policy opening xs o row codec q.seed j ∧
      Linked files bundle table resolve j q.dispatch side amount minimum full k ∧
      0 < row.result ∧ minimum ≤ row.result ∧
      ∃ a b l x r after t prices us ds requests ps,
        scan manager s (os.take q.index) = some (a,rs.take q.index) ∧
        scan manager s (os.take (q.index+1)) = some (b,rs.take (q.index+1)) ∧
        PostedCut.At opening xs (os.map Observation.posted) q.index o.posted l x r after ∧
        Earlier policy xs l x o row codec q.seed j ∧
        Verified files bundle table codec policy.resolve host j k q.dispatch o.posted.ops
          t prices us ds requests ∧
        finish host us ds a.market.auth a.ledger = some ⟨t,prices,requests,b.ledger⟩ ∧
        finish host us ds x.inv.auth (ledger opening l) = some ⟨t,prices,requests,after⟩ ∧
        Sound host.opening (ledger opening l) host.fees (us.map CodeC10PrincipalTree.Visit.window)
          ds ⟨t,prices,requests,after⟩ ∧
        Delta a.ledger b.ledger (ledger opening l) after ∧
        (let v := manager.pool.snapshot row.ticket
         after.balance v.output row.actor =
           (ledger opening l).balance v.output row.actor + row.result) ∧
        CodeC10DlmmPackets.Captured codec policy.resolve us host.policies host.origins ds requests ps ∧
        (let trace := CodeC10DlmmPackets.joined (stream q.left) ps raw
         Guarded policy opening xs c keys trace ∧
         ∀ cut, List.IsInfix cut trace →
           Protected bs (frames.map project) c keys (events xs) (signers rs idle) texts cut) ∧
        ∃ w u packet extra, k.done = some w ∧ execute k.ctx k.root k.regs k.mem k.steps = some u ∧
          CodeC10HubReturn.Output codec src w u.space.mem row.result packet ∧
          Receipt codec src j k q row.result packet extra ∧
          ∀ cut, List.IsInfix cut raw →
            Protected bs (frames.map project) c keys (events xs) (signers rs idle) texts cut

theorem bound {files : List Loaded} {bundle : List Entry} {table : Table}
    (invoked : CodeC10DlmmInvocation.Bound files bundle table) : Bound files bundle table := by
  intro n p xs opening policy names manager s db frames bs ks os c keys idle texts src resolve host q raw
    source ready trust roots pass
  obtain ⟨guarded,z,rs,row,codec,o,side,amount,minimum,full,j,k,run,hit,found,entry,shape,
    _,origin,link,_,_,_,_,positive,low,
    ⟨a,b,y,batchEq,before,next,⟨_,_,_,_,_,_,step⟩,_,credit,t,prices,us,ds,requests,ps,
      _,ok,localFinish,_,captured,protectedTrace⟩,
    w,u,packet,extra,done,ran,output,delivered,_,safe⟩ := invoked source ready trust roots pass
  have selected : (os.map Observation.posted)[q.index]? = some o.posted := by
    simp [List.getElem?_map,entry]
  obtain ⟨l,x,r,after,cut⟩ := PostedCut.selected source.ordered selected
  have signed := prior source origin cut
  have globalRun : Ledger.run x.inv.auth (ledger opening l) o.posted.ops = some after := by
    rw [cut.entry]
    exact cut.commit
  have localRun : Ledger.run a.market.auth a.ledger o.posted.ops = some b.ledger := by
    rw [batchEq]
    exact step.paid.executed
  obtain ⟨globalFinish,sound⟩ := ok.payment globalRun
  have compare := delta localRun globalRun
  refine ⟨guarded,z,rs,row,codec,o,side,amount,minimum,full,j,k,run,hit,found,entry,shape,
    origin,link,positive,low,a,b,l,x,r,after,t,prices,us,ds,requests,ps,before,next,cut,
    signed,ok,localFinish,globalFinish,sound,compare,?_,captured,protectedTrace,
    w,u,packet,extra,done,ran,output,delivered,safe⟩
  have exactChange := compare.accounts (manager.pool.snapshot row.ticket).output row.actor
  dsimp only at credit ⊢
  omega

end SoraSwap.CodeC10DlmmJournal
