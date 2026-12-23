/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmDelivery
import SoraSwap.CodeC10DlmmLaunch
import SoraSwap.CodeC10DlmmPackets

/-!
Use the approved payload to initialize the pool or its router. A routed
swap also needs a live child dispatch with matching installed arguments.
The selected pool guest supplies all arguments, memory, fuel and the
result to the payout check. Require that every transfer in these same
guests settles the selected row between consecutive history prefixes.
The driver supplies the host, directory, allocation data and observations
of the surrounding reads.
-/
namespace SoraSwap.CodeC10DlmmInvocation
open CodeC10GuestCalls (Invocation Origin)
open CodeC10Guest (result execute)
open CodeC10GuestDisclosure (Reads stream contents)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ChildLaunch (Registry admits admitted)
open CodeC10DlmmChild (Dispatch child Checked)
open CodeC10DlmmRelease (Request method signers)
open CodeC10DlmmOrigin (Source Guarded)
open CodeC10DlmmSequence (Bundle Audited assumeRoots)
open CodeC10DlmmWitness (Frame Evidence project trusted)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmDisclosure (Protected)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodePoolBundle (root)
open AssetAccess (Entry)
open StatePoint (Store commitment)
open StateCell (Codec)
open StateRoot (Word)
open LiquidityPosted (Manager State Ready)
open DlmmVerify (Observation scan)
open DlmmReturn (Notice)
open SignerTimeline (Population Event)
open MultiSigner (Step events)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open SwapIntent (Route route)

structure Query where
  seed : Seed
  dispatch : Option Dispatch
  delivery : Option CodeC10DlmmDelivery.Evidence
  index : Nat
  left : Reads
  right : Reads

def request (q : Query) (k : Invocation) (extra : Bytes) : Request :=
  ⟨k.ctx,k.regs,k.steps,q.index,q.left,(true,extra)::q.right⟩

def choose (files : List Loaded) (bundle : List Entry) (table : Table)
    (resolve : Registry) (j : Invocation) (via : Option Dispatch) (side : Bool)
    (amount minimum : Nat) (full : Bool) : Option Invocation := do
  guard (admits files bundle j)
  let path ← route j.source.name
  guard (path.full = full)
  match via with
  | none =>
    guard (path.via = false ∧ j.image.file.owner = CodePoolABI.owner ∧
      j.root = root (method side full))
    return j
  | some h =>
    guard (path.via = true ∧ full = true ∧ j.image.file.owner = CodeC10RouteTable.owner)
    child files bundle table resolve j h side amount minimum

def Linked (files : List Loaded) (bundle : List Entry) (table : Table)
    (resolve : Registry) (j : Invocation) (via : Option Dispatch) (side : Bool)
    (amount minimum : Nat) (full : Bool) (k : Invocation) :=
  Origin files bundle j ∧ Origin files bundle k ∧ k.image.file.owner = CodePoolABI.owner ∧
  k.root = root (method side full) ∧
  ∃ path, route j.source.name = some path ∧ path.full = full ∧
    match via with
    | none => path.via = false ∧ k = j
    | some h => path.via = true ∧ full = true ∧ j.image.file.owner = CodeC10RouteTable.owner ∧
      Checked files bundle table resolve j h side amount minimum k

variable {files : List Loaded} {bundle : List Entry} {table : Table}
    {resolve : Registry} {j k : Invocation} {q : Query} {via : Option Dispatch}
    {side full : Bool} {amount minimum : Nat}

theorem linked (schemas : CodeC10ChildSchema.Verified files table)
    (chain : CodeC10Chain.Verified files bundle table)
    (go : choose files bundle table resolve j via side amount minimum full = some k) :
    Linked files bundle table resolve j via side amount minimum full k := by
  simp only [choose,Option.bind_eq_bind,Option.bind_eq_some_iff] at go
  obtain ⟨_,init,path,found,_,mode,rest⟩ := go
  simp [guard] at init mode
  have parent := admitted.mp init
  cases via with
  | none =>
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨direct,owner,atRoot⟩,rfl⟩ := rest
    exact ⟨parent,parent,owner,atRoot,path,found,mode,direct,rfl⟩
  | some h =>
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨routed,rfl,owner⟩,ran⟩ := rest
    have childOk := CodeC10DlmmChild.checked schemas chain ran
    obtain ⟨vs,v,_,_,sent,_⟩ := childOk.2.2.2
    exact ⟨parent,sent.origin,childOk.1,childOk.2.1,path,found,mode,routed,rfl,owner,childOk⟩

theorem endpoints (link : Linked files bundle table resolve j via side amount minimum full k) :
    CodeC10DlmmTrace.Endpoints files bundle table j k via := by
  obtain ⟨origin,child,_,_,_,_,_,path⟩ := link
  refine ⟨origin,child,?_⟩
  intro h present
  subst via
  obtain ⟨seen,site,events,atSite,sent,_⟩ := path.2.2.2.2.2.2
  exact ⟨seen,site,events,atSite,sent.edge⟩

/-- The router must publish the same envelope captured at the pool.
    Reject missing child evidence and spurious evidence on a direct call. -/
def receipt (codec : Codec) (src : CodeC10ReturnAccess.Source) (j k : Invocation)
    (q : Query) (paid : Nat) : Option Bytes :=
  match q.dispatch,q.delivery with
  | none,none => some []
  | some h,some proof => do
    let (amount,packet) ← CodeC10PoolRead.read codec src k.ctx k.root k.regs k.mem k.steps
    guard (amount = paid)
    CodeC10DlmmDelivery.check codec j k h proof paid packet
  | _,_ => none

def Receipt (codec : Codec) (src : CodeC10ReturnAccess.Source) (j k : Invocation)
    (q : Query) (paid : Nat) (packet extra : Bytes) : Prop :=
  match q.dispatch,q.delivery with
  | none,none => extra = []
  | some h,some proof => CodeC10DlmmDelivery.Delivered codec src j k h proof paid packet extra
  | _,_ => False

theorem delivered {codec : Codec} {src : CodeC10ReturnAccess.Source} {paid : Nat}
    {w : CodeC10Region.Store} {u : CodeC10Guest.State} {packet extra : Bytes}
    (link : Linked files bundle table resolve j q.dispatch side amount minimum full k)
    (done : k.done = some w) (ran : execute k.ctx k.root k.regs k.mem k.steps = some u)
    (out : CodeC10HubReturn.Output codec src w u.space.mem paid packet)
    (ok : receipt codec src j k q paid = some extra) :
    Receipt codec src j k q paid packet extra := by
  obtain ⟨_,_,_,_,_,_,_,call⟩ := link
  unfold receipt at ok
  unfold Receipt
  cases via : q.dispatch <;> cases haveProof : q.delivery <;>
    simp only [via,haveProof,Option.some.injEq] at ok call ⊢
  · exact ok.symm
  · contradiction
  · contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨num,bytes⟩,read,_,value,check⟩ := ok
    simp [guard] at value
    subst num
    obtain ⟨w',u',done',ran',_,raw⟩ := CodeC10PoolRead.accepted.mp read
    cases Option.some.inj (done.symm.trans done')
    cases Option.some.inj (ran.symm.trans ran')
    cases Option.some.inj ((CodeC10ArgumentBytes.exact out.exact out.bytes).symm.trans raw)
    exact CodeC10DlmmDelivery.checked call.2.2.2 read check

variable {n : Nat} {p : Population}

def check (files : List Loaded) (bundle : List Entry) (table : Table) (resolve : Registry)
    (names : Names) (manager : Manager n) (s : State n) (tag : Word)
    (fs : List Evidence) (bs : List Bundle) (ks : List Codec) (os : List (Observation n))
    (c : Codecs) (keys : Credentials) (es : List (Event p)) (idle : List Nat)
    (texts : List String) (src : CodeC10ReturnAccess.Source)
    (host : CodeC10DlmmPosting.Input n) (q : Query) : Option Bytes := do
  guard (q.dispatch.all fun h => h.address == manager.pool.poolAddress)
  let (_,rs) ← scan manager s os
  let row ← rs[q.index]?
  let .swap side amount minimum full := row.terms | none
  let o ← os[q.index]?
  let codec ← ks[q.index]?
  let j ← CodeC10DlmmLaunch.start codec o.policy.users q.seed o.posted es
  let k ← choose files bundle table resolve j q.dispatch side amount minimum full
  let us ← CodeC10DlmmTrace.schedule j k q.dispatch
  let _ ← CodeC10DlmmPosting.stage codec o.policy.resolve host us o.posted.ops
  let ps ← us.mapM CodeC10DlmmPackets.read
  let extra ← receipt codec src j k q row.result
  let raw ← CodeC10DlmmPayout.check names manager s tag fs bs ks os c keys es idle texts src
    (request q k extra) k.mem
  guard (CodeC10DlmmPackets.screen bs fs c keys es (signers rs idle) texts (stream q.left) ps raw)
  return raw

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
      Audited names manager s z db frames bs ks os rs ∧
      CodeC10DlmmLaunch.Bound policy opening xs o row codec q.seed j ∧
      Linked files bundle table resolve j q.dispatch side amount minimum full k ∧
      (∀ h, q.dispatch = some h → h.address = manager.pool.poolAddress) ∧
      row.ticket.args.lookup "amount_in" = some (AssetNumber.magnitude amount) ∧
      row.ticket.args.lookup "min_out" = some (AssetNumber.magnitude minimum) ∧
      o.result = row.result ∧ 0 < row.result ∧ minimum ≤ row.result ∧
      (∃ a l x, o.posted = PostedHistory.batch x ∧
        scan manager s (os.take q.index) = some (a,rs.take q.index) ∧
        scan manager s (os.take (q.index+1)) = some (l,rs.take (q.index+1)) ∧
        (∃ w f b, (db :: frames.map Prod.fst)[q.index]? = some w ∧
          frames[q.index]? = some f ∧ bs[q.index]? = some b ∧
          CodeC10DlmmSequence.Entry names manager a l w f b codec o x row) ∧
        CodeC10DlmmReplay.Replayed files table manager policy a l x row ∧
        (let v := manager.pool.snapshot row.ticket
         l.ledger.balance v.output row.actor = a.ledger.balance v.output row.actor + row.result) ∧
        ∃ t prices us ds requests ps,
          CodeC10DlmmPosting.post codec policy.resolve host j k q.dispatch o.posted.ops = some (t,prices) ∧
          CodeC10DlmmPosting.Verified files bundle table codec policy.resolve host j k q.dispatch
            o.posted.ops t prices us ds requests ∧
          CodeC10DlmmPosting.finish host us ds a.market.auth a.ledger = some ⟨t,prices,requests,l.ledger⟩ ∧
          CodeC10GuestLedger.Sound host.opening a.ledger host.fees (us.map CodeC10PrincipalTree.Visit.window)
            ds ⟨t,prices,requests,l.ledger⟩ ∧
          CodeC10DlmmPackets.Captured codec policy.resolve us host.policies host.origins ds requests ps ∧
          (let trace := CodeC10DlmmPackets.joined (stream q.left) ps raw
           Guarded policy opening xs c keys trace ∧
           ∀ cut, List.IsInfix cut trace →
             Protected bs (frames.map project) c keys (events xs) (signers rs idle) texts cut)) ∧
      ∃ w u packet extra, k.done = some w ∧ execute k.ctx k.root k.regs k.mem k.steps = some u ∧
        CodeC10HubReturn.Output codec src w u.space.mem row.result packet ∧
        Receipt codec src j k q row.result packet extra ∧
        raw = stream q.left ++ contents w ++ packet ++ extra ++ stream q.right ∧
        ∀ cut, List.IsInfix cut raw →
          Protected bs (frames.map project) c keys (events xs) (signers rs idle) texts cut

set_option maxHeartbeats 500000 in
theorem bound (audit : CodeC10ByteAudit.Checked files bundle table)
    (programs : CodeC10DlmmReplay.Programs files table)
    (schemas : CodeC10ChildSchema.Verified files table)
    (chain : CodeC10Chain.Verified files bundle table)
    (payout : CodeC10DlmmPayout.Bound files table) : Bound files bundle table := by
  intro n p xs opening policy names manager s db frames bs ks os c keys idle texts src resolve host q raw
    history ready trust roots pass
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at pass
  obtain ⟨_,whereTo,⟨z,rs⟩,seen,row,hit,rest⟩ := pass
  have address : ∀ h, q.dispatch = some h → h.address = manager.pool.poolAddress := by
    intro h routed
    simpa [routed,guard] using whereTo
  split at rest <;> try contradiction
  rename_i side amount minimum full shape
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨o,entry,codec,found,j,start,k,go,visits,trace,⟨t,prices⟩,staged,ps,packets,
    extra,recorded,bytes,released,_,filtered,eq⟩ := rest
  cases Option.some.inj eq
  have posted : CodeC10DlmmPosting.post codec o.policy.resolve host j k q.dispatch o.posted.ops =
      some (t,prices) := Option.bind_eq_some_iff.mpr ⟨visits,trace,staged⟩
  have link := linked schemas chain go
  obtain ⟨origin,guest,owner,atRoot,_⟩ := id link
  obtain ⟨guarded,z',rs',row',codec',side',amount',minimum',full',seen',hit',found',shape',run,
      o',entry',_,agrees,positive,low,_,w,u,packet,done,ran,output,joined,safe,_⟩ :=
    payout (req := request q k extra) (m := k.mem) history ready trust roots guest.location.loaded owner released
  cases Option.some.inj (seen.symm.trans seen')
  cases Option.some.inj (hit.symm.trans hit')
  cases Option.some.inj (found.symm.trans found')
  cases Option.some.inj (entry.symm.trans entry')
  cases shape.symm.trans shape'
  have samePolicy := history.policy o (List.mem_of_getElem? entry)
  rw [samePolicy] at start posted
  have sent := CodeC10DlmmLaunch.bound history run hit entry found start
  obtain ⟨a,l,db0,f,b,codec0,obs,x,dbAt,frame,book,codecAt,obsAt,prior,after,step⟩ :=
    run.atBoundary q.index row hit
  cases Option.some.inj (codecAt.symm.trans found)
  cases Option.some.inj (obsAt.symm.trans entry)
  have replayed := CodeC10DlmmReplay.replayed programs step.paid
  rw [samePolicy] at replayed
  obtain ⟨path,offer,_,_,_,_,price,who,size,limit,paidOut,settled,_⟩ :=
    replayed side amount minimum full shape
  have paid := SwapIntent.priced price
  have credit := settled.traderReceived
  rw [paidOut,who] at credit
  have debits : Ledger.run a.market.auth a.ledger o.posted.ops = some l.ledger := by
    rw [step.source]
    exact step.paid.executed
  obtain ⟨us,ds,requests,ok⟩ := CodeC10DlmmPosting.verified audit (endpoints link) posted
  have committed := ok.payment debits
  cases Option.some.inj (trace.symm.trans ok.trace)
  have read := CodeC10DlmmPackets.captured ok.read packets
  simp [guard] at filtered
  have privateTrace := CodeC10DlmmPackets.screened filtered
  obtain ⟨_,_,reviewed⟩ := history.audit
  have allKeys := CodeC10DlmmOrigin.guarded reviewed privateTrace
  have final : k.done = some w := by rw [Invocation.done,atRoot]; exact done
  have executed : execute k.ctx k.root k.regs k.mem k.steps = some u := by rw [atRoot]; exact ran
  have returned := delivered link final executed output recorded
  refine ⟨guarded,z,rs,row,codec,o,side,amount,minimum,full,j,k,seen,hit,found,entry,shape,
    run,sent,link,address,?_,?_,agrees,positive,low,
    ⟨a,l,x,step.source,prior,after,⟨db0,f,b,dbAt,frame,book,step⟩,replayed,credit,
      t,prices,visits,ds,requests,ps,posted,ok,committed.1,committed.2,read,allKeys,
      fun _ hit => CodeC10DlmmDisclosure.fragment privateTrace hit⟩,
    w,u,packet,extra,final,executed,output,returned,?_,safe⟩
  · exact size ▸ paid.input
  · exact limit ▸ paid.limit
  · simpa [request,stream,List.append_assoc] using joined

end SoraSwap.CodeC10DlmmInvocation
