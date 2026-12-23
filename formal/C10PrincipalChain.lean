/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalCustody
import C10Publication

/-! Match a signing session and a service site to the operand bytes and
the committed event by occurrence. No uniqueness of amounts, request
bodies, entry names or native event values is required. -/
namespace SoraSwap.C10PrincipalChain
open NativeC10PrincipalPosition (Packet Dispatch Posted Indexed)
open CodeC10GuestTree (Principal)
open CodeC10GuestJournal (Corresponds)
open CodeC10GuestQueue (Aligned)
open CodeC10PrincipalTree (collect aligned localLive)
open CodeC10HostFrame (expected)
open CodeC10Events (service)
open WriterCustody (Sessions Audited)
open MultiSigner (events)
set_option Elab.async false
open NativeC10PrincipalOutput (Bound Audit)
open NativeC10ReceiptOutput (Plan)
open NativeC10ChildReceipt (Transcript)
open NativeC10PriceReceipt (Priced)
open NativeC10Privacy (View)
open NativeC10Settlement (Settlement tagged)
open NativePosting (Tagged selected full)
open NativeScale (Layout)
open CodeC10ChildTree (Env)
open CodeC10HostQueue (Input State Pricing Effect project)
open CodeC10GuestQueue (requests)
open CodeC10PrincipalTree (Visit Live)
open CodeC10PrincipalPackets (read slots Spells values)
open CodeC10PrincipalValue (context)
open CodeC10PrincipalNames (Matches)
open CodeC10PriceDebit (Reading)
open CodeC10PriceSchedule (production)
open CodeC10Exposure (ops)
open CodeC10GuestDisclosure (stream)
open CodeC10HostLimits (suffix)
open MultiSigner (ledger journal)
open IdSyntax (Profile)
open SigningFiles (Bytes)

variable {n : Nat} {m : Layout n} {rs : List NativeDirect.Row}
    {w v : NativeProgram.Store} {call : MultiSigner.Call n}
    {bank : Ledger.State n} {o : Ledger.Op n} {j : Nat}
    {log : List Iroha.LedgerEvent}

open NativeC10Package (Record)
open NativeC10JournalReceipt (paths)
open NativeC10Registry (observe)
open NativeC10Payment (configured)
open CodeC10GuestDirect (emitted)
open CodeC10HostFrame (Request)

variable {env : Env} {profile : Profile} {chain : UInt16} {names : CodePublicFrame.Names n}
    {fuel : Nat} {ms : List Reading} {t : Transcript n} {tr : View n} {s : State n}
    {query : Option CodeC10Queue.Catalog} {fees : Pricing n} {plan : Plan n} {audit : Audit}
    {xs : List (Input n)} {a : Priced} {approval : AssetPermit.Approval n} {raw : Bytes}
    {codes : List Nat} {messages : List Bytes} {ctx : NativeC10Registry.Context}
    {hist : NativeC10Controller.History} {states : NativeC10Registry.Capture}
    {i : NativeC10Authority.Invocation} {enc : NativeOwnerRules.Encoding}
    {protect : NativeC10Consent.Users} {limit : NativeC10Consent.Limits} {strict : Bool}
    {d : NativeC10Routing.Domains} {lit : CodeC10Exposure.Literals}
    {cs : List NativeProgram.Call} {req : CanonicalRequest.Accepted}

variable {sessions : Sessions t.p}

theorem pairAt {α β : Type} {R : α → β → Prop} {ps : List α} {es : List β} {event : β}
    (pairs : Aligned R ps es) (hit : es[j]? = some event) :
    ∃ p, ps[j]? = some p ∧ R p event := by
  induction pairs generalizing j with
  | nil => simp at hit
  | cons rel _ ih =>
    cases j with
    | zero => cases Option.some.inj hit; exact ⟨_,rfl,rel⟩
    | succ j => exact ih (j := j) hit

theorem atSite {us : List Visit} {u : Visit} {event : CodeC10Events.Event CodeC10HostFrame.Word String}
    (proof : Bound env profile chain names fuel ms t tr s query fees plan audit xs a call
      approval.ticket raw)
    (order : collect fuel a.1.1.1 a.1.1.2.children = some us)
    (visit : us[j]? = some u) (hit : (xs.map Input.event)[j]? = some event)
    (op : call.inv.ops[j]? = some o) :
    (∃ p, a.1.1.2.principals[j]? = some p ∧ u.site = p.site ∧ Corresponds p event) ∧
    (requests xs call.inv.ops)[j]? = some (expected (service event) o) := by
  obtain ⟨_,vs,called,joined⟩ := proof.closed
  rw [collect,called,Option.bind_some] at order
  have sites := (aligned joined (localLive called) order).1
  obtain ⟨p,found,link⟩ := pairAt proof.paired hit
  have same := congrArg (fun a => a[j]?) sites
  simp only [List.getElem?_map,visit,found,Option.map_some,Option.some.injEq] at same
  refine ⟨⟨p,found,same,link⟩,?_⟩
  rw [List.getElem?_map] at hit
  obtain ⟨x,seen,rfl⟩ := Option.map_eq_some_iff.mp hit
  simp [requests,List.getElem?_zipWith,seen,op]

theorem advance {pre : List NativeProgram.Call} {c : NativeProgram.Call}
    {x y : NativeProgram.Store} (first : NativeProgram.run w pre = .ok x)
    (next : NativeProgram.perform x c = .ok y) : NativeProgram.run w (pre ++ [c]) = .ok y := by
  induction pre generalizing w with
  | nil =>
    cases Except.ok.inj first
    simp [NativeProgram.run,next]
  | cons a pre ih =>
    cases h : NativeProgram.perform w a with
    | error err => simp [NativeProgram.run,h] at first
    | ok u =>
      simp only [NativeProgram.run,h,List.cons_append] at first ⊢
      exact ih first

def Placed (env : Env) (codes : List Nat) (ctx : NativeC10Registry.Context)
    (hist : NativeC10Controller.History) (states : NativeC10Registry.Capture)
    (i : NativeC10Authority.Invocation) (enc : NativeOwnerRules.Encoding) (chain : UInt16)
    (m : Layout n) (d : NativeC10Routing.Domains) (w : NativeProgram.Store) (t : Transcript n)
    (xs : List (Input n)) (tr : View n) (cs : List NativeProgram.Call) (rs : List NativeDirect.Row)
    (fees : Pricing n) (sessions : Sessions t.p) (a : Priced)
    (call : MultiSigner.Call n) (approval : AssetPermit.Approval n) (req : CanonicalRequest.Accepted)
    (us : List Visit) (j : Nat) (o : Ledger.Op n) :=
  let registry := observe env.files codes (configured env.files codes ctx enc hist) enc states
  ∃ before row after event e g pre c native x y,
    journal t.s t.xs = before ++ row :: after ∧ before.length = j ∧ row.op = o ∧
    (xs.map Input.event)[j]? = some event ∧ tr.host.rows[j]? = some e ∧
    project e.instruction = some o ∧ tr.host.gas[j]? = some g ∧
    (production fees).gas e.instruction = some g ∧
    cs[j]? = some c ∧ rs[j]? = some native ∧
    NativeC10Journal.Position i registry enc chain m d w (t.record xs)
      before row after event e pre c native x y ∧
    pre = cs.take j ∧ NativeProgram.run w (cs.take (j + 1)) = .ok y ∧
    C10PrincipalCustody.At env.files env.table (t.record xs) sessions call approval req
      before row after event ∧
    NativeC10Requests.Bound i (registry j x) enc chain t.p t.d approval req ∧
    NativeC10Requests.Bound i (registry (j + 1) y) enc chain t.p t.d approval req ∧
    CodeJournal.predicted (SourceAudit.fromModel t.d t.m t.ticks) approval.ticket j = some o ∧
    native.segment.operation = m.event o ∧
    (requests xs call.inv.ops)[j]? = some (expected (service event) o) ∧
    ∃ u p, us[j]? = some u ∧ a.1.1.2.principals[j]? = some p ∧ u.site = p.site ∧
      Corresponds p event

def Tied (env : Env) (codes : List Nat) (ctx : NativeC10Registry.Context)
    (hist : NativeC10Controller.History) (states : NativeC10Registry.Capture)
    (i : NativeC10Authority.Invocation) (enc : NativeOwnerRules.Encoding) (profile : Profile)
    (chain : UInt16) (m : Layout n) (d : NativeC10Routing.Domains) (w : NativeProgram.Store)
    (t : Transcript n) (xs : List (Input n)) (tr : View n) (cs : List NativeProgram.Call)
    (rs : List NativeDirect.Row) (fees : Pricing n) (names : CodePublicFrame.Names n)
    (call : MultiSigner.Call n) (log : List Iroha.LedgerEvent) (audit : Audit) (raw : Bytes)
    (sessions : Sessions t.p) (fuel : Nat) (a : Priced) (approval : AssetPermit.Approval n)
    (req : CanonicalRequest.Accepted) :=
    ∃ us rows, collect fuel a.1.1.1 a.1.1.2.children = some us ∧
      us.mapM read = some rows ∧ rows.length = call.inv.ops.length ∧
      stream audit.reads = stream audit.before ++ rows.flatten.flatten ++ raw ++ stream audit.after ∧
      us.length = rows.length ∧ tr.host.rows.length = rows.length ∧ tr.host.gas.length = rows.length ∧
      (selected (tagged rs)).length = rows.length ∧
      ∀ (j : Nat) o, call.inv.ops[j]? = some o →
        Packet profile chain names t xs call us rows j o ∧
        Placed env codes ctx hist states i enc chain m d w t xs tr cs rs fees
          sessions a call approval req us j o ∧
        ∃ pre post, Posted m rs log j o pre post

theorem tied
    (coverage : CodeC10Custody.Captured env.files env.bundle env.table)
    (seen : Audited sessions (events t.xs))
    (coherent : SharedSafety.Coherent (events t.xs))
    (clear : SharedCheck.accepted t.s t.xs = true)
    (record : Record env.files codes env.bundle env.table messages ctx hist states i enc chain
      m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
      names lit cs rs log call approval req)
    (bound : Bound env profile chain names fuel ms t tr s query fees plan audit xs a call
      approval.ticket raw) :
    Indexed env codes ctx hist states i enc profile chain m d w t xs tr cs rs fees names
      call log audit raw →
    Tied env codes ctx hist states i enc profile chain m d w t xs tr cs rs fees names
      call log audit raw sessions fuel a approval req := by
  rintro ⟨_,_,_,len,_,_,hostLen,gasLen,postedLen,each⟩
  obtain ⟨us,ds,rows,q,ok,same⟩ := bound.trace
  have joined := ok.privateBytes.exact
  have reads : stream plan.reads = raw := bound.release.reads.2
  rw [CodeC10PrincipalDisclosure.joined,show stream (plan.reads ++ audit.after) =
      stream plan.reads ++ stream audit.after by simp [stream],reads,← List.append_assoc] at joined
  have count := ok.count.trans (congrArg List.length same.operations)
  rw [len,← count] at hostLen gasLen postedLen
  refine ⟨us,rows,ok.ordered,ok.capture.all,count,joined,ok.capture.visits.symm,hostLen,
    gasLen,postedLen,?_⟩
  intro j o hit
  obtain ⟨_,step,sent⟩ := each j o hit
  have op : ((requests xs (ops (t.record xs))).map Request.op)[j]? = some o := by
    rw [ok.opsAt,same.operations,hit]
  rw [List.getElem?_map] at op
  obtain ⟨r,found,opEq⟩ := Option.map_eq_some_iff.mp op
  obtain ⟨u,_,b,vs,bs,cu,_,cr,live,state,_,_,valuesAt,bytes,spell⟩ := ok.capture.indexed j r found
  refine ⟨⟨r,u,b,vs,bs,by rw [← same.operations]; exact found,opEq,cu,live,state,valuesAt,cr,
    bytes,spell,ok.identities j r vs bs found valuesAt cr⟩,?_,sent⟩
  obtain ⟨before,row,after,_,effectAt,g,_,_,_,_,_,cut,pos,eq,_,host,_,
    charge,priced,_⟩ := step
  obtain ⟨event,e,_,_,pre,c,post,_,native,_,x,y,loc,_,retain,first,calls,natives,second,
    transition⟩ := record.receipt.native.atRow before row after cut
  rw [pos] at loc first second
  cases Option.some.inj ((NativeC10PrincipalPosition.splitAt retain first).symm.trans host)
  have order := transition.order.trans pos
  have beforeRun : pre = cs.take j := by rw [calls,← order,List.take_left]
  have afterRun : NativeProgram.run w (cs.take (j + 1)) = .ok y := by
    have equal : cs = (pre ++ [c]) ++ post := by simp [calls]
    have len : j + 1 = (pre ++ [c]).length := by simp [order]
    rw [equal,len,List.take_left]
    exact advance transition.prior transition.step.ok
  obtain ⟨⟨p,principal,site,corresponds⟩,reqAt⟩ :=
    atSite (approval := approval) bound ok.ordered cu loc hit
  obtain ⟨custody,prior,later,prediction⟩ :=
    C10PrincipalCustody.atPosition coverage record seen coherent clear cut
      (by rw [pos]; exact loc) transition
  have effect := transition.operation.2.2
  rw [pos] at prior later prediction
  rw [eq] at effect prediction
  exact ⟨before,row,after,event,effectAt,g,pre,c,native,x,y,cut,pos,eq,loc,host,
    transition.operation.1.trans (congrArg some eq),charge,priced,
    NativeC10PrincipalPosition.splitAt calls order,NativeC10PrincipalPosition.splitAt natives second,
    transition,beforeRun,afterRun,custody,prior,later,prediction,effect,reqAt,
    u,p,cu,principal,site,corresponds⟩

open CodeC10ChildTree (Choice)
open CodeC10ChildLaunch (Registry)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Routing (Domains)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open CodeC10HostQueue (change)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Literals)
open CodeC10ArgumentBrowser (Seed)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace)
open NativeC10PrincipalReceipt (Rules)
open NativeC10JournalReceipt (Settled)
open NativeC10ChildReceipt (Source)
open NativeC10HostReceipt (fromRows)
open NativeC10ReceiptOutput (recorded)
open NativeC10PrincipalOutput (publish)
open CodeC10ChildJournal (Observation)

theorem signature
    {seed : Seed} {before after : List (MultiSigner.Row n)} {row : MultiSigner.Row n}
    {event : CodeC10Events.Event CodeC10HostFrame.Word String}
    (record : Record env.files codes env.bundle env.table messages ctx hist states i enc chain
      m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
      names lit cs rs log call approval req)
    (issued : NativeC10ArgumentReceipt.Issued profile chain seed a.1.1.1 (t.record xs) tr
      call approval req)
    (h : C10PrincipalCustody.At env.files env.table (t.record xs) sessions call approval req
      before row after event) :
    ∃ direct sig j delivery pre post,
      SignerTimeline.Event.send approval.ticket.key (.browser direct) ∈ events t.xs ∧
      req.val = direct.sent.req ∧ BrowserSubmission.Bound direct sig ∧
      FirstCustody.First (events t.xs) approval.ticket.key req pre j delivery post ∧
      KeyCustody.Evidence t.p approval.ticket.key req j delivery (sessions pre j delivery) ∧
      BrowserSubmission.Bound delivery sig ∧
      delivery.exchange.localPayload = direct.exchange.localPayload := by
  obtain ⟨direct,sig,hit,request,bound,_⟩ := issued.1
  obtain ⟨j,b,pre,post,first,proof,ok,same⟩ :=
    h.signed record.checked.audit.codec request bound
  exact ⟨direct,sig,j,b,pre,post,hit,request,bound,first,proof,ok,same⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : NativeProgram.Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {audit : Audit} {raw : Bytes} {sessions : Sessions t.p},
    let env : Env := ⟨files,bundle,table,resolve⟩
    Audited sessions (events t.xs) → SharedSafety.Coherent (events t.xs) →
    SharedCheck.accepted t.s t.xs = true →
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    NativeScale.Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit = some raw →
    ∃ xs a v cs rs log call approval req,
      fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      tr.outcome = some ⟨none,log⟩ ∧
      Record files codes bundle table messages ctx hist states i enc chain
        m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
        names lit cs rs log call approval req ∧
      Settled (t.record xs) xs a.1.1.2.principals s query (production fees) call tr ∧
      NativeC10HostReceipt.Origins files codes ctx hist states i enc w tr xs ∧
      NativeC10ArgumentReceipt.Issued profile chain e a.1.1.1 (t.record xs) tr call approval req ∧
      NativeC10Settlement.Settlement m w v (ledger t.s t.xs) call.inv.ops rs ∧
      Bound env profile chain names fuel ms t tr s query fees plan audit xs a call approval.ticket raw ∧
      Tied env codes ctx hist states i enc profile chain m d w t xs tr cs rs fees names
        call log audit raw sessions fuel a approval req

theorem sound {files codes bundle table catalog messages}
    (code : CodeC10Custody.Captured files bundle table)
    (cert : NativeC10PrincipalPosition.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan audit raw sessions env
    seen coherent clear exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,a,v,cs,rs,log,call,approval,req,rows,shown,rec,paid,origins,issued,settled,proof,indices⟩ :=
    cert exactCatalog src valid initial prior aligned pass
  exact ⟨xs,a,v,cs,rs,log,call,approval,req,rows,shown,rec,paid,origins,issued,settled,proof,
    tied code seen coherent clear rec proof indices⟩

theorem published : Sound compiled registryCodes bundle targetCalls selectors signingBytes :=
  sound custodyEvents principalPositions

end SoraSwap.C10PrincipalChain

open Lean in
run_elab do
  for name in #[
      `SoraSwap.C10PrincipalChain.pairAt,
      `SoraSwap.C10PrincipalChain.atSite,
      `SoraSwap.C10PrincipalChain.advance,
      `SoraSwap.C10PrincipalChain.tied,
      `SoraSwap.C10PrincipalChain.signature,
      `SoraSwap.C10PrincipalChain.sound,
      `SoraSwap.C10PrincipalChain.published] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

