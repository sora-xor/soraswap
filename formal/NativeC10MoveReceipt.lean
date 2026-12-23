/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10ReceiptOutput
import SoraSwap.CodeC10MoveEvidence

/-!
Attach the helper and optional state opening to each approved row
of a single browser invocation. Index into both host and native traces,
including when two payments in the same invocation are identical.
-/
namespace SoraSwap.NativeC10MoveReceipt
open CodeC10ChildTree (Choice Env)
open CodeC10ChildLaunch (Registry)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Run Literals)
open CodeC10HostFrame (Word)
open SigningFiles (Bytes)
open NativeC10Package (Record)
open NativeC10JournalReceipt (Settled paths)
open CodeC10ArgumentBrowser (Seed)
open IdSyntax (Profile)

variable {n : Nat}

open NativeC10ChildReceipt (Transcript Source)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace)


open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceDebit (Reading)
open CodeC10PriceSchedule (production)

open CodeC10ChildJournal (Observation)

open NativeC10HostReceipt (fromRows)
open NativeC10ReceiptOutput (Plan Released publish recorded)
open CodeC10MoveJournal (Replay Image key)
open CodeC10MoveEvidence (Opened)
open CodeC10Events (Event service)
open MultiSigner (Row journal ledger)
open AssetPermit (Approval)
open CanonicalRequest (Accepted)
open SourceAudit (fromModel)

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
    {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n Word}
    {i : Invocation} {enc : Encoding} {chain : UInt16} {m : Layout n} {d : Domains}
    {w : Store} {read : NativeC10Live.Observe} {call : MultiSigner.Call n}
    {a : Approval n} {req : Accepted}

def Attached (files : List Loaded) (r : Run n Word) (call : MultiSigner.Call n)
    (a : Approval n) (req : Accepted) (before : List (Row n)) (row : Row n)
    (after : List (Row n)) (event : Event Word String) :=
  let env := fromModel r.d r.m r.ticks
  ∃ l rest u v site b,
    WriterReceipt.Receipt r.d r.s r.xs before row after l call rest (before.map Row.op)
      (after.map Row.op) u v (ledger r.s r.xs) a req ∧
    (r.m.word a.ticket)[before.length]? = some site ∧
    AssetBinding.bind AssetBindings.all site = some b ∧
    CodeC10Receipt.Witness env a.ticket before.length event.card site b row.op ∧
    CodePublicFrame.Matches r.d.resolve row.op (service event) ∧
    (CodeC10Helper.helper event.card = true →
      ∃ k, CodeC10MoveJournal.row event.card = key k ∧ Image event.image k ∧
        Replay files env a.ticket before.length b row.op call.inv.auth u v k ∧
        Opened files env a.ticket before.length b row.op call.inv.auth u v event.card.name k)

theorem attached (coverage : CodeC10Coverage.Verified files bundle table)
    (images : CodeC10Moves.Bundle files)
    (audit : CodeC10Exposure.Checked files bundle names lit r)
    (browser : NativeC10Single.Single i read enc chain m d w r call a req)
    {before after : List (Row n)} {row : Row n} {event : Event Word String}
    (cut : journal r.s r.xs = before ++ row :: after)
    (hit : r.calls[before.length]? = some event) :
    Attached files r call a req before row after event := by
  rw [← audit.entries] at coverage
  have valid := audit.valid event (List.mem_of_getElem? hit)
  have host := audit.capture.host _ _ _ _ cut hit
  obtain ⟨l,other,rest,left,right,u,v,final,g,req',rc,early,site,late,b,split,index,_,bound,
    _,_,card,mem,_,_,_,proof⟩ := CodeC10Receipt.locate coverage audit.functions audit.audit cut
  have count : NativeC10Single.count r.xs = 1 := by rw [NativeC10Single.count,browser.one]; rfl
  obtain ⟨who,approval,request,last,prior,later⟩ := NativeC10Single.fixed count browser.identified browser.one
    browser.items (PostedHistory.lookup_iff.mp browser.approved) cut rc
  subst other g req' final left right
  have found : (r.m.word a.ticket)[before.length]? = some site := by
    simp only [List.length_map] at index
    simp [split,← index]
  have live := (List.getElem?_eq_some_iff.mp found).choose
  have measured := host l call rest _ _ _ _ _ a req rc site b
    (by simpa only [List.length_map] using found) bound
  obtain ⟨name,ordinal,meaning⟩ := measured
  have eq : event.card = card := CodeC10Catalog.key (CodeC10Entry.member.mp valid.record).1 mem
    (Prod.ext (name.trans proof.function.symm) (ordinal.trans proof.ordinal.symm))
  rw [List.length_map] at meaning
  rw [List.length_map,← eq] at proof
  have pos : CodeC10Recording.Position (fromModel r.d r.m r.ticks) row event :=
    ⟨a.ticket,req,before.length,site,b,rc.identified,rc.request,rc.name,live,
      found,bound,proof,meaning⟩
  refine ⟨l,rest,u,v,site,b,rc,found,bound,proof,CodeC10Recording.matched coverage valid pos,?_⟩
  intro helper
  obtain ⟨k,atSite,image,replay⟩ := CodeC10MoveJournal.replay images valid proof live rc.step helper
  have writer : event.card.name = k.name := congrArg Prod.fst atSite
  refine ⟨k,atSite,image,replay,?_⟩
  rw [writer]
  exact CodeC10MoveEvidence.opened images replay rc.step

open CodeC10HostQueue (Effect project)
def Command (m : Layout n) (d : Domains) (o : Ledger.Op n) (e : Effect n)
    (c : NativeProgram.Call) : Prop :=
  let actor := NativeC10Routing.actor e
  match o.action with
  | .registerOnce => ∃ home dom, e.instruction = .register o.asset home ∧
      d home = some dom ∧ c = .register actor (NativeC10Routing.registration (m.id o.asset) dom) none
  | .mint dst q => e.instruction = .mint o.asset dst q ∧ c = .mint actor (NativeC10Host.key m o.asset dst) q
  | .burn src q => e.instruction = .burn o.asset src q ∧ c = .burn actor (NativeC10Host.key m o.asset src) q
  | .transfer src dst q => e.instruction = .move o.asset src dst q .global ∧
      c = .transfer actor (NativeC10Host.key m o.asset src) (m.key o.asset dst).account q

theorem routed {o : Ledger.Op n} {e : Effect n} {c : NativeProgram.Call}
    (op : project e.instruction = some o) (ran : NativeC10Routing.dispatch m d e = some c) :
    Command m d o e c := by
  cases ins : e.instruction <;> simp [project,ins] at op
  case register a home =>
    subst o
    simp [NativeC10Routing.dispatch,ins] at ran
    obtain ⟨a₁,a₂,found,rfl⟩ := ran
    exact ⟨home,(a₁,a₂),ins,found,rfl⟩
  case move a src dst q scope =>
    cases scope <;> simp at op
    subst o
    simp [NativeC10Routing.dispatch,ins] at ran
    exact ⟨ins,ran.symm⟩
  all_goals
    subst o
    simp [NativeC10Routing.dispatch,ins] at ran
    exact ⟨ins,ran.symm⟩

def Positions (files : List Loaded) (i : Invocation) (read : NativeC10Live.Observe)
    (enc : Encoding) (chain : UInt16) (m : Layout n) (d : Domains) (w : Store) (r : Run n Word)
    (tr : View n) (cs : List NativeProgram.Call) (rs : List NativeDirect.Row)
    (call : MultiSigner.Call n) (a : Approval n) (req : Accepted) :=
  ∀ before row after, journal r.s r.xs = before ++ row :: after →
    ∃ event e pre c native x y,
      r.calls[before.length]? = some event ∧
      tr.host.rows[before.length]? = some e ∧
      cs[before.length]? = some c ∧ rs[before.length]? = some native ∧
      NativeC10Journal.Position i read enc chain m d w r before row after event e pre c native x y ∧
      Command m d row.op e c ∧ Attached files r call a req before row after event

theorem positions {codes messages ctx hist states protect limit strict v xs tr captures cs rs log}
    (coverage : CodeC10Coverage.Verified files bundle table)
    (images : CodeC10Moves.Bundle files)
    (rec : Record files codes bundle table messages ctx hist states i enc chain m protect limit strict
      d w v r xs tr captures names lit cs rs log call a req) :
    Positions files i (NativeC10Registry.observe files codes
      (NativeC10Payment.configured files codes ctx enc hist) enc states)
      enc chain m d w r tr cs rs call a req := by
  intro before row after cut
  obtain ⟨event,e,left,right,pre,c,post,early,native,late,x,y,hit,_,rows,nrows,calls,
    tagged,ntags,pos⟩ := rec.receipt.native.atRow _ _ _ cut
  refine ⟨event,e,pre,c,native,x,y,hit,?_,?_,?_,pos,routed pos.operation.1 pos.dispatched,
    attached coverage images rec.checked rec.receipt.browser cut hit⟩
  · simp [rows,← nrows]
  · simp [calls,← pos.order]
  · simp [tagged,← ntags]

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {raw : Bytes},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw →
    ∃ xs a v cs rs log call approval req,
      fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      NativeC10Privacy.observe m d w query (production fees) s xs = some tr ∧
      tr.outcome = some ⟨none,log⟩ ∧
      Record files codes bundle table messages ctx hist states i enc chain
        m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
        names lit cs rs log call approval req ∧
      Settled (t.record xs) xs a.1.1.2.principals s query (production fees) call tr ∧
      NativeC10HostReceipt.Origins files codes ctx hist states i enc w tr xs ∧
      Released profile chain a.1.1 (t.record xs) tr plan approval.ticket raw ∧
      Positions files i (NativeC10Registry.observe files codes
        (NativeC10Payment.configured files codes ctx enc hist) enc states)
        enc chain m d w (t.record xs) tr cs rs call approval req

theorem sound {files codes bundle table catalog messages}
    (coverage : CodeC10Coverage.Verified files bundle table)
    (images : CodeC10Moves.Bundle files)
    (cert : NativeC10ReceiptOutput.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,a,v,cs,rs,log,call,approval,req,rows,actual,visible,rec,settled,origins,output⟩ :=
    cert exactCatalog src valid initial prior aligned pass
  exact ⟨xs,a,v,cs,rs,log,call,approval,req,rows,actual,visible,rec,settled,origins,output,
    positions coverage images rec⟩

end SoraSwap.NativeC10MoveReceipt
