/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10MoveReceipt
import SoraSwap.CodeC10HubReceipt

/-! Release a native n3x response only after checking the C10 return
table, both commitments, signed quote and every recorded operation.
Include all signed fields even when the requested selection is empty. -/
namespace SoraSwap.NativeC10Hub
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
open NativeC10ReceiptOutput (Plan Released render recorded)
open NativeC10MoveReceipt (Positions)
open NativeC10PriceReceipt (Priced)
open CodeC10HubTransition (Roots Evidence Trusted roots)
open CodeC10HubReceipt (confirm Attached)
open CodeC10HubBook (Access)
open CodeC10IntervalOutput (signed)

def extend (plan : Plan n) (ticket : AssetIntent.Ticket) :=
  {plan with keys := plan.keys ++ ticket.signature.keys}

def protectAll (plan : Plan n) (r : Run n Word) :=
  match signed r with
  | some (ticket,_) => extend plan ticket
  | none => plan

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}
variable {root : Roots} {ps : Evidence} {access : Access n} {src : CodeC10ReturnAccess.Source}

def release (root : Roots) (ps : Evidence) (access : Access n) (src : CodeC10ReturnAccess.Source)
    (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) : Option Bytes :=
  (fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr).bind
    (fun result => (render profile chain fuel t tr
      (protectAll plan (t.record result.1)) result).filter
      (confirm ⟨profile,chain⟩ src result.2.1.1.1 (t.record result.1) root ps access plan.forms))

variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}
variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}
variable {es : List Observation} {a : Priced} {plan : Plan n} {raw : Bytes}

theorem accepted :
    release root ps access src profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw ↔
    ∃ xs a, fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      render profile chain fuel t tr (protectAll plan (t.record xs)) (xs,a) = some raw ∧
      confirm ⟨profile,chain⟩ src a.1.1.1 (t.record xs) root ps access plan.forms raw = true := by
  simp only [release,Option.bind_eq_some_iff,Prod.exists,Option.filter_eq_some_iff]

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {raw : Bytes}
    {db after : StatePoint.Store} {ps : Evidence} {access : Access n} {source : CodeC10ReturnAccess.Source},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    Trusted db after ps →
    release (roots db after) ps access source profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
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
      Released profile chain a.1.1 (t.record xs) tr (extend plan approval.ticket) approval.ticket raw ∧
      Positions files i (NativeC10Registry.observe files codes
        (NativeC10Payment.configured files codes ctx enc hist) enc states)
        enc chain m d w (t.record xs) tr cs rs call approval req ∧
      ∃ q x, Attached ⟨profile,chain⟩ source a.1.1.1 (t.record xs)
        db after ps access plan.forms approval.ticket call.inv.auth raw q x

set_option maxHeartbeats 1600000 in
theorem sound {files codes bundle table catalog messages}
    (cert : NativeC10MoveReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan raw db after ps access source env
    exactCatalog src valid initial prior aligned trust pass
  obtain ⟨xs,a,rows,rendered,acceptedPacket⟩ := accepted.mp pass
  have released := NativeC10ReceiptOutput.accepted.mpr ⟨xs,a,rows,rendered⟩
  obtain ⟨ys,b,v,cs,rs,log,call,approval,req,rows',actual,visible,rec,settled,origins,
    output,positions⟩ := cert exactCatalog src valid initial prior aligned released
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rows.symm.trans rows'))
  obtain ⟨_,_,_,_,_,_,stream⟩ := output.stream
  obtain ⟨_,loaded,typed,_⟩ := stream.arguments
  have posted := CodeC10IntervalOutput.restored loaded typed
  rw [protectAll,posted] at output
  have paid := rec.receipt.browser.executed
  rw [← rec.receipt.browser.operations] at paid
  exact ⟨xs,a,v,cs,rs,log,call,approval,req,rows,actual,visible,rec,settled,origins,output,positions,
    CodeC10HubReceipt.attached trust posted rec.receipt.browser.one paid acceptedPacket⟩

end SoraSwap.NativeC10Hub
