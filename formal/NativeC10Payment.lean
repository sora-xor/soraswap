/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Delegated

/-!
Optional receipt for contract-mediated debits. A signed call may fund a
contract operation from its own caller, while all other guarded accounts
retain direct protection. Use both publication signature predicates.
-/
namespace SoraSwap.NativeC10Payment
open NativeC10Controller (History policy)
open NativeC10EdPublisher (both)
open NativeC10Consent (Users Limits guarded others cap payers Safe)
open NativeC10Publisher (trust)
open NativeC10Provenance (Seal Journal)
open NativeC10Registered (OnNetwork)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture observe)
open NativeC10Admission (launch)
open NativeC10Invocation (Joined)
open NativeC10Deployment (Certified)
open NativeC10Route (Site Reached)
open NativeC10Single (Single count)
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeC10Gate (project Evidence)
open NativeC10Verification (Public publicInput)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store Call)
open NativeDirect (Row)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (prepared)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)

variable {n : Nat}

open SigningFiles (Bytes)
open CanonicalRequest (Accepted)

variable {i : Invocation} {ctx : Context} {states : Capture} {codes : List Nat} {enc : Encoding}
  {chain : UInt16} {m : Layout n} {d : Domains} {w v : Store} {tr : View n}
  {limit : AssetKey → Nat} {protect : AccountId → Bool} {cs : List Call} {rs : List Row}
  {log : List LedgerEvent} {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
  {r : Run n Word} {xs : List (Input n)} {s : State n} {fees : Pricing n} {query : Option Catalog}
  {captures : List (List Site)}

variable {hist : History} {strict : Bool} {tables : List CodeC10Selectors.Table}
  {messages : List Bytes} {call : MultiSigner.Call n} {a : AssetPermit.Approval n} {req : Accepted}

def configured (files : List Loaded) (codes : List Nat) (ctx : Context) (enc : Encoding)
    (hist : History) :=
  NativeC10ControllerPrivacy.context files codes ctx enc (both hist)

def verify (files : List Loaded) (codes : List Nat) (table : CodeC10Dispatch.Table)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool) (d : Domains)
    (w : Store) (network : Bytes) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals)
    (attempts : Nat) (captures : List (List Site)) (p : Public n) (data : Evidence) (tr : View n) :=
  NativeC10Registered.verify files codes table (configured files codes ctx enc hist) states i enc m
    (others protect i.caller) (cap protect limit i.caller) d w network query fees s names lit
    attempts captures p data tr &&
  payers m protect i.caller p.journal &&
  NativeC10GrantCheck.check strict i.caller m d w tr.host.rows

structure Receipt (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (ctx : Context) (hist : History) (states : Capture)
    (i : Invocation) (enc : Encoding) (chain : UInt16) (m : Layout n) (protect : Users)
    (limit : Limits) (strict : Bool) (d : Domains) (w v : Store) (r : Run n Word)
    (xs : List (Input n)) (tr : View n) (captures : List (List Site))
    (cs : List Call) (rs : List Row) (log : List LedgerEvent) (call : MultiSigner.Call n)
    (a : AssetPermit.Approval n) (req : Accepted) : Prop where
  publication : ctx.publication = trust files codes (policy enc (both hist))
  native : Certified files bundle i (observe files codes ctx enc states)
    m (others protect i.caller) (cap protect limit i.caller) d w v enc chain r xs tr cs rs log
  browser : Single i (observe files codes ctx enc states) enc chain m d w r call a req
  routes : Joined files bundle table i (observe files codes ctx enc states) m d w enc chain r captures
  all : Journal (policy enc (both hist)) files codes ctx states i enc chain m d w r tr
  root : ∃ j file record, Seal (policy enc (both hist)) files ctx (states 0 w) i.root j file record
  admission : ∀ e ∈ tr.host.rows, launch files codes ctx enc i (states 0 w) e.origin = true
  network : OnNetwork ctx i tr r req
  safe : Safe m protect i.caller w v (ops r) rs log
  grants : NativeC10GrantCheck.Positions strict i.caller m d w tr.host.rows cs rs
  privateKey : ∀ j, SignerTimeline.Event.exposeKey a.ticket.key ∉ (MultiSigner.events r.xs).take j
  released : ∃ front rest, r.xs = front ++ .invoke call :: rest ∧
    WriterBody.Released r.d.users front a.ticket.key req (WriterBody.input a.ticket)
  atomic : ∀ storage result, NativeC10Hook.Atomic i (observe files codes ctx enc states) states
    storage m d w result tr.host.rows v log

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (archive : NativeC10Archive.Verified files codes tables messages)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (start : w.consistent) (prior : Matches m r.s w.numeric.ledger)
    (aligned : NativePolicy.Aligned m r.s w)
    (seen : ∀ hs ∈ captures, ∀ h ∈ hs, Reached files h)
    (pass : verify files codes table ctx hist states i enc m protect limit strict d w r.d.network query fees s names lit
      (count r.xs) captures (publicInput r xs) (project enc chain r) tr = true) :
    ∃ v cs rs log call a req, Receipt files codes bundle table (configured files codes ctx enc hist)
      hist states i enc chain m protect limit strict d w v r xs tr captures cs rs log call a req := by
  simp only [verify,Bool.and_eq_true] at pass
  obtain ⟨⟨base,pay⟩,go⟩ := pass
  have initial := base
  simp only [NativeC10Registered.verify,Bool.and_eq_true,List.all_eq_true] at initial
  obtain ⟨v,cs,rs,log,call,approval,req,front,rest,cert,one,routes,all,root,atomic,net,cut,sent,guard,_⟩ :=
    NativeC10Provenance.accepted (pol := policy enc (both hist)) ok archive.registry rfl
      selectors h events ready valid start prior aligned seen base
  exact ⟨v,cs,rs,log,call,approval,req,rfl,cert,one,routes,all,root,initial.1.2,net,
    NativeC10Consent.safe cert.history.endState cert.recorded cert.protectedKeys pay,
    NativeC10GrantCheck.positions cert.history.all go,guard,⟨front,rest,cut,sent⟩,atomic⟩

open NativeC10EdPublisher (Confirmed)
open NativeC10Manifest (Manifest)

variable {k : AssetKey} {pre post : List LedgerEvent} {u : Iroha.Ledger} {e : LedgerEvent}

def Accounted (files : List Loaded) (codes : List Nat) (messages : List Bytes)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (strict : Bool) (d : Domains) (w : Store)
    (r : Run n Word) (tr : View n) (cs : List Call) (rs : List Row)
    (call : MultiSigner.Call n) (a : AssetPermit.Approval n) (req : Accepted)
    (k : AssetKey) (pre : List LedgerEvent) (u : Iroha.Ledger) (e : LedgerEvent) : Prop :=
  ∃ left item right event eff c native x y parents leaf,
    NativeC10Approval.Payment i enc chain m w r call a req rs k pre u e left item right ∧
    NativeC10Delegated.Writer files codes messages (both hist) ctx states i enc chain m d w r tr cs rs
      left item right event eff c native x y parents leaf ∧
    NativeC10Delegated.Enforced strict i.caller k e x c native ∧
    NativeC10Archive.SignedAt hist files codes messages enc ctx (states 0 w)
      (states left.length x) (states (left.length+1) y) leaf event.image ∧
    ∃ (index : Nat) (space : UInt64) (message : Bytes) (first before after : Manifest),
      files[index]? = some event.image ∧ codes[index]? = some leaf.code ∧
      messages[index]? = some message ∧
      Seal (policy enc hist) files ctx (states 0 w) leaf space event.image first ∧
      Seal (policy enc hist) files ctx (states left.length x) leaf space event.image before ∧
      Seal (policy enc hist) files ctx (states (left.length+1) y) leaf space event.image after ∧
      Confirmed hist ⟨space,leaf.code⟩ first message ∧ Confirmed hist ⟨space,leaf.code⟩ before message ∧
      Confirmed hist ⟨space,leaf.code⟩ after message

theorem Receipt.atDebit
    (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect limit strict d w v
      r xs tr captures cs rs log call a req)
    (ok : CodeC10Coverage.Verified files bundle table)
    (archive : NativeC10Archive.Verified files codes tables messages)
    (h : Checked files bundle names lit r)
    (guard : guarded protect i.caller k.account = true)
    (cut : log = pre ++ e :: post) (prior : Iroha.replay pre w.numeric.ledger = .ok u)
    (charged : 0 < Native.debit u k e) :
    Accounted files codes messages ctx hist states i enc chain m strict d w r tr cs rs call a req
      k pre u e := by
  obtain ⟨left,item,right,paid⟩ := NativeC10Approval.payment h receipt.browser receipt.safe
    receipt.native.history.endState receipt.native.recorded guard cut prior charged
  obtain ⟨ev,eff,c,native,x,y,parents,leaf,link,permit⟩ := NativeC10Delegated.writer archive ok
    receipt.publication receipt.native receipt.admission receipt.grants paid.atEvent.journal
  have grant := NativeC10Delegated.enforced link permit paid.key paid.atEvent.positive paid.payer
  rw [paid.atEvent.event] at grant
  exact ⟨left,item,right,ev,eff,c,native,x,y,parents,leaf,paid,link,grant,
    NativeC10EdPublisher.signedAt link.published⟩

end SoraSwap.NativeC10Payment
