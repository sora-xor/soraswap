/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10DeliveryReceipt
import SoraSwap.CodeC10RollbackTree
import SoraSwap.CodeC10RollbackHandoff

/-! Derive nested queue finalization from the same payment, child
choices, result checks and actual host record as the ledger. -/
namespace SoraSwap.NativeC10RollbackReceipt
open CodeC10ChildTree (Choice Env Output Complete)
open CodeC10ChildLaunch (Registry)
open NativeC10ArgumentReceipt (Issued)
open CodeC10GuestTree (Tree Principal Closed)
open CodeC10GuestJournal (Effects)
open NativeC10GuestReceipt (Live)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Route (Site Reached)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (prepared)
open CodeC10Exposure (Run Checked Literals)
open CodeC10HostFrame (Word)
open SigningFiles (Bytes)
open CodeC10ByteAudit (Evidence)
open NativeC10Package (Record)
open NativeC10JournalReceipt (Settled ProtectedOutput Observed endpoint paths)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentPayment (Paid reissue)
open MultiSigner (events)
open SignerTimeline (Event)
open IdSyntax (Profile)

variable {n : Nat}

open NativeC10ChildReceipt (Pair Transcript Source Equivalent observation)
open CodeC10DeliveryTree (Hint Delivered)
open CodeC10ChildIsolation (Parallel)
open NativeC10DeliveryReceipt (verify mirrored)
open CodeC10RollbackTree (Certified plan replay)
open CodeC10GuestQueue (settings)
open CodeC10GuestJournal (windows)
open CodeC10HostLimits (suffix)
open CodeC10HostFrame (Request)
open CodeC10GuestLedger (settle)

variable {profile : Profile} {fuel : Nat} {hints : List Hint}

def Retained (fuel : Nat) (j : CodeC10GuestCalls.Invocation) (children : List Tree)
    (ps : List Principal) (r : Run n Word) (xs : List (Input n)) (s : State n)
    (query : Option Catalog) (fees : Pricing n) (call : MultiSigner.Call n) (tr : View n) :=
  Certified fuel j children ps ∧
  ∃ receipt,
    settle query fees call.inv.auth s r.s (windows ps) (xs.map settings) = some receipt ∧
    replay query fees s fuel j children (xs.map settings) = some (receipt.queued,tr.host.gas) ∧
    receipt.queued.queued.items = s.queued.items ++ CodeC10HostBatch.effects xs (CodeC10Exposure.ops r) ∧
    suffix s receipt.queued = tr.host.rows ∧ receipt.requests.map Request.op = call.inv.ops ∧
    receipt.ledger = MultiSigner.ledger r.s r.xs ∧
    CodeC10GuestLedger.Sound s r.s fees (windows ps) (xs.map settings) receipt

theorem retained {j : CodeC10GuestCalls.Invocation} {children : List Tree} {ps : List Principal}
    {r : Run n Word} {xs : List (Input n)} {s : State n} {query : Option Catalog} {fees : Pricing n}
    {call : MultiSigner.Call n} {tr : View n}
    (ok : Certified fuel j children ps) (valid : Valid change s.queued)
    (effects : Effects r xs ps s query fees) (paid : Settled r xs ps s query fees call tr) :
    Retained fuel j children ps r xs s query fees call tr := by
  obtain ⟨receipt,paid,ops,ledger,rows,gas,good⟩ := paid
  have ran := (CodeC10GuestLedger.accepted.mp paid).2.2.1
  refine ⟨ok,receipt,paid,?_,(effects.applied _ _ ran).2.1,rows,ops,ledger,good⟩
  rw [CodeC10RollbackTree.exact ok valid,ran,gas]

def Original (profile : Profile) (chain : UInt16) (e : Seed)
    (j : CodeC10GuestCalls.Invocation) (r : Run n Word) (call : MultiSigner.Call n)
    (a : AssetPermit.Approval n) (req : CanonicalRequest.Accepted) :=
  ∃ delivery sig, Event.send a.ticket.key (.browser delivery) ∈ events r.xs ∧
    req.val = delivery.sent.req ∧ BrowserSubmission.Bound delivery sig ∧
    EdDelivery.Evidence (r.p.verification a.ticket.key)
      (DetachedSigning.Projection.digest r.p.blake delivery.sent.exchange.localPayload) sig ∧
    Paid profile chain e j r call a req delivery ∧ CodeC10RollbackPayload.Bound e a.ticket delivery ∧
    CodeC10RollbackHandoff.Handoff e a.ticket delivery

theorem original {e : Seed} {j : CodeC10GuestCalls.Invocation} {r : Run n Word} {tr : View n}
    {call : MultiSigner.Call n} {a : AssetPermit.Approval n} {req : CanonicalRequest.Accepted}
    {chain : UInt16} (ok : Issued profile chain e j r tr call a req) :
    Original profile chain e j r call a req := by
  obtain ⟨delivery,sig,hit,sent,wire,proof,paid⟩ := ok.1
  exact ⟨delivery,sig,hit,sent,wire,proof,paid,CodeC10RollbackPayload.bound paid,
    CodeC10RollbackHandoff.handoff wire (CodeC10RollbackPayload.bound paid)⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {j : CodeC10GuestCalls.Invocation}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {out : Output},
    let env : Env := ⟨files,bundle,table,resolve⟩
    let r := t.record xs
    let ps := out.principals
    i.catalog = catalog → Source bundle names lit r →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    verify profile fuel hints (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr) = some (j,out) →
    Delivered profile env j out.children hints ∧
    Complete env j choices out ∧
    Closed files bundle table j out.children ps ∧
    CodeC10GuestQueue.Aligned CodeC10GuestJournal.Corresponds ps r.calls ∧
    endpoint files codes ctx hist states i enc w = some (CodeC10Chain.qualified (j.image,j.root)) ∧
    Effects r xs ps s query fees ∧
    (∀ i ∈ xs, Live files i) ∧ (∀ e ∈ r.calls, Evidence files table e) ∧
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr (paths ps) names lit cs rs log call a req ∧
      Retained fuel j out.children ps r xs s query fees call tr ∧
      Settled r xs ps s query fees call tr ∧ ProtectedOutput r j a.ticket.key ∧
      CodeC10ArgumentOutput.Guarded profile chain j r a.ticket ∧
      CodeC10DeliveryOutput.Guarded profile chain j r a.ticket out.children ∧
      CodeC10ArgumentCatalog.Matches j.image j.root a.ticket.signature ∧
      Original profile chain e j r call a req ∧
      Issued profile chain e j r tr call a req ∧
      ∃ os, reissue profile chain j r a = some os ∧
        NativeC10Settlement.Settlement m w v (MultiSigner.ledger r.s r.xs) os rs

theorem sound {files codes bundle table catalog messages}
    (verified : CodeC10RollbackCatalog.Verified files bundle)
    (audit : CodeC10ByteAudit.Checked files bundle table)
    (cert : NativeC10DeliveryReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    profile e resolve fuel choices hints t xs tr out env r ps exactCatalog source ready valid
    initial prior aligned pass
  have base := cert exactCatalog source ready valid initial prior aligned pass
  obtain ⟨delivery,tree,closed,order,root,effects,live,history,v,cs,rs,log,call,a,req,record,
    settled,rootOutput,argsOutput,childOutput,signature,issued,rest⟩ := base
  have started := (NativeC10DeliveryReceipt.accepted pass).1
  simp only [NativeC10ChildReceipt.verify,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
    Prod.mk.injEq] at started
  obtain ⟨_,_,_,ran,_,_,_,_,rfl,rfl⟩ := started
  have ok := CodeC10RollbackTree.certified verified audit closed ran
  exact ⟨delivery,tree,closed,order,root,effects,live,history,v,cs,rs,log,call,a,req,record,
    retained ok valid effects settled,settled,rootOutput,argsOutput,childOutput,signature,
    original issued,issued,rest⟩

def observe (fuel : Nat) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (xs : List (Input n)) (a : Pair) :=
  (observation a,plan fuel a.1 a.2.children,
    replay query fees s fuel a.1 a.2.children (xs.map settings))

variable {e : Seed} {env : Env} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {mem : CodeC10Region.Memory}

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    (verify profile fuel hints (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr)).map (observe fuel query fees s xs) =
    (verify profile fuel hints (NativeC10ChildReceipt.verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others t xs tr)).map (observe fuel query fees s xs) := by
  refine CodeC10GuestPrivacy.project (mirrored (NativeC10ChildReceipt.mirrored safe parallel))
    (mirrored (NativeC10ChildReceipt.mirrored safe.symm parallel.symm)) ?_
  intro a b equivalent
  obtain ⟨done,calls⟩ := CodeC10GuestIsolation.outputs equivalent.1
  obtain ⟨program,result⟩ := CodeC10RollbackTree.isolated (fuel := fuel) equivalent.1 equivalent.2.2
  exact Prod.ext (Prod.ext done (Prod.ext calls equivalent.2.1))
    (Prod.ext program (result query fees s _))

end SoraSwap.NativeC10RollbackReceipt
