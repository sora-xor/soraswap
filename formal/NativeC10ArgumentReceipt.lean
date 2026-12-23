/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10JournalReceipt
import SoraSwap.CodeC10ArgumentCatalog
import SoraSwap.CodeC10ArgumentIsolation
import SoraSwap.CodeC10ArgumentOutput

/-! The entry state is computed from the authorized browser submission.
The input record comes from the signed executable matched to the guest
image. The same fields reissue the observed ordered principal effects. -/
namespace SoraSwap.NativeC10ArgumentReceipt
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
open CodeC10ArgumentSelection (start)
open CodeC10ArgumentPayment (Paid reissue)
open MultiSigner (events)
open SignerTimeline (Event)
open IdSyntax (Profile)

variable {n : Nat}

def verify (profile : Profile) (e : Seed) (files : List Loaded) (codes : List Nat) (table : CodeC10Dispatch.Table)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals)
    (ps : List Principal)
    (r : Run n Word) (xs : List (Input n)) (tr : View n) : Option CodeC10GuestCalls.Invocation := do
  let j ← start profile chain r.d.users e r.s r.xs
  guard (NativeC10JournalReceipt.check files codes table ctx hist states i enc chain m
    protect limit strict d w query fees s names lit j ps r xs tr)
  return j

def Issued (profile : Profile) (chain : UInt16) (e : Seed)
    (j : CodeC10GuestCalls.Invocation) (r : Run n Word) (tr : View n)
    (call : MultiSigner.Call n) (a : AssetPermit.Approval n) (req : CanonicalRequest.Accepted) :=
  (∃ delivery sig, Event.send a.ticket.key (.browser delivery) ∈ events r.xs ∧
    req.val = delivery.sent.req ∧ BrowserSubmission.Bound delivery sig ∧
    EdDelivery.Evidence (r.p.verification a.ticket.key)
      (DetachedSigning.Projection.digest r.p.blake delivery.sent.exchange.localPayload) sig ∧
    Paid profile chain e j r call a req delivery) ∧
  reissue profile chain j r a = some (CodeC10Exposure.ops r) ∧
  tr.host.rows.mapM (fun row => CodeC10HostQueue.project row.instruction) =
    reissue profile chain j r a

theorem projected {r : Run n Word} {xs : List (Input n)} {ps : List Principal}
    {s : State n} {query : Option Catalog} {fees : Pricing n} {call : MultiSigner.Call n}
    {tr : View n} (paid : Settled r xs ps s query fees call tr) :
    tr.host.rows.mapM (fun row => CodeC10HostQueue.project row.instruction) =
      some call.inv.ops := by
  obtain ⟨out,_,order,_,rows,_,ok⟩ := paid
  rw [← rows,CodeC10HostLimits.suffix,ok.retained,List.drop_left,← order]
  exact ok.effects

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {j : CodeC10GuestCalls.Invocation}
    {profile : Profile} {e : Seed} {children : List Tree} {ps : List Principal}
    {r : Run n Word} {xs : List (Input n)} {tr : View n},
    i.catalog = catalog → Closed files bundle table j children ps →
    Observed files bundle names lit r ps → xs.map Input.event = r.calls →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    verify profile e files codes table ctx hist states i enc chain m protect limit strict d w query fees s
      names lit ps r xs tr = some j →
    endpoint files codes ctx hist states i enc w = some (CodeC10Chain.qualified (j.image,j.root)) ∧
    Effects r xs ps s query fees ∧
    (∀ i ∈ xs, Live files i) ∧ (∀ e ∈ r.calls, Evidence files table e) ∧
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr (paths ps) names lit cs rs log call a req ∧
      Settled r xs ps s query fees call tr ∧ ProtectedOutput r j a.ticket.key ∧
      CodeC10ArgumentOutput.Guarded profile chain j r a.ticket ∧
      CodeC10ArgumentCatalog.Matches j.image j.root a.ticket.signature ∧
      Issued profile chain e j r tr call a req ∧
      ∃ os, reissue profile chain j r a = some os ∧
        NativeC10Settlement.Settlement m w v (MultiSigner.ledger r.s r.xs) os rs

theorem sound {files codes bundle table catalog messages}
    (schemas : CodeC10ArgumentCatalog.Verified files)
    (targets : CodeC10Chain.Verified files bundle table)
    (cert : NativeC10JournalReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    profile e children ps r xs tr exactCatalog closed obs order ready valid initial prior aligned pass
  obtain ⟨guest,built,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  simp only [guard] at guarded
  split at guarded
  case isFalse => cases guarded
  rename_i passCheck
  obtain ⟨root,eff,live,evidence,v,cs,rs,log,call,a,req,record,paid,safe⟩ :=
    cert exactCatalog closed obs order ready valid initial prior aligned passCheck
  obtain ⟨front,tail,delivery,sig,cut,member,_,sent,_,bound,_,_,signature,_⟩ :=
    record.signatures.release
  have hit : Event.send a.ticket.key (.browser delivery) ∈ events r.xs := by
    rw [cut]
    simp only [events,List.filterMap_append]
    exact List.mem_append_left _ member
  have one := record.receipt.browser
  have linked := CodeC10ArgumentPayment.paid record.checked.audit.source.abi
    record.piece.postedOnce (PostedHistory.lookup_iff.mp one.approved) one.identified hit sent built
  have equal := linked.instructions.trans (congrArg some one.operations.symm)
  exact ⟨root,eff,live,evidence,v,cs,rs,log,call,a,req,record,paid,safe,
    CodeC10ArgumentOutput.guarded record.piece.postedOnce one.identified linked safe.1,
    CodeC10ArgumentCatalog.allowed schemas targets closed linked (PostedHistory.lookup_iff.mp one.approved),
    ⟨⟨delivery,sig,hit,sent,bound,signature,linked⟩,equal,
      (projected paid).trans linked.instructions.symm⟩,
    CodeC10Exposure.ops r,equal,record.receipt.native.history.endState⟩

/-- Fix the payment history, receipt candidate and host observations.
The stale memory bytes allowed by the loader cannot influence admission,
return values, the service journal or the validity of the given tree. -/
theorem isolated
    {profile : Profile} {e : Seed} {chain : UInt16} {r : Run n Word} {mem : CodeC10Region.Memory}
    (safe : CodeC10ArgumentIsolation.Safe profile chain r.d.users e r.s r.xs mem)
    (files : List Loaded) (codes : List Nat) (table : CodeC10Dispatch.Table)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (ps : List Principal)
    (xs : List (Input n)) (tr : View n) :
    CodeC10ArgumentIsolation.Equivalent
      (verify profile e files codes table ctx hist states i enc chain m protect limit strict d w query
        fees s names lit ps r xs tr)
      (verify profile {e with mem := mem} files codes table ctx hist states i enc chain m protect
        limit strict d w query fees s names lit ps r xs tr) :=
  CodeC10ArgumentIsolation.isolated safe (fun name =>
    endpoint files codes ctx hist states i enc w == some name &&
    NativeC10Package.verify files codes table ctx hist states i enc chain m protect limit strict d w
      query fees s names lit (paths ps) r xs tr)

end SoraSwap.NativeC10ArgumentReceipt
