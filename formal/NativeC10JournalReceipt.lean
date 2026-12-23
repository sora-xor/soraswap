/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10GuestReceipt
import SoraSwap.CodeC10GuestLedger
import SoraSwap.CodeC10GuestSequence

/-! Construct every nested path from the same complete execution tree
as the live service windows. Compare the outer guest to the deployed
root at the start of the payment before checking the native receipt. -/
namespace SoraSwap.NativeC10JournalReceipt
open CodeC10GuestTree (Tree Principal Closed)
open CodeC10GuestQueue (Aligned)
open CodeC10GuestJournal (Corresponds Effects)
open NativeC10GuestReceipt (Dispatch Live)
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
open CodeC10Events (Event service)
open CodeC10ByteTrace (Trail state previous)
open CodeC10ByteAudit (Evidence)
open NativeC10Package (Record verify)

variable {n : Nat} {codes : List Nat} {files : List Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {catalog : List CodeC10Selectors.Row}
  {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n Word}

def site (p : CodeC10GuestCalls.Site) : Site :=
  ⟨p.image.file.owner,p.root.method,p.pc⟩

def paths (ps : List Principal) : List (List Site) := ps.map fun p => p.callers.map site

variable {j : CodeC10GuestCalls.Invocation} {children : List Tree} {ps : List Principal}

theorem dispatches (closed : Closed files bundle table j children ps) :
    ∀ hs ∈ paths ps, ∀ h ∈ hs, Dispatch files h := by
  intro hs mem h called
  obtain ⟨p,found,rfl⟩ := List.mem_map.mp mem
  obtain ⟨q,used,rfl⟩ := List.mem_map.mp called
  obtain ⟨file,entry,⟨s,hit,pc,_⟩,id⟩ := (CodeC10GuestTree.reached closed found).1 q used
  rw [id] at hit
  exact ⟨q.image,file,q.root,entry,s,rfl,rfl,by rw [site,CodeC10GuestCalls.Site.pc,pc],hit⟩

structure Observed (files : List Loaded) (bundle : List AssetAccess.Entry)
    (names : CodePublicFrame.Names n) (lit : Literals) (r : Run n Word) (ps : List Principal) :
    Prop where
  entries : r.m.entries = bundle
  functions : r.m.functions = AssetBindings.all
  audit : SourceAudit.Reviewed r.d r.m r.ticks r.s r.xs
  order : Aligned Corresponds ps r.calls
  capture : CodeC10Capture.Capture r.d r.m r.ticks r.s r.xs r.calls
  normal : CodePublicLog.Normal names r.d.resolve (CodeC10Exposure.ops r) (r.calls.map service)
  fixed : ∀ e ∈ r.calls, CodeC10Exposure.Fixed lit e

theorem observed {xs : List (Input n)} (closed : Closed files bundle table j children ps)
    (seen : Observed files bundle names lit r ps) (order : xs.map Input.event = r.calls) :
    NativeC10GuestReceipt.Observed files bundle names lit r := by
  refine ⟨seen.entries,seen.functions,seen.audit,?_,seen.capture,seen.normal,seen.fixed⟩
  intro e mem
  rw [← order] at mem
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
  exact CodeC10GuestJournal.every
    (CodeC10GuestJournal.recorded closed (by rw [order]; exact seen.order)) h

def endpoint (files : List Loaded) (codes : List Nat) (ctx : Context) (hist : History)
    (states : Capture) (i : Invocation) (enc : Encoding) (w : Store) :=
  NativeC10Selection.endpoint (NativeC10Registry.observe files codes
    (NativeC10Payment.configured files codes ctx enc hist) enc states 0 w) i.root

def check (files : List Loaded) (codes : List Nat) (table : CodeC10Dispatch.Table)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals)
    (j : CodeC10GuestCalls.Invocation) (ps : List Principal)
    (r : Run n Word) (xs : List (Input n)) (tr : View n) :=
  endpoint files codes ctx hist states i enc w == some j.source.name &&
  verify files codes table ctx hist states i enc chain m protect limit strict d w query fees s
    names lit (paths ps) r xs tr

open CodeC10GuestLedger (settle)
open CodeC10GuestJournal (windows)
open CodeC10GuestQueue (settings)
open CodeC10Exposure (ops)
open CodeC10HostLimits (suffix)
open CodeC10HostFrame (Request)

/-- The approved browser call supplies the admission function and operation
order. The actual host receipt supplies the retained suffix and gas quotes. -/
def Settled (r : Run n Word) (xs : List (Input n)) (ps : List Principal)
    (s : State n) (query : Option Catalog) (fees : Pricing n)
    (call : MultiSigner.Call n) (tr : View n) :=
  ∃ out, settle query fees call.inv.auth s r.s (windows ps) (xs.map settings) = some out ∧
    out.requests.map Request.op = call.inv.ops ∧
    out.ledger = MultiSigner.ledger r.s r.xs ∧
    suffix s out.queued = tr.host.rows ∧ out.charges = tr.host.gas ∧
    CodeC10GuestLedger.Sound s r.s fees (windows ps) (xs.map settings) out

theorem settled {xs : List (Input n)} {m : Layout n} {d : Domains} {w : Store}
    {s : State n} {query : Option Catalog} {fees : Pricing n}
    {call : MultiSigner.Call n} {tr : View n}
    (valid : Valid change s.queued) (eff : Effects r xs ps s query fees)
    (eq : ops r = call.inv.ops)
    (paid : Ledger.run call.inv.auth r.s call.inv.ops = some (MultiSigner.ledger r.s r.xs))
    (seen : NativeC10Privacy.observe m d w query fees s xs = some tr) :
    Settled r xs ps s query fees call tr := by
  simp only [NativeC10Privacy.observe,CodeC10HostCapture.actual,Option.map_eq_some_iff] at seen
  obtain ⟨_,⟨⟨t,gs⟩,posted,rfl⟩,rfl⟩ := seen
  have ran : CodeC10HostBatch.stage query fees s (CodeC10HostBatch.effects xs (ops r)) =
      some (t,gs) := eff.queue.symm.trans (eff.live.trans posted)
  rw [← eq] at paid
  have accepted : settle query fees call.inv.auth s r.s (windows ps) (xs.map settings) =
      some ⟨t,gs,CodeC10GuestQueue.requests xs (ops r),MultiSigner.ledger r.s r.xs⟩ := by
    rw [CodeC10GuestLedger.recorded eff]
    simp only [ran,paid,Option.bind_eq_bind,Option.bind_some]
    rfl
  exact ⟨_,accepted,eff.operations.trans eq,rfl,rfl,rfl,CodeC10GuestLedger.sound valid accepted⟩

open CodeC10GuestSequence (Part records)
open MultiSigner (events)

/-- The scanner sees the guest return of this exact payment between
the supplied neighboring reads or guest returns. Its credential list
is checked locally against the actual payment signer. -/
def ProtectedOutput (r : Run n Word) (j : CodeC10GuestCalls.Invocation) (signer : Nat) :=
  CredentialBinding.Uses (events r.xs) signer ∧
  ∀ c k idle texts (left right : List Part),
    let scanned := CodeC10GuestSequence.check c k (events r.xs) idle texts
      (left ++ .guest j :: right)
    (PrivateCoverage.includes c k (r.p.secret signer) = false → scanned = none) ∧
    ∀ raw, scanned = some raw →
      CodeC10GuestDisclosure.Returned j.ctx j.root j.regs j.mem j.steps
        (records left) (records right) raw ∧
      ∀ bs, List.IsPrefix bs raw →
        PrivateCoverage.Protected (r.p.secret signer) bs ∧
        (∀ view part, CurlRelease.Reading bs view → List.IsInfix part view →
          ∀ word, SignerSpelling.Spelling (r.p.secret signer) word → ¬ List.IsInfix word part) ∧
        ∀ t ∈ texts, ∀ u, u ≠ "" →
          u = t ∨ u = c.jsonEscape t ∨ u = c.urlQuote t ∨ u = c.base64 t →
          ¬ List.IsInfix (ClientEcho.utf8 u) bs ∧
          ¬ List.IsInfix (ClientEcho.utf8 u) (OutputEscapes.decode bs)

theorem protectedOutput {i : Invocation} {enc : Encoding} {call : MultiSigner.Call n}
    {a : AssetPermit.Approval n} {req : CanonicalRequest.Accepted}
    (closed : Closed files bundle table j children ps)
    (signed : NativeC10User.Attested i enc r call a req) :
    ProtectedOutput r j a.ticket.key := by
  have used : CredentialBinding.Uses (events r.xs) a.ticket.key := by
    obtain ⟨front,rest,delivery,_,split,sent,_⟩ := signed.release
    refine .inl ⟨.browser delivery,?_⟩
    rw [split]
    simp only [events,List.filterMap_append]
    exact List.mem_append_left _ sent
  refine ⟨used,?_⟩
  intro c k idle texts left right scanned
  constructor
  · intro missing
    cases h : scanned with
    | none => rfl
    | some raw =>
      have complete := (CodeC10GuestSequence.accepted.mp h).1
      have present := PrivateCoverage.includes_iff.mpr (complete.2.1 _ (.inl used))
      exact False.elim (Bool.false_ne_true (missing.symm.trans present))
  · intro raw accepted
    refine ⟨CodeC10GuestSequence.returned closed.1.location.root accepted,?_⟩
    intro bs earlier
    obtain ⟨protectedKey,fragments⟩ := CodeC10GuestSequence.secrets accepted earlier (.inl used)
    exact ⟨protectedKey,fragments,fun _ hit _ nonempty form =>
      CodeC10GuestSequence.privateText accepted earlier hit nonempty form⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {j : CodeC10GuestCalls.Invocation}
    {children : List Tree} {ps : List Principal}
    {r : Run n Word} {xs : List (Input n)} {tr : View n},
    i.catalog = catalog → Closed files bundle table j children ps →
    Observed files bundle names lit r ps → xs.map Input.event = r.calls →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    check files codes table ctx hist states i enc chain m protect limit strict d w query fees s
      names lit j ps r xs tr = true →
    endpoint files codes ctx hist states i enc w = some (CodeC10Chain.qualified (j.image,j.root)) ∧
    Effects r xs ps s query fees ∧
    (∀ i ∈ xs, Live files i) ∧ (∀ e ∈ r.calls, Evidence files table e) ∧
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr (paths ps) names lit cs rs log call a req ∧
      Settled r xs ps s query fees call tr ∧ ProtectedOutput r j a.ticket.key

theorem sound (cert : CodeC10GuestJournal.Verified files bundle table)
    (receipts : NativeC10GuestReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    children ps r xs tr exactCatalog closed obs order ready valid start prior aligned pass
  rw [check,Bool.and_eq_true,beq_iff_eq] at pass
  have seen := observed closed obs order
  have reviewed := NativeC10ByteReceipt.checked cert.guest.control
    (NativeC10GuestReceipt.observed seen)
  have paired : Aligned Corresponds ps (xs.map Input.event) := by rw [order]; exact obs.order
  have eff := cert.ordered closed paired reviewed order ready valid query fees
  obtain ⟨live,bound,v,cs,rs,log,call,a,req,record⟩ :=
    receipts exactCatalog seen order ready valid start prior aligned (dispatches closed) pass.2
  have checkHost := pass.2
  simp only [verify,NativeC10Payment.verify,NativeC10Registered.verify,
    NativeC10Invocation.verify,NativeC10Deployment.verify,Bool.and_eq_true] at checkHost
  have registered := checkHost.2.1.1
  have invocation := registered.2
  have deployment := invocation.1.1.2
  have ok := deployment.1.1
  have actual := ((NativeC10Verification.verified cert.guest.control.coverage reviewed order
    ready valid).mp ok).2.1
  exact ⟨pass.1.trans (congrArg some closed.1.location.name),eff,live,bound,v,cs,rs,log,call,a,req,
    record,settled valid eff record.receipt.browser.operations record.receipt.browser.executed actual,
    protectedOutput closed record.signatures⟩

end SoraSwap.NativeC10JournalReceipt
