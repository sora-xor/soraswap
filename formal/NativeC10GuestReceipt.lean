/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10ByteReceipt
import SoraSwap.CodeC10GuestAssets

/-! Relate the receipt's dispatch and principal operation captures to
computed machine states. These conclusions cover each captured input.
Capture completeness and host pointer interpretation remain premises. -/
namespace SoraSwap.NativeC10GuestReceipt
open CodeC10GuestAssets (At Verified Captured)
open CodeC10Guest (current)
open CodeC10HostFrame (decode read viewed)
open CodePolicy (number)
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


def Dispatch (files : List Loaded) (h : Site) :=
  ∃ x ∈ files, ∃ root ∈ x.directory, ∃ s : CodeC10Guest.State,
    x.file.owner = h.owner ∧ root.method = h.selector ∧
    (state x.file s.trail).pc = h.pc ∧ At x root s 0xa9

theorem reached {h : Site} (seen : Dispatch files h) : NativeC10ByteReceipt.Dispatch files h := by
  obtain ⟨x,mem,root,found,s,owner,method,pc,hit⟩ := seen
  exact ⟨x,mem,root,found,s.trail,owner,method,pc,CodeC10GuestAssets.site hit⟩

theorem principal {e : Event Word String} {s : CodeC10Guest.State}
    (seen : Captured files e s) : NativeC10ByteReceipt.Principal files e := by
  exact ⟨seen.file,seen.root,seen.card,
    ⟨s.trail,CodeC10GuestAssets.site seen.atPc,seen.pc,seen.stack,seen.prior⟩,seen.keep⟩

structure Observed (files : List Loaded) (bundle : List AssetAccess.Entry)
    (names : CodePublicFrame.Names n) (lit : Literals) (r : Run n Word) : Prop where
  entries : r.m.entries = bundle
  functions : r.m.functions = AssetBindings.all
  audit : SourceAudit.Reviewed r.d r.m r.ticks r.s r.xs
  principal : ∀ e ∈ r.calls, ∃ s, Captured files e s
  capture : CodeC10Capture.Capture r.d r.m r.ticks r.s r.xs r.calls
  normal : CodePublicLog.Normal names r.d.resolve (CodeC10Exposure.ops r) (r.calls.map service)
  fixed : ∀ e ∈ r.calls, CodeC10Exposure.Fixed lit e

theorem observed (seen : Observed files bundle names lit r) :
    NativeC10ByteReceipt.Observed files bundle names lit r := by
  refine ⟨seen.entries,seen.functions,seen.audit,?_,seen.capture,seen.normal,seen.fixed⟩
  intro e mem
  obtain ⟨s,h⟩ := seen.principal e mem
  exact principal h

def Live (files : List Loaded) (i : Input n) :=
  ∃ s, Captured files i.event s ∧
    read i.decoder i.event = decode i.decoder (number i.event.card.op) (current s) ∧
    service i.event = viewed i.event (current s)

theorem inputs {xs : List (Input n)} (ok : Verified files bundle table)
    (seen : Observed files bundle names lit r) (order : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) : ∀ i ∈ xs, Live files i := by
  intro i mem
  have present : i.event ∈ r.calls := by rw [← order]; exact List.mem_map_of_mem mem
  obtain ⟨s,h⟩ := seen.principal _ present
  exact ⟨s,h,CodeC10GuestAssets.live ok.control h (ready _ mem)⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {captures : List (List Site)}
    {r : Run n Word} {xs : List (Input n)} {tr : View n},
    i.catalog = catalog → Observed files bundle names lit r → xs.map Input.event = r.calls →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    (∀ hs ∈ captures, ∀ h ∈ hs, Dispatch files h) →
    verify files codes table ctx hist states i enc chain m protect limit strict d w query fees s
      names lit captures r xs tr = true →
    (∀ i ∈ xs, Live files i) ∧ (∀ e ∈ r.calls, Evidence files table e) ∧
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr captures names lit cs rs log call a req

theorem sound (ok : Verified files bundle table)
    (receipts : NativeC10ByteReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit captures
    r xs tr exactCatalog obs order ready valid start prior aligned nested pass
  exact ⟨inputs ok obs order ready,
    receipts exactCatalog (observed obs) order ready valid start prior aligned
      (fun _ present _ hit => reached (nested _ present _ hit)) pass⟩

end SoraSwap.NativeC10GuestReceipt
