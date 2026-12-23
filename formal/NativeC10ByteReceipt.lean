/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Package
import SoraSwap.CodeC10ByteAudit

/-! Build both control premises of the deployed receipt from byte replays.
The event and each nested dispatch retain the same identity and position.
Coverage of the capture and its data interpretation remain separate inputs. -/
namespace SoraSwap.NativeC10ByteReceipt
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

/-- A dispatch observation is taken at the nested service, before the host
chooses a child. The existing route check validates that selection. -/
def Dispatch (files : List Loaded) (h : Site) :=
  ∃ x ∈ files, ∃ root ∈ x.directory, ∃ t : Trail,
    x.file.owner = h.owner ∧ root.method = h.selector ∧
    (state x.file t).pc = h.pc ∧ CodeC10ByteAssets.Site x root t 0xa9

theorem reached {h : Site} (seen : Dispatch files h) : Reached files h := by
  obtain ⟨x,mem,root,found,t,owner,method,pc,site⟩ := seen
  obtain ⟨path,fetch,_⟩ := CodeC10ByteAssets.hit found site
  exact ⟨x,mem,root,found,_,_,owner,method,path.history,pc,fetch⟩

/-- The named card must have the recorded owner and PC. Delivery and
the full setup sequence are conclusions of the image check. -/
structure Principal (files : List Loaded) (e : Event Word String) : Prop where
  file : e.image ∈ files
  root : e.entry ∈ e.image.directory
  card : e.card ∈ CodeC10Entry.cards e.image
  replay : ∃ t, CodeC10ByteAssets.Site e.image e.entry t (CodePolicy.number e.card.op) ∧
    e.card.pc = (state e.image.file t).pc ∧ e.stack = (state e.image.file t).stack ∧
    e.prior = previous e.image.file t
  keep : CodeDelivery.Preserves e.card e.machine.a e.machine.p e.machine.view

theorem evidence (ok : CodeC10ByteAudit.Checked files bundle table) {e : Event Word String}
    (seen : Principal files e) : Evidence files table e := by
  obtain ⟨t,site,pc,stack,prior⟩ := seen.replay
  obtain ⟨c,write⟩ := ok.direct e.image seen.file e.entry seen.root t e.card.op site
  obtain ⟨listed,owner⟩ := CodeC10Entry.member.mp seen.card
  obtain rfl := write.unique e.card listed owner pc
  exact ⟨t,site,seen.file,seen.root,write,stack,prior,seen.keep⟩

structure Observed (files : List Loaded) (bundle : List AssetAccess.Entry)
    (names : CodePublicFrame.Names n) (lit : Literals) (r : Run n Word) : Prop where
  entries : r.m.entries = bundle
  functions : r.m.functions = AssetBindings.all
  audit : SourceAudit.Reviewed r.d r.m r.ticks r.s r.xs
  principal : ∀ e ∈ r.calls, Principal files e
  capture : CodeC10Capture.Capture r.d r.m r.ticks r.s r.xs r.calls
  normal : CodePublicLog.Normal names r.d.resolve (CodeC10Exposure.ops r) (r.calls.map service)
  fixed : ∀ e ∈ r.calls, CodeC10Exposure.Fixed lit e

theorem checked (ok : CodeC10ByteAudit.Checked files bundle table)
    (seen : Observed files bundle names lit r) : Checked files bundle names lit r :=
  ⟨seen.entries,seen.functions,seen.audit,
    fun _ mem => CodeC10ByteAudit.valid (evidence ok (seen.principal _ mem)),
    seen.capture,seen.normal,seen.fixed⟩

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
    (∀ e ∈ r.calls, Evidence files table e) ∧
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr captures names lit cs rs log call a req

theorem sound (control : CodeC10ByteAudit.Checked files bundle table)
    (receipts : NativeC10Package.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit captures
    r xs tr exactCatalog obs order ready valid start prior aligned nested pass
  exact ⟨fun _ mem => evidence control (obs.principal _ mem),
    receipts exactCatalog (checked control obs) order ready valid start prior aligned
      (fun _ present _ hit => reached (nested _ present _ hit)) pass⟩

end SoraSwap.NativeC10ByteReceipt
