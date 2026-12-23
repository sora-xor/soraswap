/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestPrivacy
import SoraSwap.CodeC10ByteAudit
import SoraSwap.CodeC10HostBatch

/-! Asset operations at computed guest states. The host decoder sees the
live ABI window. Its agreement with the event's typed capture concerns
only the three or five argument registers used by that operation. -/
namespace SoraSwap.CodeC10GuestAssets
open CodeC10Policy (Loaded)
open CodeC10Image (Root)
open CodeC10Guest (State Context execute current setup action)
open CodeC10GuestPrivacy (Fresh hidden observe)
open CodeC10ControlStep (Bank fetchAt)
open CodeC10ByteTrace (state previous)
open CodeC10ByteAssets (Site Write)
open CodeC10Chain (Location)
open CodeC10Dispatch (Table rows)
open CodeC10TargetRows (Call)
open CodeC10Events (Event service)
open CodeC10HostFrame (Word Decoder decode read release Ready viewed expected)
open CodeC10ByteAudit (Checked Evidence)
open CodeC10GuestCatalog (Catalog)
open CodePolicy (number)
open CodePublish (frame)
open AssetAccess (Entry Op)

/-- A service boundary computed from an invocation, before host success
or failure. No PCs, saved links or per-step effects are supplied. -/
def At (x : Loaded) (r : Root) (s : State) (id : Nat) :=
  (∃ gas host b m n, execute ⟨x,gas,host⟩ r b m n = some s) ∧
  fetchAt x.file s.trail.frame.pc = some (.syscall id)

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {x y : Loaded} {r u : Root} {a e : Entry} {s : State} {op : Op} {id n : Nat}

theorem site (atPc : At x r s id) : Site x r s.trail id := by
  obtain ⟨⟨_,_,_,_,_,ran⟩,hit⟩ := atPc
  obtain ⟨bs,_,path⟩ := CodeC10Guest.trace ran
  exact ⟨⟨bs,path⟩,hit⟩

theorem writer (ok : Checked files bundle table) (mem : x ∈ files) (root : r ∈ x.directory)
    (hit : At x r s (number op)) : ∃ card, Write files table x r s.trail op card := by
  exact ok.direct x mem r root _ op (site hit)

inductive Route (files : List Loaded) (bundle : List Entry) (table : Table)
    (id : Nat) (last : State) : Entry → Loaded → Root → Entry → Loaded → Root → Prop
  | here {a : Entry} {x : Loaded} {r : Root} : Location files a x r → At x r last id →
      Route files bundle table id last a x r a x r
  | more {a b e : Entry} {x y z : Loaded} {r v u : Root} {caller : State}
      {cs : List Call} {c : Call} :
      Location files a x r → At x r caller 0xa9 →
      ((x.file,x.directory),cs) ∈ (rows files).zip table →
      c ∈ cs → c.site.pc = (state x.file caller.trail).pc → b ∈ bundle → b.name = c.site.name →
      Route files bundle table id last b y v e z u →
      Route files bundle table id last a x r e z u

theorem chain (h : Route files bundle table id s a x r e y u) :
    CodeC10ByteAssets.Route files bundle table id s.trail a x r e y u ∧ At y u s id := by
  induction h with
  | here place hit => exact ⟨.here place (site hit),hit⟩
  | more place hit row listed pc child named _ ih =>
    exact ⟨.more place (site hit) row listed pc child named ih.1,ih.2⟩

theorem authorized (ok : Checked files bundle table) (mem : a ∈ bundle)
    (h : Route files bundle table (number op) s a x r e y u) :
    CodeTrace.Permission bundle a op ∧ CodeTrace.Permission bundle e op ∧
    CodeC10Delivery.Path files bundle table a x r e y u ∧
    ∃ card, Write files table y u s.trail op card := by
  exact ok.permission _ mem op _ _ _ _ _ _ (chain h).1

theorem readOnly (ok : Checked files bundle table) (mem : a ∈ bundle)
    (view : a.mutable = false) : ¬ Route files bundle table (number op) s a x r e y u := by
  intro h
  have change := (authorized ok mem h).1.mutable
  simp [view] at change

variable {v : Event Word String} {d : Decoder n}

/-- The capture preserves only the evaluated syscall window. Registers
outside it need not match the value projection. -/
structure Captured (files : List Loaded) (v : Event Word String) (s : State) : Prop where
  file : v.image ∈ files
  root : v.entry ∈ v.image.directory
  card : v.card ∈ CodeC10Entry.cards v.image
  atPc : At v.image v.entry s (number v.card.op)
  pc : v.card.pc = (state v.image.file s.trail).pc
  stack : v.stack = (state v.image.file s.trail).stack
  prior : v.prior = previous v.image.file s.trail
  keep : CodeDelivery.Preserves v.card v.machine.a v.machine.p v.machine.view
  args : ∀ b, release v = some b → frame (number v.card.op) b = frame (number v.card.op) (current s)

theorem evidence (ok : Checked files bundle table) (seen : Captured files v s) :
    Evidence files table v := by
  obtain ⟨c,w⟩ := writer ok seen.file seen.root seen.atPc
  obtain ⟨listed,owner⟩ := CodeC10Entry.member.mp seen.card
  obtain rfl := w.unique v.card listed owner seen.pc
  exact ⟨_,site seen.atPc,seen.file,seen.root,w,seen.stack,seen.prior,seen.keep⟩

theorem window {b f : Bank} (h : frame (number op) b = frame (number op) f) :
    decode d (number op) b = decode d (number op) f := by
  cases op <;> simp [frame,number] at h <;>
    simp only [decode,number,CodeC10HostFrame.Decoder.registration] <;>
    simp_all

theorem live {reader : CodePublicFrame.Reader n}
    (ok : Checked files bundle table) (seen : Captured files v s) (ready : Ready d reader v) :
    read d v = decode d (number v.card.op) (current s) ∧ service v = viewed v (current s) := by
  have valid := CodeC10ByteAudit.valid (evidence ok seen)
  obtain ⟨b,found,packet,_⟩ := CodeC10HostFrame.window ok.coverage valid ready.abi
  exact ⟨by rw [CodeC10HostFrame.read,found,Option.bind_some,window (seen.args _ found)],
    by rw [packet,viewed,viewed,seen.args _ found]⟩

theorem request {reader : CodePublicFrame.Reader n} {o : Ledger.Op n}
    (ok : Checked files bundle table) (seen : Captured files v s)
    (ready : Ready d reader v) (input : CodePublicFrame.recover reader (service v) = some o) :
    decode d (number v.card.op) (current s) = some (expected (service v) o) := by
  rw [← (live ok seen ready).1]
  exact CodeC10HostFrame.request ok.coverage (CodeC10ByteAudit.valid (evidence ok seen)) ready input

/-- Public statement instantiated on the exact compiled bundle. -/
structure Verified (files : List Loaded) (bundle : List Entry) (table : Table) : Prop where
  images : Catalog files
  control : Checked files bundle table
  instructions : ∀ x ∈ files, ∀ pc inst, fetchAt x.file pc = some inst →
    ∃ eff, CodeC10GuestISA.lower x.file inst = some eff
  permission : ∀ a ∈ bundle, ∀ op s x r e y u, Route files bundle table (number op) s a x r e y u →
    CodeTrace.Permission bundle a op ∧ CodeTrace.Permission bundle e op ∧
    CodeC10Delivery.Path files bundle table a x r e y u ∧
    ∃ card, Write files table y u s.trail op card
  immutable : ∀ a ∈ bundle, a.mutable = false → ∀ op s x r e y u,
    ¬ Route files bundle table (number op) s a x r e y u
  stale : ∀ c : Context, c.image ∈ files → ∀ r ∈ c.image.directory, ∀ b d,
    setup c r b = some d → ∀ m l, Fresh d m l → ∀ k,
      (execute c r b m k).map (observe c d) = (execute c r b l k).map (observe c d) ∧
      CodeC10Guest.result c r b m k = CodeC10Guest.result c r b l k
  requests : ∀ v s, Captured files v s → ∀ {n} (d : Decoder n) reader,
    Ready d reader v → ∀ o, CodePublicFrame.recover reader (service v) = some o →
    decode d (number v.card.op) (current s) = some (expected (service v) o)

theorem verified (catalog : Catalog files) (ok : Checked files bundle table) :
    Verified files bundle table := by
  refine ⟨catalog,ok,?_,fun _ mem _ _ _ _ _ _ _ => authorized ok mem,
    fun _ mem view _ _ _ _ _ _ _ => readOnly ok mem view,?_,
    fun _ _ h _ _ _ ready _ => request ok h ready⟩
  · intro x mem pc inst hit
    obtain ⟨_,proof⟩ := catalog x mem
    exact CodeC10GuestCatalog.executable (x := x) proof hit
  · intro c _ r _ b d init m l safe k
    exact ⟨hidden init safe k,CodeC10GuestPrivacy.returned init safe k⟩

end SoraSwap.CodeC10GuestAssets
