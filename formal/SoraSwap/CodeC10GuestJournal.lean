/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestTree
import SoraSwap.CodeC10HostAudit

/-! Match each typed capture exactly once, in execution order, against
the principal journal. The source step, service history and dispatch
histories are derived. Pointer meanings and host identities are inputs. -/
namespace SoraSwap.CodeC10GuestJournal
open CodeC10GuestCalls (Invocation Site)
open CodeC10GuestTree (Tree Principal Closed Reached reached)
open CodeC10GuestQueue (Window Aligned Matches replay reads settings requests)
open CodeC10GuestAssets (Captured)
open CodeC10Guest (current)
open CodeC10HostFrame (Word Request)
open CodeC10HostBatch (prepared effects stage)
open CodeC10HostQueue (Input State Pricing change project)
open CodeC10Queue (Valid Catalog rollback lookup)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Exposure (Run Literals ops)
open CodeC10ByteTrace (state previous)
open CodeC10Events (Event)
open CodePolicy (number)
open CodePublish (frame)
open AssetAccess (Entry)

def windows (ps : List Principal) := ps.map (fun p => p.site.window)

/-- Event fields checked at the service boundary. No assumed replay or
per-event execution witness appears here. -/
structure Corresponds (p : Principal) (e : Event Word String) : Prop where
  file : e.image = p.site.image
  root : e.entry = p.site.root
  card : e.card ∈ CodeC10Entry.cards e.image
  id : p.site.visit.id = number e.card.op
  pc : e.card.pc = p.site.pc
  stack : e.stack = (state p.site.image.file p.site.visit.trail).stack
  prior : e.prior = previous p.site.image.file p.site.visit.trail
  keep : CodeDelivery.Preserves e.card e.machine.a e.machine.p e.machine.view
  args : ∀ b, CodeC10HostFrame.release e = some b →
    frame (number e.card.op) b = frame (number e.card.op) p.site.visit.regs

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {j : Invocation} {children : List Tree} {ps : List Principal} {p : Principal}
  {n : Nat} {xs : List (Input n)} {i : Input n}
  {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n Word}

theorem matchesAt (h : Reached files bundle table j p) (seen : Corresponds p i.event) :
    Matches files p.site.window i := by
  obtain ⟨_,_,op,s,_,loc,key,t,b,_,route⟩ := h
  have hit := (CodeC10GuestAssets.chain route).2
  have here : CodeC10GuestAssets.At i.event.image i.event.entry s (number i.event.card.op) := by
    rw [seen.file,seen.root,← seen.id,key]
    exact hit
  refine ⟨s,⟨seen.file.symm ▸ loc.loaded,?_,seen.card,here,?_,?_,?_,seen.keep,?_⟩,seen.id,b⟩
  · rw [seen.root,seen.file]; exact loc.root
  · rw [seen.pc,Site.pc,seen.file,t]
  · rw [seen.stack,seen.file,t]
  · rw [seen.prior,seen.file,t]
  · intro bank pass
    rw [seen.args bank pass,b]

theorem matching (all : ∀ p ∈ ps, Reached files bundle table j p)
    (paired : Aligned Corresponds ps (xs.map Input.event)) :
    Aligned (Matches files) (windows ps) xs := by
  induction xs generalizing ps with
  | nil => cases paired; exact .nil
  | cons i xs ih =>
    cases paired with
    | cons h rest =>
      exact .cons (matchesAt (all _ List.mem_cons_self) h)
        (ih (fun _ mem => all _ (List.mem_cons_of_mem _ mem)) rest)

theorem recorded (closed : Closed files bundle table j children ps)
    (paired : Aligned Corresponds ps (xs.map Input.event)) :
    Aligned (Matches files) (windows ps) xs := by
  exact matching (fun _ mem => reached closed mem) paired

theorem every {ws : List Window} (links : Aligned (Matches files) ws xs)
    (mem : i ∈ xs) : ∃ s, Captured files i.event s := by
  induction links with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · obtain ⟨s,cap,_⟩ := h
      exact ⟨s,cap⟩
    exact ih tail

/-- Actual ABI decoding, the abstract journal and the queue must all
agree, including rejection, metering and restoring the old lookup table. -/
structure Effects (r : Run n Word) (xs : List (Input n)) (ps : List Principal)
    (s : State n) (query : Option Catalog) (fees : Pricing n) : Prop where
  decoded : reads (windows ps) (xs.map settings) = some (requests xs (ops r))
  operations : (requests xs (ops r)).map Request.op = ops r
  size : (ops r).length = ps.length
  live : replay query fees s (windows ps) (xs.map settings) = CodeC10HostBatch.run query fees s xs
  queue : replay query fees s (windows ps) (xs.map settings) =
    stage query fees s (effects xs (ops r))
  posting : (effects xs (ops r)).mapM (fun e => project e.instruction) = some (ops r)
  applied : ∀ t gs, replay query fees s (windows ps) (xs.map settings) = some (t,gs) →
    Valid change t.queued ∧ t.queued.items = s.queued.items ++ effects xs (ops r) ∧
    gs.length = ps.length ∧
    let back := rollback t.queued s.queued.items.length
    back.items = s.queued.items ∧ Valid change back ∧
    ∀ base, lookup change base back = lookup change base s.queued

theorem effectsAgree (audit : CodeC10ByteAudit.Checked files bundle table)
    (closed : Closed files bundle table j children ps)
    (paired : Aligned Corresponds ps (xs.map Input.event))
    (checked : CodeC10Exposure.Checked files bundle names lit r)
    (order : xs.map Input.event = r.calls) (ready : prepared r.d.resolve xs)
    {s : State n} (valid : Valid change s.queued) (query : Option Catalog) (fees : Pricing n) :
    Effects r xs ps s query fees := by
  have links := recorded closed paired
  have record := CodeC10HostAudit.recording audit.coverage checked order
  obtain ⟨found,opsEq,len⟩ := CodeC10GuestQueue.readAll audit links ready record
  have count : (ops r).length = ps.length := by simpa [windows] using len
  have eq := CodeC10GuestQueue.batch (query := query) (fees := fees) (s := s) audit links ready
  obtain ⟨stageEq,posted,ordered⟩ :=
    CodeC10HostAudit.refinement audit.coverage query fees checked order ready valid
  refine ⟨found,opsEq,count,eq,eq.trans stageEq,posted,?_⟩
  intro t gs ok
  obtain ⟨queue,items,_,back⟩ := ordered _ _ (eq.symm.trans ok)
  have gas : gs.length = ps.length := by
    simpa [windows] using (CodeC10GuestQueue.lengths ok).2
  exact ⟨queue,items,gas,back⟩

structure Verified (files : List Loaded) (bundle : List Entry) (table : Table) : Prop where
  guest : CodeC10GuestAssets.Verified files bundle table
  binding : ∀ j children ps, Closed files bundle table j children ps →
    ∃ vs, j.calls = some vs ∧ CodeC10GuestTree.Bound j (CodeC10GuestTree.dispatches vs) children
  unique : ∀ j children ps qs, Closed files bundle table j children ps →
    Closed files bundle table j children qs → ps = qs
  immutable : ∀ j children ps, Closed files bundle table j children ps →
    j.source.mutable = false → ps = []
  ordered : ∀ {n : Nat} {names : CodePublicFrame.Names n} {lit : Literals}
    {r : Run n Word} {xs : List (Input n)} {s : State n} {j children ps},
    Closed files bundle table j children ps → Aligned Corresponds ps (xs.map Input.event) →
    CodeC10Exposure.Checked files bundle names lit r → xs.map Input.event = r.calls →
    prepared r.d.resolve xs → Valid change s.queued → ∀ query fees, Effects r xs ps s query fees

theorem verified (guest : CodeC10GuestAssets.Verified files bundle table) :
    Verified files bundle table := by
  exact ⟨guest,fun _ _ _ => CodeC10GuestTree.childrenBound guest.control,
    fun _ _ _ _ => CodeC10GuestTree.unique,fun _ _ _ => CodeC10GuestTree.readOnly guest.control,
    fun h pair check ord prep q => effectsAgree guest.control h pair check ord prep q⟩

end SoraSwap.CodeC10GuestJournal
