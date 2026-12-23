/- SPDX-License-Identifier: Apache-2.0 -/
import C10Publication

/-! Match the ordered principal services from a completed guest call to
the compiled n3x caller path selected by the authenticated quote. -/
namespace HubCaller
open SoraSwap
open CodeC10GuestCalls (Invocation place Active)
open CodeC10GuestHistory (Occurrence)
open CodeC10HubQuote (Quote)
open CodeC10HubReceipt (Attached)
open CodeC10Exposure (Run ops)
open CodeC10HostFrame (Word)
open CodeC10N3xCaller (Certified select writes Compared Shared choice)
open CodeC10N3xTrace (visits Writes location)
open CodeC10N3xBatch (Site Visit expectedPair batch)
open CodeC10N3xExecution (Observed Normal readback)
open CodeC10Policy (Loaded)
open CodeC10N3xGuards (trading)
open CodePublicFrame (Names)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem owners : (compiled.map fun x => x.file.owner).Nodup := by decide +kernel

theorem unique {images : List Loaded} {a b : Loaded}
    (once : (images.map fun x => x.file.owner).Nodup)
    (first : a ∈ images) (second : b ∈ images) (same : a.file.owner = b.file.owner) :
    a = b := by
  induction images with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp first with rfl|l <;> rcases List.mem_cons.mp second with rfl|r
    · rfl
    · exact (once.1 (List.mem_map.mpr ⟨b,r,same.symm⟩)).elim
    · exact (once.1 (List.mem_map.mpr ⟨a,l,same⟩)).elim
    · exact ih once.2 l r

theorem compiledHub {image : Loaded} (mem : image ∈ compiled)
    (name : image.file.owner = "n3x.n3x_hub") : Certified image := by
  obtain ⟨x,found,id,cert⟩ := n3xCaller
  rw [unique owners mem found (name.trans id.symm)]
  exact cert

variable {n : Nat}

def actual (j : Invocation) (cs : List Occurrence) : Writes :=
  cs.map fun c => ((place j c).pc,c.id)

def expected (x : Quote n) :=
  visits x.venue.cfg x.venue.ctx x.venue.state x.input

def confirm (j : Invocation) (x : Quote n) :=
  j.calls.any fun cs => decide (actual j cs = expected x)

def sites (x : Quote n) :=
  (batch x.venue.cfg x.venue.ctx x.venue.state x.input).map fun a => (location a.1,a.2)

structure Path (j : Invocation) (r : Run n Word) (x : Quote n) (cs : List Occurrence) : Prop where
  trace : j.calls = some cs
  ordered : cs.Pairwise (fun a b => a.cut < b.cut)
  executed : ∀ v ∈ cs, Active (place j v)
  count : cs.length = (ops r).length
  paired : (actual j cs).zip (ops r) = sites x
  schedule : actual j cs = expected x
  orderedOnce : (actual j cs).Nodup
  predicted : actual j cs = writes j.image.file (select x.venue.cfg x.venue.state x.input)
  gates : Compared j.image x.venue.cfg x.venue.state x.input
    (select x.venue.cfg x.venue.state x.input)
  normal : Normal j.image x.input (choice (select x.venue.cfg x.venue.state x.input)) (actual j cs)
  arguments : ∀ names : Names n, ∀ scope : String, ∃ v : Site → Visit CodeSelection.Expr,
    Shared j.image (select x.venue.cfg x.venue.state x.input) v ∧
    Observed j.image names x.venue.cfg x.venue.ctx x.venue.state x.input scope (actual j cs) v ∧
    (actual j cs).map (readback j.image v) = (ops r).map (expectedPair names scope)

theorem pairs (xs : List (CodeC10N3xBatch.Line n)) :
    ((xs.map Prod.fst).map location).zip (xs.map Prod.snd) =
      xs.map (fun a => (location a.1,a.2)) := by
  induction xs with
  | nil => rfl
  | cons h tail ih => simp only [List.map_cons,List.zip_cons_cons,ih]

theorem matched {c s} {j : Invocation} {r : Run n Word} {b e ps access forms t auth raw q}
    {x : Quote n}
    (mem : j.image ∈ compiled)
    (receipt : Attached c s j r b e ps access forms t auth raw q x)
    (ok : confirm j x = true) : ∃ cs, Path j r x cs := by
  have m := receipt.entry.state.quote
  have cert := compiledHub mem (receipt.origin.2.trans m.route.1)
  have live : trading x.input := by
    have f := m.priced.fields
    cases h : x.input <;> rw [h] at f <;> try trivial
    cases key : x.request <;> rw [key] at f <;> contradiction
  simp only [confirm,Option.any_eq_true] at ok
  obtain ⟨cs,trace,eq⟩ := ok
  have actualSites : actual j cs = expected x := of_decide_eq_true eq
  have amounts : x.plan.ops = ops r := m.operations
  have items := (CodeC10N3xBatch.lines m.priced.prepared).trans amounts
  have cmp := CodeC10N3xCaller.comparison cert live m.priced.prepared
  have run := CodeC10N3xCaller.physical (c := x.venue.cfg) (book := x.venue.state) cert live
  have seq := CodeC10N3xExecution.sequence cert.toVerified cmp.decision run x.venue.ctx
  have same := actualSites.trans seq.2.symm
  refine ⟨cs,trace,CodeC10GuestCalls.ordered trace,fun _ h => CodeC10GuestCalls.active trace h,
    ?_,?_,actualSites,?_,same,cmp,by rw [same]; exact run,?_⟩
  · have size := congrArg List.length actualSites
    rw [← items]
    simpa only [actual,expected,visits,List.length_map] using size
  · rw [actualSites,← items]
    exact pairs _
  · rw [same]
    obtain ⟨_,path,_⟩ := run
    exact CodeC10N3xExecution.once cert.toVerified cmp.decision path x.venue.ctx
  · intro names scope
    obtain ⟨_,_,_,_,v,a,o,p⟩ :=
      CodeC10N3xCaller.together cert live m.priced.prepared names scope
    rw [same,← amounts]
    exact ⟨v,a,o,p⟩

theorem principal {j : Invocation} {r : Run n Word} {x : Quote n}
    {cs : List Occurrence} (p : Path j r x cs) {o : Occurrence} (mem : o ∈ cs) :
    o.id = 0x2c ∨ o.id = 0x22 ∨ o.id = 0x23 := by
  have seen : ((place j o).pc,o.id) ∈ actual j cs := List.mem_map.mpr ⟨o,mem,rfl⟩
  rw [p.schedule] at seen
  obtain ⟨site,_,eq⟩ := List.mem_map.mp seen
  have tag : (location site).2 = o.id := congrArg Prod.snd eq
  rw [← tag]
  cases site <;> decide +kernel

open CodeC10HubChecks (issue redeem collect)

def issuance : Writes := [(967,0x2c),(1005,0x2c),(1043,0x2c),(1063,0x22)]
def redemption : Writes := [(310,0x23),(348,0x2c),(386,0x2c),(424,0x2c)]
def fees : Writes := [(746,0x2c),(784,0x2c),(822,0x2c)]

theorem schedules :
    issue.map expected = some issuance ∧ redeem.map expected = some redemption ∧
    collect.map expected = some fees := by
  decide +kernel

open Lean in
run_elab do
  for name in #[`HubCaller.owners,`HubCaller.unique,`HubCaller.compiledHub,`HubCaller.pairs,
      `HubCaller.matched,`HubCaller.principal,`HubCaller.schedules] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"

end HubCaller
