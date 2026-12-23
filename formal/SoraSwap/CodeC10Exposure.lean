/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Capture

/-!
Exact disclosure for structured principal-call packets with a common
interpretation of the compiler literals. Only the registration domain
must be supplied in addition to the ordered ledger operations.
-/
namespace SoraSwap.CodeC10Exposure
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Events (Event Valid Admitted service observed)
open CodePublicFrame (Packet Names reader extra)
open CodePublicLog (Normal Recording)
open CodeC10Recording (Aligned recorded)
open MultiSigner (Row journal Step)
open SourceAudit (Reviewed fromModel)
open AssetTrace (kind)

structure Literals where
  scope : String
  sale : String
  spec : String
  once : String

variable {n : Nat} {α β : Type} {files : List Loaded} {bundle : List AssetAccess.Entry}
  {table : Table} {names : Names n} {lit : Literals} {e : Event α String}
  {calls : List (Event α String)} {other : List (Event β String)}
  {env alt : SourceBatch.Inputs n} {rows more : List (Row n)}

def Fixed (lit : Literals) (e : Event α String) : Prop :=
  let r := e.machine
  match e.card.op with
  | .transfer => r.view r.a.zero = lit.scope
  | .register => r.view (r.p.literal 69) = lit.sale ∧
      r.view (r.p.number 29) = lit.spec ∧ r.view (r.p.number 1) = lit.once
  | _ => True

def domain (f : Packet) : Option String :=
  if f.1 = .register then f.2.bind List.getLast? else none

def domains (calls : List (Event α String)) := (calls.map service).filterMap domain

def rebuild (lit : Literals) : List AssetAccess.Op → List String → List (List String)
  | [],_ => []
  | .register :: rest,d :: ds => [lit.sale,lit.spec,lit.once,d] :: rebuild lit rest ds
  | .register :: _,[] => []
  | .transfer :: rest,ds => [lit.scope] :: rebuild lit rest ds
  | .mint :: rest,ds | .burn :: rest,ds => [] :: rebuild lit rest ds

theorem head (ok : CodeC10Coverage.Verified files bundle table) (valid : Valid files e)
    (fixed : Fixed lit e) (ops : List AssetAccess.Op) (ds : List String) :
    rebuild lit ((service e).1 :: ops) ((domain (service e)).toList ++ ds) =
      extra (service e) :: rebuild lit ops ds := by
  obtain ⟨b,seen,inputs⟩ := CodeC10Launch.logged ok.delivery.writers valid.file valid.record
    e.machine valid.keep
  simp only [service,observed,seen,Option.map_some]
  unfold Fixed at fixed
  cases op : e.card.op with
  | register =>
    rw [op] at fixed
    obtain ⟨sale,spec,once⟩ := fixed
    change _ = [e.machine.view (e.machine.p.literal 69),e.machine.view (e.machine.p.number 29),
      e.machine.view (e.machine.p.number 1),e.machine.view (b 23)] :: _
    rw [sale,spec,once]
    rfl
  | transfer =>
    rw [op] at fixed inputs
    have scope : b 14 = e.machine.a.zero := by
      have last := congrArg List.getLast? inputs
      simp [CodeDelivery.values,CodeOrigin.input,op,CodePolicy.number,CodePublish.inputs,
        CodePublish.frame,CodeSelection.eval] at last
      exact last
    change _ = [e.machine.view (b 14)] :: _
    rw [scope,show e.machine.view e.machine.a.zero = lit.scope from fixed]
    rfl
  | mint | burn => rfl

theorem restore (ok : CodeC10Coverage.Verified files bundle table) (valid : Admitted files calls)
    (fixed : ∀ e ∈ calls, Fixed lit e) :
    rebuild lit ((calls.map service).map Prod.fst) (domains calls) =
      (calls.map service).map extra := by
  induction calls with
  | nil => rfl
  | cons e rest ih =>
    have step := head ok (valid e List.mem_cons_self) (fixed e List.mem_cons_self)
      ((rest.map service).map Prod.fst) (domains rest)
    rw [ih (fun x m => valid x (List.mem_cons_of_mem e m))
      (fun x m => fixed x (List.mem_cons_of_mem e m))] at step
    simp only [domains,List.map_cons,List.filterMap_cons]
    unfold domains at step
    cases d : domain (service e) <;> rw [d] at step <;> exact step

theorem tags {r : AssetInstruction.Resolution n} {ops : List (Ledger.Op n)} {fs : List Packet}
    (log : Recording r ops fs) :
    fs.map Prod.fst = ops.map fun o => kind o.action := by
  induction log with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,h.1,ih]

theorem exact (ok : CodeC10Coverage.Verified files bundle table)
    (l : Admitted files calls) (r : Admitted files other)
    (a : Aligned env rows calls) (b : Aligned alt more other)
    (same : reader env.resolve = reader alt.resolve)
    (hl : Normal names env.resolve (rows.map Row.op) (calls.map service))
    (hr : Normal names alt.resolve (more.map Row.op) (other.map service))
    (fl : ∀ e ∈ calls, Fixed lit e) (fr : ∀ e ∈ other, Fixed lit e) :
    calls.map observed = other.map observed ↔
      rows.map Row.op = more.map Row.op ∧ domains calls = domains other := by
  have eq := CodeC10Privacy.exact ok l r a b same hl hr
  constructor
  · intro h
    exact ⟨(eq.mp h).1,congrArg (List.filterMap domain) ((CodeC10Events.exact ok l r).mp h)⟩
  · rintro ⟨ops,ds⟩
    refine eq.mpr ⟨ops,?_⟩
    rw [← restore ok l fl,← restore ok r fr,tags (recorded ok l a),tags (recorded ok r b),ops,ds]

/-- The set of runs includes separate signer populations, machine
representations, opening ledgers, policies and ticket readers. -/
structure Run (n : Nat) (α : Type) where
  p : SignerTimeline.Population
  s : Ledger.State n
  xs : List (Step p n)
  d : PostedHistory.Policy n
  m : WriterAmounts.Model n
  ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)
  calls : List (Event α String)

def ops (r : Run n α) := (journal r.s r.xs).map Row.op

structure Checked (files : List Loaded) (bundle : List AssetAccess.Entry)
    (names : Names n) (lit : Literals) (r : Run n α) : Prop where
  entries : r.m.entries = bundle
  functions : r.m.functions = AssetBindings.all
  audit : Reviewed r.d r.m r.ticks r.s r.xs
  valid : Admitted files r.calls
  capture : CodeC10Capture.Capture r.d r.m r.ticks r.s r.xs r.calls
  normal : Normal names r.d.resolve (ops r) (r.calls.map service)
  fixed : ∀ e ∈ r.calls, Fixed lit e

variable {r : Run n α}

theorem aligned (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) :
    Aligned (fromModel r.d r.m r.ticks) (journal r.s r.xs) r.calls := by
  rw [← h.entries] at ok
  exact CodeC10Capture.alignment ok h.functions h.audit h.valid h.capture

theorem predict (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) :
    CodeC10Privacy.projected names (ops r)
      (rebuild lit ((ops r).map fun o => kind o.action) (domains r.calls)) =
      r.calls.map observed := by
  have a := aligned ok h
  unfold ops
  rw [← tags (recorded ok h.valid a),restore ok h.valid h.fixed]
  exact CodeC10Privacy.canonical ok h.valid a h.normal

def Disclosure (files : List Loaded) (bundle : List AssetAccess.Entry) :=
  ∀ {n : Nat} {α β : Type} {r : Run n α} {s : Run n β} {names : Names n} {lit : Literals},
    Checked files bundle names lit r → Checked files bundle names lit s →
    reader r.d.resolve = reader s.d.resolve →
    (r.calls.map observed = s.calls.map observed ↔ ops r = ops s ∧ domains r.calls = domains s.calls)

theorem disclosure (ok : CodeC10Coverage.Verified files bundle table) :
    Disclosure files bundle := by
  intro n α β r s names lit left right same
  exact CodeC10Exposure.exact ok left.valid right.valid (aligned ok left) (aligned ok right)
    same left.normal right.normal left.fixed right.fixed

end SoraSwap.CodeC10Exposure
