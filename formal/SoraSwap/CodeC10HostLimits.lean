/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostAudit

/-!
A batch characterization independent of the host queue search. Forward
policy changes, per-instruction quotes and aggregate output counts suffice
to predict acceptance. The exact arithmetic assumes finite unsaturated
limits and a clean initial meter, including on the empty batch.
-/
namespace SoraSwap.CodeC10HostLimits
open CodeC10HostQueue
open CodeC10HostBatch
open CodeC10Queue (Catalog Queue Valid push applyOne)
open CodeC10Retention (Below Fits cost attempt)

variable {n : Nat}
def permitted : Option Catalog → List (Effect n) → Prop
  | _, [] => True
  | w, e :: es =>
    (∃ o, project e.instruction = some o ∧ allowed w o = true) ∧
    permitted (w.map fun base => applyOne change base e) es

def widths (fees : Pricing n) (es : List (Effect n)) :=
  es.map fun e => fees.size e.instruction

def quotes (fees : Pricing n) (es : List (Effect n)) :=
  es.mapM fun e => fees.gas e.instruction

def add (fees : Pricing n) (s : State n) (e : Effect n) : State n :=
  ⟨push change s.queued e,attempt fees.limit s.meter (fees.size e.instruction)⟩

def finish (fees : Pricing n) (s : State n) (es : List (Effect n)) := es.foldl (add fees) s

variable {s t : State n} {fees : Pricing n} {es : List (Effect n)} {gs : List Nat}
  {query : Option Catalog}

theorem advance (query : Option Catalog) (q : Queue (Effect n)) (e : Effect n) :
    world query (push change q e) =
      (world query q).map fun base => applyOne change base e := by
  cases query with
  | none => rfl
  | some base =>
    simp only [world,push,Option.map_some,CodeC10Queue.concat]
    rfl

theorem measured (fees : Pricing n) (s : State n) (es : List (Effect n)) :
    (finish fees s es).meter = CodeC10Retention.run fees.limit s.meter (widths fees es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (add fees s e)

theorem initially (clean : (finish fees s es).meter.refused = false) :
    s.meter.refused = false := by
  induction es generalizing s with
  | nil => exact clean
  | cons e es ih =>
    have next := ih (s := add fees s e) clean
    exact (CodeC10Retention.clean.mp next).1

theorem quote (fees : Pricing n) (e : Effect n) (es : List (Effect n)) :
    quotes fees (e :: es) = some gs ↔ ∃ g tail, fees.gas e.instruction = some g ∧
      quotes fees es = some tail ∧ gs = g :: tail := by
  simp [quotes,List.mapM_cons,Option.bind_eq_some_iff]
  constructor <;> rintro ⟨g,h,q,x,rfl⟩ <;> exact ⟨g,h,q,x,rfl⟩

theorem accepted (start : s.meter.refused = false) :
    stage query fees s es = some (t,gs) ↔
      permitted (world query s.queued) es ∧ quotes fees es = some gs ∧
      (finish fees s es).meter.refused = false ∧ t = finish fees s es := by
  induction es generalizing s gs with
  | nil => simp [stage,permitted,quotes,finish,start,eq_comm,and_comm]
  | cons e es ih =>
    rw [permitted,quote,show finish fees s (e::es) = finish fees (add fees s e) es from rfl]
    simp only [stage,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq]
    have worldEq : world query (add fees s e).queued =
        (world query s.queued).map fun base => applyOne change base e := advance _ _ _
    constructor
    · rintro ⟨_,g,h,_,tail,rest,rfl,rfl⟩
      obtain ⟨first,paid,clean,rfl⟩ := placed.mp h
      obtain ⟨more,paid',final,same⟩ := (ih (s := add fees s e) clean).mp rest
      rw [worldEq] at more
      exact ⟨⟨first,more⟩,⟨g,tail,paid,paid',rfl⟩,final,same⟩
    · rintro ⟨⟨first,more⟩,⟨g,tail,paid,paid',rfl⟩,final,same⟩
      have clean := initially final
      rw [← worldEq] at more
      exact ⟨_,g,placed.mpr ⟨first,paid,clean,rfl⟩,t,tail,
        (ih clean).mpr ⟨more,paid',final,same⟩,rfl,rfl⟩

open CodeC10Exposure (Checked Run Literals ops)

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n CodeC10HostFrame.Word}
  {xs : List (Input n)}

theorem accounted (verified : CodeC10HostAudit.Refinement files bundle)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (finite : Below fees.limit) (initial : Fits fees.limit s.meter.used)
    (start : s.meter.refused = false) :
    let es := effects xs (ops r)
    run query fees s xs = some (t,gs) ↔
      permitted (world query s.queued) es ∧ quotes fees es = some gs ∧
      (∃ ws, widths fees es = ws.map some ∧ Fits fees.limit (cost s.meter.used ws) ∧
        t.meter.used = cost s.meter.used ws) ∧ t = finish fees s es := by
  intro es
  rw [(verified query fees h events ready valid).1,accepted start]
  have exactCost := CodeC10Retention.total finite (s := s.meter) initial (widths fees es)
  rw [← measured] at exactCost
  constructor
  · rintro ⟨allowed,paid,clean,rfl⟩
    exact ⟨allowed,paid,(exactCost.mp clean).2,rfl⟩
  · rintro ⟨allowed,paid,enough,rfl⟩
    exact ⟨allowed,paid,exactCost.mpr ⟨start,enough⟩,rfl⟩

def suffix (s t : State n) := t.queued.items.drop s.queued.items.length

def replay (opening : Ledger.State n) (rows : List (Effect n)) :=
  (rows.mapM fun e => project e.instruction).bind (CodePublicLog.replay opening)

/-- Replaying the actual appended suffix recovers the entire ledger of
the checked history, including users and assets absent from the suffix. -/
theorem balances (verified : CodeC10HostAudit.Refinement files bundle)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (sent : run query fees s xs = some (t,gs)) :
    replay r.s (suffix s t) = some (MultiSigner.ledger r.s r.xs) := by
  obtain ⟨_,proj,post⟩ := verified query fees h events ready valid
  rw [replay,suffix,(post t gs sent).2.1,List.drop_left,proj,Option.bind_some]
  exact CodePublicLog.posted _ _

end SoraSwap.CodeC10HostLimits
