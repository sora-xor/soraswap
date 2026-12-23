/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostLimits

/-!
The exact disclosure of principal effects. The authority, frame and
grant are visible in addition to the ledger journal and registration
domains. Pointers, private reader implementations and the identity of
the external sender behind a fixed active frame are unnecessary for
this projection. Gas and acceptance use fixed public pricing and policy.
-/
namespace SoraSwap.CodeC10HostPrivacy
open CodeC10HostQueue
open CodeC10HostBatch
open CodeC10HostFrame (Word)
open CodeC10HostAudit (recording)
open CodeC10Exposure (Checked Run Literals ops domains)
open CodeC10Events (service)
open CodeC10HostLimits (suffix)
open CodeC10Queue (Valid Catalog)
open CodePublicFrame (Names)

variable {n : Nat} {xs ys : List (Input n)} {os : List (Ledger.Op n)}

def stamps (xs : List (Input n)) := xs.map fun i => stamp i.origin

def registration (e : Effect n) : Option String :=
  match e.instruction with
  | .register _ d => some d
  | _ => none

def describe : List Stamp → List (Ledger.Op n) → List String → List (Effect n)
  | tag :: ts, o :: rest, ds =>
    let row := Effect.mk tag (issued o (ds.headD ""))
    let more := if o.action = .registerOnce then ds.tail else ds
    row :: describe ts rest more
  | _,_,_ => []

theorem identifier {i : Input n} {o : Ledger.Op n} {ρ : AssetInstruction.Resolution n}
    (h : CodePublicFrame.Matches ρ o (service i.event)) :
    CodeC10Exposure.domain (service i.event) = registration (effect i o) := by
  have reg := CodeC10HostQueue.domain (CodePublicFrame.read h).1
  have tag := h.1
  rcases o with ⟨asset,act⟩
  cases act with
  | registerOnce => exact reg rfl
  | mint | burn | transfer =>
    simp [CodeC10Exposure.domain,tag,AssetTrace.kind,registration,effect,issued]

theorem representation {ρ : AssetInstruction.Resolution n}
    (h : CodePublicLog.Recording ρ os ((xs.map Input.event).map service)) :
    let es := effects xs os
    es.map Effect.origin = stamps xs ∧
    es.filterMap registration = domains (xs.map Input.event) ∧
    describe (stamps xs) os (domains (xs.map Input.event)) = es := by
  induction xs generalizing os with
  | nil => cases h; exact ⟨rfl,rfl,rfl⟩
  | cons i xs ih =>
    cases h with
    | @cons o f os fs head rest =>
      obtain ⟨tags,ds,rows⟩ := ih rest
      have ids := identifier head
      have more : domains ((i :: xs).map Input.event) =
          (registration (effect i o)).toList ++ domains (xs.map Input.event) := by
        simp only [domains,List.map_cons,List.filterMap_cons,ids]
        cases registration (effect i o) <;> rfl
      change (effect i o :: effects xs os).map Effect.origin = stamp i.origin :: stamps xs ∧
        (effect i o :: effects xs os).filterMap registration = _ ∧
        describe (stamp i.origin :: stamps xs) (o :: os) _ = effect i o :: effects xs os
      rw [more,List.map_cons,tags]
      refine ⟨rfl,?_,?_⟩
      · rw [List.filterMap_cons,ds]
        cases registration (effect i o) <;> rfl
      · rcases o with ⟨asset,act⟩
        cases act <;> simp [describe,effect,registration,issued,rows]

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {r u : Run n Word} {names : Names n} {lit : Literals}
  {s t v w : State n} {fees price : Pricing n} {query other : Option Catalog}
  {gs hs : List Nat}

def SamePublic (r u : Run n Word) (xs ys : List (Input n)) :=
  stamps xs = stamps ys ∧ ops r = ops u ∧ domains r.calls = domains u.calls

theorem observable (ok : CodeC10Coverage.Verified files bundle table)
    (a : Checked files bundle names lit r) (b : Checked files bundle names lit u)
    (left : xs.map Input.event = r.calls) (right : ys.map Input.event = u.calls) :
    effects xs (ops r) = effects ys (ops u) ↔ SamePublic r u xs ys := by
  have l := recording ok a left
  have h := recording ok b right
  obtain ⟨lt,ld,lrow⟩ := representation l
  obtain ⟨rt,rd,rrow⟩ := representation h
  rw [left] at ld lrow
  rw [right] at rd rrow
  constructor
  · intro eq
    have proj := projects l
    rw [eq,projects h] at proj
    exact ⟨by rw [← lt,← rt,eq],Option.some.inj proj.symm,by rw [← ld,← rd,eq]⟩
  · rintro ⟨tags,operations,ds⟩
    rw [← lrow,← rrow,tags,operations,ds]

theorem appended (ok : CodeC10Coverage.Verified files bundle table)
    (a : Checked files bundle names lit r) (b : Checked files bundle names lit u)
    (left : xs.map Input.event = r.calls) (right : ys.map Input.event = u.calls)
    (l : prepared r.d.resolve xs) (h : prepared u.d.resolve ys)
    (sv : Valid change s.queued) (vv : Valid change v.queued)
    (first : run query fees s xs = some (t,gs)) (second : run other price v ys = some (w,hs)) :
    suffix s t = suffix v w ↔ SamePublic r u xs ys := by
  have refine : CodeC10HostAudit.Refinement files bundle := CodeC10HostAudit.refinement ok
  have x := (refine query fees a left l sv).2.2 _ _ first
  have y := (refine other price b right h vv).2.2 _ _ second
  rw [suffix,suffix,x.2.1,y.2.1,List.drop_left,List.drop_left]
  exact observable ok a b left right

/-- Includes simultaneous refusal. Both histories must supply the checked
captures and typed decoder premises, including for calls after refusal. -/
theorem independent (ok : CodeC10Coverage.Verified files bundle table)
    (a : Checked files bundle names lit r) (b : Checked files bundle names lit u)
    (left : xs.map Input.event = r.calls) (right : ys.map Input.event = u.calls)
    (l : prepared r.d.resolve xs) (h : prepared u.d.resolve ys)
    (sv : Valid change s.queued) (fixed : SamePublic r u xs ys) :
    run query fees s xs = run query fees s ys := by
  have refine : CodeC10HostAudit.Refinement files bundle := CodeC10HostAudit.refinement ok
  rw [(refine query fees a left l sv).1,(refine query fees b right h sv).1,
    (observable ok a b left right).mpr fixed]

end SoraSwap.CodeC10HostPrivacy
