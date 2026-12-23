/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostBatch

/-!
Specialize the host queue semantics to captured, checked C10 executions.
The model describes contiguous principal calls. Rollback here restores
queued instructions and policy queries, with no claim of refunding gas.
-/
namespace SoraSwap.CodeC10HostAudit
open CodeC10HostFrame (Word)
open CodeC10HostQueue
open CodeC10HostBatch
open CodeC10Exposure (Checked Run Literals ops aligned)
open CodeC10Queue (Catalog Valid rollback lookup)
open CodeC10Policy (Loaded)
open CodePublicFrame (Names)

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {n : Nat} {names : Names n} {lit : Literals} {r : Run n Word} {xs : List (Input n)}

theorem recording (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls) :
    CodePublicLog.Recording r.d.resolve (ops r) ((xs.map Input.event).map CodeC10Events.service) := by
  rw [events]
  exact CodeC10Recording.recorded ok h.valid (aligned ok h)

def Refinement (files : List Loaded) (bundle : List AssetAccess.Entry) :=
  ∀ {n : Nat} {names : Names n} {lit : Literals} {r : Run n Word} {xs : List (Input n)}
    {s : State n} (query : Option Catalog) (fees : Pricing n),
    Checked files bundle names lit r → xs.map Input.event = r.calls →
    prepared r.d.resolve xs → Valid change s.queued →
    let es := effects xs (ops r)
    run query fees s xs = stage query fees s es ∧
    es.mapM (fun e => project e.instruction) = some (ops r) ∧
    ∀ t gs, run query fees s xs = some (t,gs) →
      Valid change t.queued ∧ t.queued.items = s.queued.items ++ es ∧ gs.length = es.length ∧
      let back := rollback t.queued s.queued.items.length
      back.items = s.queued.items ∧ Valid change back ∧
      ∀ base, lookup change base back = lookup change base s.queued

theorem refinement (ok : CodeC10Coverage.Verified files bundle table) :
    Refinement files bundle := by
  intro n names lit r xs s query fees h events ready valid es
  have log := recording ok h events
  have eq := same (query := query) (fees := fees) ok (by rw [events]; exact h.valid)
    ready log valid
  refine ⟨eq,projects log,?_⟩
  intro t gs complete
  rw [eq] at complete
  obtain ⟨v,items,count⟩ := ordered complete valid
  have pre : List.IsPrefix s.queued.items t.queued.items := ⟨es,items.symm⟩
  have undo := fun base => CodeC10Queue.restored (s := base) valid v pre
  have back := undo (fun _ => none)
  exact ⟨v,items,count,back.1,back.2.1,fun base => (undo base).2.2⟩

end SoraSwap.CodeC10HostAudit
