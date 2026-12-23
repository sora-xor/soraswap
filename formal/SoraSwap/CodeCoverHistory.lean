/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverGate

/-! Run the compiled asset paths over the posted batches in order.
The batch scan omits the invocation's host grants. The release theorem
recovers the actual ledger admission for every journal row separately. -/
namespace SoraSwap.CodeCoverHistory
open CodeCoverInputs (Definition Accurate)
open CodePolicy (Loaded)
open CoverExecution (State)
open CoverPosted (Manager)
open CodeImage (File)
open CoverScan (Table Dense Indexed)
open PostedHistory (Batch Policy scan lookup)

variable {n : Nat}

abbrev Snapshot (n : Nat) := State n × Table
def Coherent (s : Snapshot n) := Dense s.2 ∧ Indexed s.2 s.1

def step (file : File) (g : Definition) (d : Policy n) (c : Manager n)
    (s : Snapshot n) (batch : Batch n) : Option (Snapshot n) := do
  let a ← lookup d batch
  let r ← CoverPosted.route batch.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← CoverPosted.read d.resolve a.ticket r
  let out ← CodeCoverRuntime.run file g c.config c.controls (fun _ _ => true)
    s.1 s.2 actor (c.now a.ticket) i
  if a.ticket.address = c.address ∧ batch.ops = [out.payment] then
    return (out.after,out.table)
  else none

variable {image : Loaded} {g : Definition} {d : Policy n} {c : Manager n}
  {s t : Snapshot n} {batch : Batch n} {batches : List (Batch n)}
  (h : CodeCoverImage.Checked image) (acc : Accurate g c.config)
include h acc

theorem simulate (ok : Coherent s) (d : Policy n) (batch : Batch n) :
    (step image.file g d c s batch).map Prod.fst = CoverPosted.step d c s.1 batch ∧
    ∀ t, step image.file g d c s batch = some t → Coherent t := by
  unfold step CoverPosted.step
  cases lookup d batch with
  | none => simp
  | some a =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases CoverPosted.route batch.name with
    | none => simp
    | some r =>
      simp only [Option.bind_some]
      cases d.resolve.account (d.users a.ticket.key).account with
      | none => simp
      | some actor =>
        simp only [Option.bind_some]
        cases CoverPosted.read d.resolve a.ticket r with
        | none => simp
        | some i =>
          simp only [Option.bind_some,
            CodeCoverCommit.exactCall h acc ok.1 ok.2,CodeCoverCommit.expected]
          cases CoverPosted.transfer c.config s.1 actor i with
          | none => simp
          | some op =>
            simp only [Option.bind_some]
            cases exec : CoverExecution.Projection.execute c.config c.controls (fun _ _ => true)
              s.1 actor (c.now a.ticket) i with
            | none => simp
            | some v =>
              simp only [Option.map_some,Option.bind_some,CodeCoverCommit.record,Option.pure_def]
              split
              · exact ⟨rfl,fun _ eq => Option.some.inj eq ▸ CodeCoverLive.preserved ok.1 ok.2 exec⟩
              · simp

theorem replay (ok : Coherent s) (d : Policy n) (batches : List (Batch n)) :
    (scan (step image.file g d c) s batches).map Prod.fst =
      scan (CoverPosted.step d c) s.1 batches ∧
    ∀ t, scan (step image.file g d c) s batches = some t → Coherent t := by
  induction batches generalizing s with
  | nil =>
    refine ⟨rfl,fun t eq => ?_⟩
    cases eq
    exact ok
  | cons batch tail ih =>
    obtain ⟨same,keeps⟩ := simulate h acc ok d batch
    rw [scan,scan,← same]
    cases hit : step image.file g d c s batch with
    | none => simp
    | some u => exact ih (keeps u hit)

theorem matchesScan (ok : Coherent s) {v : State n} :
    scan (CoverPosted.step d c) s.1 batches = some v ↔
    ∃ b, scan (step image.file g d c) s batches = some (v,b) ∧ Dense b ∧ Indexed b v := by
  obtain ⟨eq,keeps⟩ := replay h acc ok d batches
  rw [← eq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨u,b⟩,ran,rfl⟩
    exact ⟨b,ran,keeps _ ran⟩
  · rintro ⟨b,ran,_⟩
    exact ⟨_,ran,rfl⟩

end SoraSwap.CodeCoverHistory
