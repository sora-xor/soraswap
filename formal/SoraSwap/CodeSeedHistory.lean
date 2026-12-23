/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedCommit

/-! The history checker recomputes both the journal and executor fields.
It reuses the sale and DLMM choices. Host authorization of the individual
operations is recovered separately from actual accepted invocations. -/
namespace SoraSwap.CodeSeedHistory
open CodePolicy (Loaded)
open SeedPosted (Manager State)
open PostedHistory (Batch Policy scan lookup)
open CodeImage (File)
open CodeSeedCommit (replay exactCall)

variable {n : Nat}

def step (file : File) (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) :
    Option (State n) := do
  let a ← lookup d b
  let r ← SeedPosted.route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← SeedPosted.read c a.ticket r
  let choice ← SeedPosted.plan c s actor (c.now a.ticket) i
  if a.ticket.address = c.address ∧ r.mode = c.mode ∧ c.assetOps a.ticket = true ∧
      SeedPosted.enabled c ∧ s.slot ≤ c.now a.ticket then
    let result ← replay file c s actor (c.now a.ticket) i (fun _ _ => true) choice.val.1
    if b.ops = result.1 ∧ b.ops ≠ [] then return result.2 else none
  else none

variable {x : Loaded} (h : CodeSeedImage.Checked x)

include h

theorem simulate (d : Policy n) (c : Manager n) : step x.file d c = SeedPosted.step d c := by
  funext s b
  unfold step SeedPosted.step
  simp only [Option.bind_eq_bind]
  congr 1
  funext a
  congr 1
  funext r
  congr 1
  funext actor
  congr 1
  funext i
  congr 1
  funext choice
  obtain ⟨⟨next,ops⟩,chosen⟩ := choice
  dsimp only
  split
  · rename_i ok
    rw [exactCall h ok.2.2.2.1 chosen]
    simp only [ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2,true_and]
    by_cases matchOps : b.ops = ops
    · rw [matchOps]
      cases Ledger.run (fun _ _ => true) s.ledger ops <;> simp
    · cases Ledger.run (fun _ _ => true) s.ledger ops <;> simp [matchOps]
  · split
    · grind
    · rfl

theorem history (d : Policy n) (c : Manager n) (s : State n) (bs : List (Batch n)) :
    scan (step x.file d c) s bs = scan (SeedPosted.step d c) s bs := by
  rw [simulate h]

end SoraSwap.CodeSeedHistory
