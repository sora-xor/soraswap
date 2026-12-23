/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentJournal
import SoraSwap.CodeIntentScale
import SoraSwap.CodeIntentDeployment

/-! The compiled dispatcher returns one admission decision per attempt.
Settled IDs stay closed across changes in caller, slot or ledger policy. -/
namespace SoraSwap.CodeIntentBatch
open CodePolicy (Loaded)
open CodeIntentSelect (Registry Consistent)
open CodeIntentScale (digits safeRun enforce Fits registry)
open CodeIntentCommit (execute posted)
open CodeIntentHistory (Attempt Local accepted key packets funded)
open Escrow (State Config Sound)
open EscrowExecution (Covered Separate reserved Context Call closing)
open Ledger (Asset)

variable {n : Nat}

def run (file : CodeImage.File) (m : Registry) (c : Config n) : State n → List (Attempt n) → State n × List Bool
  | s,[] => (s,[])
  | s,a :: xs =>
    let out := execute file m c a.ctx s a.id a.call
    let later := run file m c ((out.map (·.state)).getD s) xs
    (later.1,out.isSome :: later.2)

variable {x : Loaded} {m : Registry} {s : State n} {c : Config n} {xs : List (Attempt n)} {a : Attempt n}

theorem history (ok : CodeIntentImage.Checked x) (reg : Consistent m c) (localBook : Local s) :
    run x.file m c s xs = CodeIntentHistory.run c s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [run,posted ok reg localBook,CodeIntentHistory.run]
    cases h : EscrowExecution.Projection.execute .router c a.ctx s a.id a.call with
    | none => simp [ih localBook]
    | some out => simp [ih (CodeIntentHistory.localStep localBook h)]

theorem custody (ok : CodeIntentImage.Checked x) (reg : Consistent m c) (localBook : Local s)
    (safe : Sound c s) (held : Covered c s) (distinct : Separate c s)
    (coin : Asset) (ids : List Nat) (unique : ids.Nodup) (all : ∀ item ∈ xs, item.id ∈ ids) :
    let t := (run x.file m c s xs).1
    Sound c t ∧ t.ledger.supply = s.ledger.supply ∧ Covered c t ∧ Separate c t ∧
      t.ledger.balance coin c.custody + reserved s coin ids =
        s.ledger.balance coin c.custody + reserved t coin ids := by
  rw [history ok reg localBook]
  obtain ⟨proof,supply,cover,away⟩ := CodeIntentHistory.protectedRun safe held distinct xs
  exact ⟨proof,supply,cover,away,CodeIntentHistory.surplus safe distinct xs coin ids unique all⟩

theorem user (ok : CodeIntentImage.Checked x) (reg : Consistent m c) (localBook : Local s)
    (coin : Asset) (who : Fin n) (away : who ≠ c.custody) :
    let result := run x.file m c s xs
    let paid := accepted xs result.2
    (paid.map key).Nodup ∧ result.2.length = xs.length ∧
      result.1.ledger.balance coin who + funded result.1 coin who paid =
        s.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) (packets c result.1 paid) := by
  rw [history ok reg localBook]
  exact ⟨CodeIntentHistory.unique c s xs,CodeIntentHistory.length c s xs,
    CodeIntentHistory.userBalance c s xs coin who away⟩

theorem final (ok : CodeIntentImage.Checked x) (reg : Consistent m c) (localBook : Local s)
    (hit : a ∈ accepted xs (run x.file m c s xs).2) (close : closing a.call)
    (other : Context n) (action : Call n) :
    execute x.file m c other (run x.file m c s xs).1 a.id action = none := by
  rw [history ok reg localBook] at hit ⊢
  rw [posted ok reg (CodeIntentHistory.localRun localBook c xs)]
  exact CodeIntentHistory.final hit close other action

theorem aligned (ok : CodeIntentImage.Checked x) (reg : Consistent m c) (localBook : Local s)
    (sound : Sound c s) (safe : LedgerScale.Safe (digits m) s.ledger) :
    let result := run x.file m c s xs
    run x.file m c s (xs.map (enforce (digits m))) = result ∧
    LedgerScale.Safe (digits m) result.1.ledger ∧
    Fits (digits m) (packets c result.1 (accepted xs result.2)) := by
  simp only [history ok reg localBook]
  exact safeRun (registry reg) safe sound localBook xs

end SoraSwap.CodeIntentBatch
