/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowJournal
import SoraSwap.CodeEscrowHistory

/-! The compiled dispatcher returns one admission decision per attempt.
Settled IDs stay closed across changes in caller, event or ledger policy. -/
namespace SoraSwap.CodeEscrowBatch
open CodePolicy (Loaded)
open CodeEscrowCommit (execute posted)
open CodeEscrowHistory (Attempt Local accepted key packets funded)
open Escrow (State Config Sound)
open EscrowExecution (Covered Separate reserved Context Call closing)
open Ledger (Asset)

variable {n : Nat}

def run (file : CodeImage.File) (c : Config n) : State n → List (Attempt n) → State n × List Bool
  | s,[] => (s,[])
  | s,a :: xs =>
    let out := execute file c a.ctx s a.id a.call
    let later := run file c ((out.map (·.state)).getD s) xs
    (later.1,out.isSome :: later.2)

variable {x : Loaded} {s : State n} {c : Config n} {xs : List (Attempt n)} {a : Attempt n}

theorem atKey (localBook : Local s) (i : Nat) : CodeEscrowCommit.Local s i := by
  intro r hit
  obtain ⟨_,_,kind⟩ := localBook i r hit
  rw [kind]
  rfl

theorem history (ok : CodeEscrowImage.Checked x) (localBook : Local s) :
    run x.file c s xs = CodeEscrowHistory.run c s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [run,posted ok (atKey localBook a.id),CodeEscrowHistory.run]
    cases h : EscrowExecution.Projection.execute .escrow c a.ctx s a.id a.call with
    | none => simp [ih localBook]
    | some out => simp [ih (CodeEscrowHistory.localStep localBook h)]

theorem custody (ok : CodeEscrowImage.Checked x) (localBook : Local s)
    (safe : Sound c s) (held : Covered c s) (distinct : Separate c s)
    (coin : Asset) (ids : List Nat) (unique : ids.Nodup) (all : ∀ item ∈ xs, item.id ∈ ids) :
    let t := (run x.file c s xs).1
    Sound c t ∧ t.ledger.supply = s.ledger.supply ∧ Covered c t ∧ Separate c t ∧
      t.ledger.balance coin c.custody + reserved s coin ids =
        s.ledger.balance coin c.custody + reserved t coin ids := by
  rw [history ok localBook]
  obtain ⟨proof,supply,cover,away⟩ := CodeEscrowHistory.protectedRun safe held distinct xs
  exact ⟨proof,supply,cover,away,CodeEscrowHistory.surplus localBook c xs coin ids unique all⟩

theorem user (ok : CodeEscrowImage.Checked x) (localBook : Local s)
    (coin : Asset) (who : Fin n) (away : who ≠ c.custody) :
    let result := run x.file c s xs
    let paid := accepted xs result.2
    (paid.map key).Nodup ∧ result.2.length = xs.length ∧
      result.1.ledger.balance coin who + funded coin who paid =
        s.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) (packets c result.1 paid) := by
  rw [history ok localBook]
  exact ⟨CodeEscrowHistory.unique c s xs,CodeEscrowHistory.length c s xs,
    CodeEscrowHistory.userBalance c s xs coin who away⟩

theorem final (ok : CodeEscrowImage.Checked x) (localBook : Local s)
    (hit : a ∈ accepted xs (run x.file c s xs).2) (close : closing a.call)
    (other : Context n) (action : Call n) :
    execute x.file c other (run x.file c s xs).1 a.id action = none := by
  rw [history ok localBook] at hit ⊢
  rw [posted ok (atKey (CodeEscrowHistory.localRun localBook c xs) a.id)]
  exact CodeEscrowHistory.final hit close other action

end SoraSwap.CodeEscrowBatch
