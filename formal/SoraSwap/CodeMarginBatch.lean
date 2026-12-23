/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginCommit
import SoraSwap.CodeMarginScale

/-! The presence of optional cells affects the selected log. Any
sequence of these tags gives the same committed economics. -/
namespace SoraSwap.CodeMarginBatch
open CodeMarginCommit (Presence execute posted)
open CodeMarginHistory (Attempt accepted journal Precise free released locks)
open MarginExecution (Config State Sound Owners outstanding counted)
open MarginExecution.Projection (valid)
open CodePolicy (Loaded)

variable {n m : Nat}

abbrev Tags (n m : Nat) := State n m → Attempt n m → Presence

def run (file : CodeImage.File) (tags : Tags n m) (c : Config n) :
    State n m → List (Attempt n m) → State n m × List Bool × List (Ledger.Op n)
  | s,[] => (s,[],[])
  | s,a :: xs =>
    let result := execute file (tags s a) c s a
    let tail := run file tags c (result.getD s) xs
    (tail.1,result.isSome :: tail.2.1,posted file (tags s a) c s a ++ tail.2.2)

variable {x : Loaded} {c : Config n} {s t : State n m} {a : Attempt n m}
  {xs : List (Attempt n m)} {tags : Tags n m}

theorem exactRun (ok : CodeMarginImage.Checked x) (tags : Tags n m)
    (c : Config n) (s : State n m) (xs : List (Attempt n m)) :
    run x.file tags c s xs =
      ((CodeMarginHistory.run c s xs).1,(CodeMarginHistory.run c s xs).2,journal c s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [run,CodeMarginHistory.run,journal,CodeMarginCommit.applied ok,CodeMarginCommit.packets ok,ih]
    rfl

theorem funded (ok : CodeMarginImage.Checked x) (cfg : valid c) (safe : Sound c s)
    (precise : ∀ a ∈ xs, Precise c a) :
    let t := (run x.file tags c s xs).1
    Sound c t ∧ Owners s t ∧ t.ledger.supply = s.ledger.supply ∧
      t.ledger.balance c.asset c.vault = outstanding t.account + free c s + released c s xs := by
  rw [exactRun ok]
  obtain ⟨sound,supply,owners⟩ := CodeMarginHistory.accounting cfg safe precise
  exact ⟨sound,owners,supply,CodeMarginHistory.custody cfg safe precise⟩

theorem wallet (ok : CodeMarginImage.Checked x) (coin : Ledger.Asset) (i : Fin n) :
    let (t,_,ops) := run x.file tags c s xs
    t.ledger.balance coin i + Accounting.sumFor coin (Ledger.debit i) ops =
      s.ledger.balance coin i + Accounting.sumFor coin (Ledger.credit i) ops := by
  rw [exactRun ok]
  exact CodeMarginHistory.wallet c s xs coin i

theorem replay (ok : CodeMarginImage.Checked x) :
    let (t,bits,ops) := run x.file tags c s xs
    let log := CodeMarginHistory.batches c s xs
    CodeMarginHistory.replay s.ledger log = some t.ledger ∧ log.map Prod.fst = xs.map Attempt.auth ∧
      log.flatMap Prod.snd = ops ∧
      ∀ a ∈ accepted xs bits, a.granted (CodeMarginHistory.role a.method) = true := by
  rw [exactRun ok]
  obtain ⟨paid,policies,entries⟩ := CodeMarginHistory.replayExact c s xs
  exact ⟨paid,policies,entries,CodeMarginHistory.grants c s xs⟩

theorem checkedRun (ok : CodeMarginImage.Checked x) {sc : Ledger.Asset → Nat}
    (cfg : valid c) (unit : c.tick = LedgerScale.tick sc c.asset)
    (safe : LedgerScale.Safe sc s.ledger) (sound : Sound c s) :
    let (t,_,ops) := run x.file tags c s (xs.map (CodeMarginScale.enforce sc))
    Sound c t ∧ LedgerScale.Safe sc t.ledger ∧ t.ledger.supply = s.ledger.supply ∧ Owners s t ∧
      CodeMarginScale.Fits sc ops ∧ LedgerScale.AtScale (sc c.asset) (outstanding t.account) ∧
      LedgerScale.AtScale (sc c.asset) (free c t) ∧
      ∀ i, LedgerScale.AtScale (sc c.asset) (counted (t.account i)) := by
  rw [exactRun ok]
  exact CodeMarginScale.checkedRun cfg unit safe sound xs

theorem noReplay (ok : CodeMarginImage.Checked x) (cfg : valid c) (safe : Sound c s)
    (meth : a.method = .account .liquidate) (hit : execute x.file (tags s a) c s a = some t)
    (precision : ∀ b ∈ xs, Precise c b)
    (unlocked : ∀ b ∈ accepted xs (run x.file tags c t xs).2.1, locks a.id b = false)
    (b : Attempt n m) (again : b.method = .account .liquidate) (same : b.id = a.id) :
    let u := (run x.file tags c t xs).1
    execute x.file (tags u b) c u b = none := by
  rw [CodeMarginCommit.applied ok] at hit
  rw [exactRun ok] at unlocked ⊢
  dsimp only
  rw [CodeMarginCommit.applied ok]
  exact CodeMarginHistory.noReplay cfg safe meth hit precision unlocked b again same

end SoraSwap.CodeMarginBatch
