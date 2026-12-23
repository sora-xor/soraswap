/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmBudget
import SoraSwap.RequestBook
import SoraSwap.WriterAudit

/-!
Apply the complete-request bound at every cut through a mixed pool
history. No caller-supplied numeric cap, per-wallet no-reuse premise or
exclusion of alternative witnesses is needed under the effect audit.
-/
namespace SoraSwap.DlmmAudit
open LiquidityPosted (Manager Ready State step)
open PostedHistory (Policy scan posted)
open WalletBounds (spent received)
open DlmmBudget (minimum cap)
open MultiSigner (Step ledger)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n} {start z : State n}
  {xs l r : List (Step p n)} {w : Fin n} {allow : EffectAudit.Permits n}

def Bounds (d : Policy n) (c : Manager n) (s : Ledger.State n) (w : Fin n)
    (side : Bool) (xs : List (Step p n)) : Prop :=
  let a := c.pool.market.asset side
  let budget := RequestBook.limit (cap d c w side) xs
  let owed := minimum d c s w side xs
  let paid := spent s w a xs
  let got := received s w a xs
  let closing := (ledger s xs).balance a w
  closing + paid = s.balance a w + got ∧
    paid ≤ budget ∧ owed ≤ got ∧ s.balance a w + owed ≤ closing + budget

theorem bounded (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (audit : EffectAudit.accept d.users start.ledger xs allow = true)
    (away : w ≠ c.pool.market.vault) (side : Bool) :
    Bounds d c start.ledger w side xs := by
  obtain ⟨paid,got⟩ := DlmmBudget.executed initial ok away side
  have less := Nat.le_trans paid (RequestBook.bounded audit w c.pool.market.asset (cap d c w side))
  have cash := WalletBounds.accounting start.ledger w (c.pool.market.asset side) xs
  exact ⟨cash,less,got,by omega⟩

theorem every (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (audit : EffectAudit.accept d.users start.ledger xs allow = true)
    (split : xs = l ++ r) :
    Ledger.Backed (ledger start.ledger l) ∧
    ∀ w, w ≠ c.pool.market.vault → ∀ side, Bounds d c start.ledger w side l := by
  subst xs
  obtain ⟨v,first,_,atCut⟩ := (LiquidityPosted.verified initial ok).every l r rfl
  exact ⟨atCut.accounting.1,fun _ away => bounded initial first (EffectAudit.accept_prefix audit) away⟩

end SoraSwap.DlmmAudit
