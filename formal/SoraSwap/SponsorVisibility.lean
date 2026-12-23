/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorBacking

/-! A projected vault observation includes the outcome, the updated
claim and both endpoint balances. Keep the actual host decision fixed,
even when it depends on additional private authorization inputs. -/
namespace SoraSwap.SponsorVisibility

open SponsorPayment (Store)
open SponsorMandate (Context Call accepts source target op)
open SponsorVault (execute current row write adjust)
open SponsorLocks (Agree Usage)

variable {n : Nat}

def balance (h : Context n) (c : Call) (s : Store n) (i : Fin n) :=
  s.ledger.balance (h.layout.index c.key.asset) i

def view (h : Context n) (c : Call) (s : Store n) :=
  (row (current s.book c),balance h c s (source h c.action),balance h c s (target h c.action))

def visible (h : Context n) (c : Call) (s : Store n) :=
  (execute h c s).map (view h c)

def moves (h : Context n) (c : Call) (s : Store n) :=
  h.authorize s.ledger (op h c) &&
    decide (s.ledger.policy (h.layout.index c.key.asset) ≠ Ledger.Policy.absent ∧
      0 < c.amount ∧ c.amount ≤ balance h c s (source h c.action))

def resulting (h : Context n) (c : Call) (s : Store n) (i : Fin n) :=
  balance h c s i - (if i = source h c.action then c.amount else 0) +
    (if i = target h c.action then c.amount else 0)

variable {h : Context n} {c : Call} {s u : Store n} {v : Usage}

theorem effects (ok : SponsorVault.Posted h c s u) (i : Fin n) :
    balance h c u i = resulting h c s i := by
  have funding := ((Ledger.exact_step ok.movement).2.1 i).1
  have amount := (SponsorBacking.physical ok c.key.asset i).1
  simp [op,Ledger.debit,SponsorBacking.quantity] at amount funding
  unfold resulting balance
  omega

theorem possible :
    (Ledger.step h.authorize s.ledger (op h c)).isSome = moves h c s := by
  unfold Ledger.step
  generalize eq : (h.authorize s.ledger (op h c) &&
    Ledger.allowed s.ledger (op h c).asset (op h c).action) = b
  change moves h c s = b at eq
  rw [eq]
  cases b <;> rfl

theorem projection (h : Context n) (c : Call) (s : Store n) :
    visible h c s =
      if accepts h c && moves h c s then
        (adjust h c (current s.book c)).map fun v =>
          (row v,resulting h c s (source h c.action),resulting h c s (target h c.action))
      else none := by
  rw [visible,← possible]
  cases e : execute h c s with
  | some u =>
    have ok := SponsorVault.paired.mp e
    simp [view,ok.permission,ok.movement,ok.claim,effects ok]
  | none =>
    simp only [Option.map_none]
    split
    · rename_i can
      obtain ⟨allowed,moved⟩ := Bool.and_eq_true_iff.mp can
      obtain ⟨next,move⟩ := Option.isSome_iff_exists.mp moved
      cases eq : adjust h c (current s.book c) with
      | none => rfl
      | some v =>
        have posted : SponsorVault.Posted h c s ⟨write s.book c v,next⟩ :=
          ⟨allowed,move,by simp [SponsorVault.written,eq],by simp [SponsorVault.written]⟩
        rw [SponsorVault.paired.mpr posted] at e
        contradiction
    · rfl

structure Same (h : Context n) (c : Call) (s u : Store n) (v : Usage) : Prop where
  usage : c.action = .withdraw → Agree c.key h.leases h.usage v
  vault : current s.book c = current u.book c
  auth : h.authorize s.ledger (op h c) = h.authorize u.ledger (op h c)
  policy : s.ledger.policy (h.layout.index c.key.asset) = u.ledger.policy (h.layout.index c.key.asset)
  fromSlot : balance h c s (source h c.action) = balance h c u (source h c.action)
  toSlot : balance h c s (target h c.action) = balance h c u (target h c.action)

theorem noninterference (same : Same h c s u v) :
    visible h c s = visible {h with usage := v} c u := by
  have adjustEq : adjust h c (current s.book c) =
      adjust {h with usage := v} c (current u.book c) := by
    rw [same.vault]
    cases act : c.action with
    | fund => simp [adjust,act]
    | withdraw =>
      have lock := SponsorLocks.unchanged (acc := 0) (same.usage act)
      simp [adjust,act,SponsorVault.release,SponsorLocks.locked,lock]
  rw [projection,projection,adjustEq]
  have grant : moves h c s = moves h c u := by
    rw [moves,moves,same.auth,same.policy,same.fromSlot]
  rw [grant]
  simp only [resulting,same.fromSlot,same.toSlot]
  rfl

end SoraSwap.SponsorVisibility
