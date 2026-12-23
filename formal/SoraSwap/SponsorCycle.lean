/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorBacking
import SoraSwap.SponsorHistory

/-! Posted vault operations and sponsored charges in chronological
order. The opening claims and every subsequent posting use the same
custody layout. A fee row may be a charge for a rejected transaction. -/
namespace SoraSwap.SponsorCycle

open SigningFiles (Bytes)
open SponsorMandate (Context Call)
open SponsorPayment (Store)
open SponsorHistory (Row)
open SponsorPool (Backed held liabilities)
open SponsorBacking (inside deposit payout)
open FeeLedger (Layout)

variable {n : Nat}

inductive Entry (n : Nat) where
  | vault (h : Context n) (c : Call)
  | fee (x : Row n)

def incoming (p a : Bytes) : Entry n → Nat
  | .vault _ c => if p = c.key.program then deposit c a else 0
  | .fee _ => 0

def outgoing (p a : Bytes) : Entry n → Nat
  | .vault _ c => if p = c.key.program then payout c a else 0
  | .fee x => SponsorHistory.byProgram p a x

def increment (p a : Bytes) (w : SponsorCapacity.Window) : Entry n → Nat
  | .vault .. => 0
  | .fee x => SponsorHistory.counted p a w x

def burn (a : Bytes) : Entry n → Nat
  | .vault .. => 0
  | .fee x => SponsorHistory.destroyed a x

def retained (a : Bytes) : Entry n → Nat
  | .vault h c => inside h (payout c a)
  | .fee x => SponsorPool.extra x.host.layout x.actual a

def assigned (a : Bytes) : Entry n → Nat
  | .vault h c => inside h (deposit c a)
  | .fee _ => 0

inductive Step (l : Layout n) (ps : List Bytes) : Store n → Entry n → Store n → Prop
  | vault {s u h c} : h.layout = l → c.key.program ∈ ps →
      SponsorVault.Posted h c s u → Step l ps s (.vault h c) u
  | fee {s u x} : SponsorHistory.Verified l ps s x u → Step l ps s (.fee x) u

inductive History (l : Layout n) (ps : List Bytes) : Store n → List (Entry n) → Store n → Prop
  | nil (s) : History l ps s [] s
  | cons {s u v x xs} : Step l ps s x u → History l ps u xs v → History l ps s (x :: xs) v

variable {l : Layout n} {ps : List Bytes} {s u : Store n} {x : Entry n} {xs : List (Entry n)}
  {r : Bytes → Nat}

theorem totals (ok : History l ps s xs u) (p a : Bytes) (w : SponsorCapacity.Window) :
    (u.book p a).vault + (xs.map (outgoing p a)).sum =
      (s.book p a).vault + (xs.map (incoming p a)).sum ∧
    (u.book p a).spent w = (s.book p a).spent w + (xs.map (increment p a w)).sum ∧
    u.ledger.supply (l.index a) + (xs.map (burn a)).sum = s.ledger.supply (l.index a) := by
  induction ok with
  | nil => simp
  | cons h _ ih =>
    cases h with
    | vault eq _ posted =>
      have claim := SponsorBacking.principal posted p a
      have count := congrFun (SponsorVault.counters posted p a) w
      have supply := (SponsorBacking.physical posted a l.gasPayer).2.1
      rw [eq] at supply
      simp only [List.map_cons,List.sum_cons,outgoing,incoming,increment,burn]
      omega
    | fee paid =>
      have claim := SponsorHistory.posting paid p a
      have count := SponsorHistory.counter paid p a w
      have supply := (FeeLedger.accounting paid.paid.movement a l.gasPayer).2
      rw [paid.layout] at supply
      simp only [List.map_cons,List.sum_cons,outgoing,incoming,increment,burn,SponsorHistory.destroyed]
      omega

theorem pool (ok : History l ps s xs u) (unique : ps.Nodup) (a : Bytes) :
    held l u a + liabilities ps s.book a + (xs.map (assigned a)).sum =
      held l s a + liabilities ps u.book a + (xs.map (retained a)).sum := by
  induction ok with
  | nil => simp
  | cons h _ ih =>
    cases h with
    | vault eq mem posted =>
      have claim := SponsorBacking.reconcile posted unique mem a
      rw [eq] at claim
      simp only [List.map_cons,List.sum_cons,assigned,retained]
      omega
    | fee paid =>
      have claim := SponsorPool.reconcile paid.paid unique paid.listed a
      simp only [List.map_cons,List.sum_cons,assigned,retained]
      rw [paid.layout] at claim ⊢
      omega

theorem solvent (ok : History l ps s xs u) (unique : ps.Nodup) :
    Backed l ps r u ↔ ∀ a,
      liabilities ps s.book a + r a + (xs.map (assigned a)).sum ≤
        held l s a + (xs.map (retained a)).sum := by
  constructor <;> intro h a <;>
    have eq := pool ok unique a <;> have bound := h a <;> omega

theorem supply (ok : History l ps s xs u) (start : Ledger.Backed s.ledger) :
    Ledger.Backed u.ledger := by
  induction ok with
  | nil => exact start
  | cons h _ ih =>
    cases h with
    | vault _ _ posted => exact ih (Ledger.preserves posted.movement start)
    | fee paid => exact ih (FeeLedger.backed paid.paid.movement start)

def Separate : Entry n → Prop
  | .vault h c => c.action = .fund →
      ∀ g, h.program c.key.program = some g → g.sponsor ≠ h.custody
  | .fee _ => True

theorem preserved (ok : History l ps s xs u) (unique : ps.Nodup)
    (separate : ∀ e ∈ xs, Separate e) (start : Backed l ps r s) :
    Backed l ps r u := by
  induction ok with
  | nil => exact start
  | @cons s mid v e es h _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp separate
    apply ih rest
    cases h with
    | vault eq mem posted =>
      rw [← eq] at start ⊢
      apply (SponsorBacking.criterion posted unique mem start).mpr
      intro act self
      exact (SponsorBacking.external_deposit posted act (first act) self).elim
    | fee paid =>
      rw [← paid.layout] at start ⊢
      exact SponsorPool.preserved paid.paid unique paid.listed start

end SoraSwap.SponsorCycle
