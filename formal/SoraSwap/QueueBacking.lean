/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueMixed

/-! Reconcile each slot against all direct reservations and, at the
custody slot, the entire program book. A pending sponsor reservation
is part of a program claim. Adding it again would overstate the debt. -/
namespace SoraSwap.QueueBacking

open SigningFiles (Bytes)
open QueueMixed (Entry Step Batch id hold direct credit publish)
open QueueStore (Store Valid release)
open QueueAuthority (key)
open QueueRows (total cost)
open SponsorPool (liabilities)
open FeeLedger (Layout)

variable {n : Nat}

def programs (l : Layout n) (ps : List Bytes) (b : SponsorPayment.Store n) (a : Bytes) (i : Fin n) :=
  if i = l.gasPayer then liabilities ps b.book a else 0

def required (l : Layout n) (ps : List Bytes) (s : Store) (b : SponsorPayment.Store n)
    (a : Bytes) (i : Fin n) :=
  total s.live (key a i) + programs l ps b a i

def gain (a : Bytes) (i : Fin n) (e : Entry n) :=
  cost (hold e) (key a i) - direct a i e + credit a i e

def Covers (l : Layout n) (ps : List Bytes) (s : Store) (b : SponsorPayment.Store n)
    (r : FeeFunding.Reserve n) :=
  ∀ a i, required l ps s b a i + r a i ≤ b.ledger.balance (l.index a) i

variable {l : Layout n} {ps : List Bytes} {s : Store} {b c : SponsorPayment.Store n}
    {e : Entry n} {xs ys : List (Entry n)} {r : FeeFunding.Reserve n}

theorem movement (ok : Step l ps s b e c) (unique : ps.Nodup) (a : Bytes) (i : Fin n) :
    c.ledger.balance (l.index a) i + programs l ps b a i + direct a i e =
      b.ledger.balance (l.index a) i + programs l ps c a i + credit a i e := by
  cases ok with
  | direct paid =>
    have law := (FeeLedger.accounting paid.movement a i).1
    rw [paid.assets] at law
    simp only [programs,direct,QueuePayers.spent,credit,QueuePayers.credit]
    omega
  | program _ verified =>
    have law := (FeeLedger.accounting verified.paid.movement a i).1
    have slot := verified.paid.slot
    have claims := SponsorPool.vaults verified.paid unique verified.listed a
    rw [verified.layout] at law slot
    rw [FeeLimits.gross] at claims
    simp only [credit,direct,programs,verified.layout]
    by_cases same : i = l.gasPayer
    · simp [FeeLedger.paid,FeeLedger.storage,← slot,same] at law ⊢
      omega
    · simp [FeeLedger.paid,FeeLedger.storage,← slot,same] at law ⊢
      omega

theorem released (ok : Step l ps s b e c) (valid : Valid s) (unique : ps.Nodup)
    (a : Bytes) (i : Fin n) :
    c.ledger.balance (l.index a) i + required l ps s b a i =
      b.ledger.balance (l.index a) i + required l ps (release s (id e)) c a i + gain a i e := by
  have eq := movement ok unique a i
  have used := QueueMixed.bound ok a i
  have retired := (QueueStore.returned valid (QueueMixed.lookup ok) (key a i)).1
  unfold required gain
  omega

theorem surplus (ok : Batch l ps s b xs c) (valid : Valid s) (unique : ps.Nodup)
    (a : Bytes) (i : Fin n) :
    c.ledger.balance (l.index a) i + required l ps s b a i =
      b.ledger.balance (l.index a) i + required l ps (publish s xs) c a i + (xs.map (gain a i)).sum := by
  induction ok with
  | nil => exact (Nat.add_zero _).symm
  | @cons s b mid c e xs step _ ih =>
    have first := released step valid unique a i
    have rest := ih (QueueStore.released valid _)
    rw [show publish s (e :: xs) = publish (release s (id e)) xs from rfl,
      List.map_cons,List.sum_cons]
    omega

theorem exact (ok : Batch l ps s b xs c) (valid : Valid s) (unique : ps.Nodup)
    (a : Bytes) (i : Fin n) (reserve : Nat) :
    required l ps (publish s xs) c a i + reserve ≤ c.ledger.balance (l.index a) i ↔
      required l ps s b a i + reserve ≤ b.ledger.balance (l.index a) i + (xs.map (gain a i)).sum := by
  have eq := surplus ok valid unique a i
  omega

theorem preserved (ok : Batch l ps s b xs c) (valid : Valid s) (unique : ps.Nodup)
    (start : Covers l ps s b r) : Covers l ps (publish s xs) c r := by
  intro a i
  rw [exact ok valid unique]
  exact Nat.le_add_right_of_le (start a i)

theorem every_prefix (ok : Batch l ps s b (xs ++ ys) c) (valid : Valid s) (unique : ps.Nodup)
    (start : Covers l ps s b r) :
    ∃ mid, Batch l ps s b xs mid ∧ Batch l ps (publish s xs) mid ys c ∧
      Valid (publish s xs) ∧ Covers l ps (publish s xs) mid r := by
  obtain ⟨mid,first,rest⟩ := QueueMixed.split ok
  exact ⟨mid,first,rest,(QueueLifecycle.sweep valid _).1,preserved first valid unique start⟩

end SoraSwap.QueueBacking
