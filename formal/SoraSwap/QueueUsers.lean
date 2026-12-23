/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueBudget
import SoraSwap.QueueConsent

/-! Aggregate the direct debit across every balance partition owned by
one signer. Allow direct payments and sponsorship to share a custody
owner. The total signed allowance is counted once per transaction. -/
namespace SoraSwap.QueueUsers

open SigningFiles (Bytes)
open QueueMixed (Entry Step Batch direct credit)
open QueueConsent (Table Wire Matches limit)
open FeeOwner (sum balance)
open FeeLedger (Layout)
open SponsorPool (liabilities)

variable {n : Nat}

def claims (l : Layout n) (ps : List Bytes) (who a : Bytes) (s : SponsorPayment.Store n) :=
  if l.owner l.gasPayer = who then liabilities ps s.book a else 0

def charge (l : Layout n) (who a : Bytes) (e : Entry n) :=
  sum l who fun i => direct a i e

def income (l : Layout n) (who a : Bytes) (e : Entry n) :=
  sum l who fun i => credit a i e

variable {l : Layout n} {ps : List Bytes} {s : QueueStore.Store} {b c : SponsorPayment.Store n}
    {e : Entry n} {xs : List (Entry n)} {book : Table} {rank : Wire → Nat}

theorem zero (l : Layout n) (who : Bytes) : sum l who (fun _ => 0) = 0 := by
  have h := FeeOwner.plus l who (fun _ => 0) (fun _ => 0)
  simp at h
  exact h

theorem ledger (ok : Step l ps s b e c) (unique : ps.Nodup) (who a : Bytes) :
    balance l who c.ledger a + claims l ps who a b + charge l who a e =
      balance l who b.ledger a + claims l ps who a c + income l who a e := by
  have eq := congrArg (sum l who) (funext fun i => QueueBacking.movement ok unique a i)
  simp only [FeeOwner.plus,QueueBacking.programs,FeeOwner.one] at eq
  exact eq

theorem account {x : QueuePayers.Row n} {u : Ledger.State n}
    (ok : QueuePayers.Paid l s b.ledger x u) (who a : Bytes) :
    charge l who a (.direct x) =
      if x.who = who then ManifestFees.total a (FeeLimits.charges x.actual) else 0 := by
  by_cases same : x.who = who
  · subst who
    have eq := FeeOwner.debits ok.owned a x.actual
    simp only [FeeLedger.storage,Nat.zero_add] at eq
    unfold charge
    rw [ite_eq_left rfl,← eq]
    simp only [sum,direct,QueuePayers.spent,ok.owners]
  · have away : (fun i => if l.owner i = who then direct a i (.direct x) else 0) =
        (fun _ => 0) := by
      funext i
      split
      · rename_i own
        exact QueuePayers.payer ok a i (fun h => same (h.symm.trans own))
      · rfl
    simp only [charge,sum,away,ite_eq_right same]
    simpa [sum] using zero l who

theorem signed (ok : Step l ps s b e c) (check : Matches rank book e) (who a : Bytes) :
    charge l who a e ≤ limit book who a e := by
  cases ok with
  | @direct x _ paid =>
    rw [account (b := b) paid,QueueConsent.visible check]
    split
    · have auth : ManifestFees.Canonical x.intent.limits := (QueueConsent.payer check.2).2
      have ceiling := FeeLimits.bounded auth paid.ceiling a
      have used := FeeLimits.bounded (FeeDraft.ordered x.quote) paid.covered a
      rw [SponsorAdmission.totals] at used
      exact Nat.le_trans used ceiling
    · exact Nat.le_refl _
  | program => exact Nat.le_of_eq (zero l who)

theorem statement (ok : Batch l ps s b xs c) (unique : ps.Nodup)
    (check : ∀ x ∈ xs, Matches rank book x) (who a : Bytes) :
    balance l who c.ledger a + claims l ps who a b + (xs.map (charge l who a)).sum =
      balance l who b.ledger a + claims l ps who a c + (xs.map (income l who a)).sum ∧
    (xs.map (charge l who a)).sum ≤ (xs.map (limit book who a)).sum ∧
    (xs.map QueueMixed.id).Nodup := by
  refine ⟨?_,?_,QueueMixed.distinct ok⟩
  · induction ok with
    | nil => simp
    | cons step _ ih =>
      have eq := ledger step unique who a
      have tail := ih (fun _ mem => check _ (List.mem_cons_of_mem _ mem))
      simp only [List.map_cons,List.sum_cons]
      omega
  · induction ok with
    | nil => exact Nat.le_refl _
    | cons step _ ih =>
      exact Nat.add_le_add (signed step (check _ List.mem_cons_self) who a)
        (ih (fun _ mem => check _ (List.mem_cons_of_mem _ mem)))

theorem protected_balance (ok : Batch l ps s b xs c) (unique : ps.Nodup)
    (check : ∀ x ∈ xs, Matches rank book x) {who : Bytes} (other : l.owner l.gasPayer ≠ who) (a : Bytes) :
    balance l who b.ledger a + (xs.map (income l who a)).sum ≤
      balance l who c.ledger a + (xs.map (limit book who a)).sum := by
  obtain ⟨eq,le,_⟩ := statement ok unique check who a
  simp [claims,other] at eq
  omega

end SoraSwap.QueueUsers
