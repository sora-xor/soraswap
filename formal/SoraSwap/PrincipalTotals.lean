/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TicketLedger

/-! Connect each finite book to the committed wallet debits, mints,
burns and registrations. Every account and asset is quantified, even
when it never occurs in the supplied limits. -/
namespace SoraSwap.PrincipalTotals
open PrincipalLimits
open TicketLedger (Accounts spent expired cap)
open PostedHistory (Batch posted batch)
open MultiSigner (Step ledger invocations)
open SignerTimeline (Population)
open Ledger (State Asset)

open AssetHistory (journal total)

variable {n : Nat} {p : Population} {book unused : List (Ticket n)} {s : State n}
    {xs l r : List (Step p n)} {a : Asset} {i : Fin n} {u : Bucket n}

theorem postedTotal (s : State n) (xs : List (Step p n)) (u : Bucket n) :
    spent u (posted s xs) = total u.1 (metric u.2) (journal s (invocations xs)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | observe e =>
      cases e with
      | send j event => cases event <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change spent u ((EffectAudit.batches s (.invoke x :: SignerAudit.inputs rest)).map batch) =
        total _ _ (journal s (x.inv :: invocations rest))
      rw [EffectAudit.batches,journal]
      cases ran : Ledger.run x.inv.auth s x.inv.ops with
      | none => exact ih s
      | some t =>
        by_cases empty : x.inv.ops = []
        · simp only [empty,List.isEmpty_nil,ite_true,List.map_nil,List.nil_append]
          exact ih t
        · simp only [List.isEmpty_iff,empty,ite_false,List.map_cons]
          rw [show ((EffectAudit.batches t (SignerAudit.inputs rest)).map batch) = posted t rest from rfl,
            show spent u (batch x :: posted t rest) =
              cost u (batch x).ops + spent u (posted t rest) by simp [spent],ih]
          simp [batch,cost,total,List.sum_append,Function.comp_def]
          rfl

def Totals (book unused : List (Ticket n)) (s : State n) (xs : List (Step p n)) :=
  ∃ lines, Accounts p.verification book (posted s xs) unused lines ∧
    ∀ u, cap u book = total u.1 (metric u.2) (journal s (invocations xs)) +
      expired u lines + cap u unused

theorem exactTotals (pass : run p.verification book (posted s xs) = some unused) :
    Totals book unused s xs := by
  obtain ⟨lines,h⟩ := TicketLedger.assign pass
  exact ⟨lines,h,fun u => by rw [← postedTotal]; exact TicketLedger.reconcile h u⟩

theorem bounded (account : Totals book unused s xs) (u : Bucket n) :
    total u.1 (metric u.2) (journal s (invocations xs)) + cap u unused ≤ cap u book := by
  obtain ⟨lines,_,eq⟩ := account
  rw [eq u]
  omega

theorem missing (none : ∀ t ∈ book, u ∉ t.limits.map Prod.fst) : cap u book = 0 := by
  induction book with
  | nil => rfl
  | cons t ts ih =>
    have zero := PrincipalLimits.absent (none _ List.mem_cons_self)
    have tail := ih (fun x m => none x (List.mem_cons_of_mem _ m))
    simp only [cap,List.map_cons,List.sum_cons,zero,Nat.zero_add]
    exact tail

theorem untouched (account : Totals book unused s xs)
    (none : ∀ t ∈ book, u ∉ t.limits.map Prod.fst) :
    total u.1 (metric u.2) (journal s (invocations xs)) = 0 := by
  have le := bounded account u
  rw [missing none] at le
  omega

theorem wallet (h : Totals book unused s xs) (a : Asset) (i : Fin n) :
    s.balance a i + total a (Ledger.credit i) (journal s (invocations xs)) +
      cap (a,.debit i) unused ≤ (ledger s xs).balance a i + cap (a,.debit i) book := by
  rw [← (AssetHistory.history s (invocations xs) a).wallets i,Nat.add_assoc]
  exact Nat.add_le_add_left (bounded h (a,.debit i)) _

theorem unlisted (h : Totals book unused s xs)
    (none : ∀ t ∈ book, (a,Measure.debit i) ∉ t.limits.map Prod.fst) :
    (ledger s xs).balance a i =
      s.balance a i + total a (Ledger.credit i) (journal s (invocations xs)) := by
  have no : total a (Ledger.debit i) (journal s (invocations xs)) = 0 :=
    untouched (u := (a,.debit i)) h none
  rw [← (AssetHistory.history s (invocations xs) a).wallets i,no,Nat.add_zero]
  rfl

theorem supply (h : Totals book unused s xs) (a : Asset) :
    (ledger s xs).supply a + total a Ledger.destroyed (journal s (invocations xs)) +
        cap (a,.mint) unused ≤ s.supply a + cap (a,.mint) book ∧
    s.supply a + total a Ledger.issued (journal s (invocations xs)) +
        cap (a,.burn) unused ≤ (ledger s xs).supply a + cap (a,.burn) book := by
  have eq : (ledger s xs).supply a + total a Ledger.destroyed (journal s (invocations xs)) =
      s.supply a + total a Ledger.issued (journal s (invocations xs)) :=
    (AssetHistory.history s (invocations xs) a).supply
  constructor
  · rw [eq,Nat.add_assoc]
    exact Nat.add_le_add_left (bounded h (a,.mint)) _
  · rw [← eq,Nat.add_assoc]
    exact Nat.add_le_add_left (bounded h (a,.burn)) _

theorem registration (h : Totals book unused s xs) (a : Asset) :
    total a AssetHistory.registrations (journal s (invocations xs)) +
        cap (a,.register) unused ≤ cap (a,.register) book := by
  exact bounded h (a,.register)

theorem cut (pass : run p.verification book (posted s (l ++ r)) = some unused) :
    ∃ mid, run p.verification book (posted s l) = some mid ∧
      run p.verification mid (posted (ledger s l) r) = some unused ∧
      Totals book mid s l ∧ Totals mid unused (ledger s l) r := by
  rw [PostedHistory.append,TicketLedger.split] at pass
  obtain ⟨mid,first,second⟩ := pass
  exact ⟨mid,first,second,exactTotals first,exactTotals second⟩

end SoraSwap.PrincipalTotals
