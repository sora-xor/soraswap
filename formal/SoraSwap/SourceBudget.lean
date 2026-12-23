/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceReplay

/-!
A request-based accounting identity for each asset, wallet and principal
metric. The estimator uses the complete request, including its credential,
clock and nonce. Unquoted requests contribute zero. No posted payment can
be unquoted. Refused calls do not subtract from any gross debit.
-/
namespace SoraSwap.SourceBudget
open SourceBatch (Inputs predict)
open SourceReplay (Rebuilt requests)
open SourceAudit (calculate reconstruct)
open Ledger (Action Asset State)
open MultiSigner (Step ledger invocations)
open SignerTimeline (Population)
open PostedHistory (Batch posted)
open RequestBook (Ticket book remaining)
open AssetHistory (journal total)

variable {n : Nat} {p : Population} {env : Inputs n} {s : State n} {xs : List (Step p n)}
  {bs : List (Batch n)} {ks : List Ticket}

def value (env : Inputs n) (a : Asset) (metric : Action n → Nat) (k : Ticket) : Nat :=
  Accounting.sumFor a metric ((predict env k.1 k.2).getD [])

def amount (env : Inputs n) (a : Asset) (metric : Action n → Nat) (ks : List Ticket) :=
  (ks.map (value env a metric)).sum

theorem computed (ok : reconstruct env ks = some bs) (a : Asset) (metric : Action n → Nat) :
    amount env a metric ks = Accounting.sumFor a metric (bs.flatMap Batch.ops) := by
  unfold reconstruct at ok
  induction ks generalizing bs with
  | nil => cases ok; rfl
  | cons key rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,one,later⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,more,result⟩ := Option.bind_eq_some_iff.mp later
    cases result
    obtain ⟨t,_,next⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨ops,price,hit⟩ := Option.bind_eq_some_iff.mp next
    cases hit
    have tailSum := ih more
    simp only [amount,value,price,Option.getD_some,List.map_cons,List.sum_cons,
      List.flatMap_cons,Accounting.sumFor,List.map_append,List.sum_append] at tailSum ⊢
    rw [tailSum]

theorem exact (ok : Rebuilt env s xs) (a : Asset) (metric : Action n → Nat) :
    amount env a metric (requests s xs) = total a metric (journal s (invocations xs)) := by
  rw [computed ok.exactBatches,SourceReplay.projection]
  simp [Accounting.sumFor,total,Function.comp_def]

theorem split (ok : Rebuilt env s xs) (a : Asset) (metric : Action n → Nat) :
    amount env a metric (book xs) =
      amount env a metric (requests s xs) +
      amount env a metric (remaining xs (requests s xs)) := by
  obtain ⟨unique,mem⟩ := RequestBook.partition ok.unique ok.seen
  have once : (book xs).Nodup := BodyBook.once _
  have eq := Nat.le_antisymm
    (BodyBook.bounded _ _ (value env a metric) once (fun t h => (mem t).mpr h))
    (BodyBook.bounded _ _ _ unique (fun t h => (mem t).mp h))
  rw [List.map_append,List.sum_append] at eq
  exact eq

theorem bounded (ok : Rebuilt env s xs) (a : Asset) (metric : Action n → Nat) :
    total a metric (journal s (invocations xs)) ≤ amount env a metric (book xs) := by
  rw [split ok,exact ok]
  exact Nat.le_add_right _ _

def Balances (env : Inputs n) (s : State n) (xs : List (Step p n)) (a : Asset) :=
  let z := ledger s xs
  let actual := fun metric => amount env a metric (requests s xs)
  let limit := fun metric => amount env a metric (book xs)
  (∀ w, z.balance a w + actual (Ledger.debit w) = s.balance a w + actual (Ledger.credit w) ∧
    s.balance a w + actual (Ledger.credit w) ≤ z.balance a w + limit (Ledger.debit w)) ∧
  z.supply a + actual Ledger.destroyed = s.supply a + actual Ledger.issued ∧
  AssetHistory.canRegister (z.policy a) + actual AssetHistory.registrations =
    AssetHistory.canRegister (s.policy a) ∧
  (z.policy a = .unlimited ↔ s.policy a = .unlimited) ∧
  (s.policy a ≠ .unlimited → AssetHistory.canIssueOnce (z.policy a) + actual AssetHistory.mints =
    AssetHistory.canIssueOnce (s.policy a))

theorem balances (ok : Rebuilt env s xs) (a : Asset) : Balances env s xs a := by
  have h := AssetHistory.history s (invocations xs) a
  simp only [Balances,exact ok]
  refine ⟨?_,h.supply,h.registration,h.unlimited,h.issuance⟩
  intro w
  refine ⟨h.wallets w,?_⟩
  rw [← h.wallets w]
  exact Nat.add_le_add_left (bounded ok a (Ledger.debit w)) _

end SoraSwap.SourceBudget
