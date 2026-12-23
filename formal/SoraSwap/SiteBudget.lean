/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteBounds

/-!
A path-independent upper bound for an audited principal journal.
Charge a request once by its key and full request bytes. Every browser
request not yet committed retains its entire maximum in the budget.
-/
namespace SoraSwap.SiteBudget
open SourceBatch (Inputs)
open SourceReplay (requests Rebuilt)
open SiteCandidates (Context forget)
open RequestBook (book remaining)
open SignerTimeline (Population)
open MultiSigner (Step ledger invocations)
open AssetHistory (journal)
open Ledger (State Asset Action debit credit)

variable {n : Nat} {p : Population} {env : Inputs n} {s : State n}
  {xs l r : List (Step p n)}

theorem subset (split : xs = l ++ r) : book l ⊆ book xs := by
  intro t mem
  rw [book,BodyBook.membership] at mem
  rw [split,book,BodyBook.membership,MultiSigner.events,List.filterMap_append,List.filterMap_append]
  exact List.mem_append_left _ mem

theorem partition (ok : Rebuilt env s l) (split : xs = l ++ r)
    (e : Context n) (a : Asset) (m : Action n → Nat) :
    SiteBounds.total e a m (book xs) =
      SiteBounds.total e a m (requests s l) +
      SiteBounds.total e a m (remaining xs (requests s l)) := by
  obtain ⟨nd,seen⟩ := RequestBook.partition ok.unique (List.Subset.trans ok.seen (subset split))
  have once : (book xs).Nodup := BodyBook.once _
  have sum := Nat.le_antisymm
    (BodyBook.bounded _ _ (SiteBounds.value e a m) once (fun t h => (seen t).mpr h))
    (BodyBook.bounded _ _ _ nd (fun t h => (seen t).mp h))
  rw [List.map_append,List.sum_append] at sum
  exact sum

theorem reserved (ok : Rebuilt env s l) (split : xs = l ++ r) (a : Asset) (m : Action n → Nat) :
    AssetHistory.total a m (journal s (invocations l)) +
      SiteBounds.total (forget env) a m (remaining xs (requests s l)) ≤
      SiteBounds.total (forget env) a m (book xs) := by
  rw [partition ok split,← SourceBudget.exact ok]
  exact Nat.add_le_add_right (SiteBounds.upper ..) _

theorem wallet (ok : Rebuilt env s l) (split : xs = l ++ r) (a : Asset) (i : Fin n) :
    s.balance a i + AssetHistory.total a (credit i) (journal s (invocations l)) +
      SiteBounds.total (forget env) a (debit i) (remaining xs (requests s l)) ≤
    (ledger s l).balance a i + SiteBounds.total (forget env) a (debit i) (book xs) := by
  rw [← (AssetHistory.history s (invocations l) a).wallets i,Nat.add_assoc]
  exact Nat.add_le_add_left (reserved ok split a (debit i)) _

/-- The same upper bound works at every history cut and for any choice
    of site function supported by the independent audit. -/
theorem capped {d : PostedHistory.Policy n} {model : WriterAmounts.Model n}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}
    (ok : SourceAudit.Reviewed d model ticks s xs)
    (split : xs = l ++ r) (a : Asset) (i : Fin n) (limit : Nat)
    (cap : SiteBounds.total (forget (SourceAudit.fromModel d model ticks)) a (debit i)
      (book xs) ≤ limit) :
    AssetHistory.total a (debit i) (journal s (invocations l)) ≤ limit ∧
    s.balance a i + AssetHistory.total a (credit i) (journal s (invocations l)) ≤
      (ledger s l).balance a i + limit := by
  have run := SourceReplay.every ok split
  have paid := reserved run split a (debit i)
  have funded := wallet run split a i
  omega

end SoraSwap.SiteBudget
