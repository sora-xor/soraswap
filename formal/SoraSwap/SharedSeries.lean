/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedBudget

/-!
Concatenate authorized intervals while changing approval books, prices
and controls. The first source of a signature need not belong to the
interval containing the debit. Re-establish the bound for the entire
history, counting each distinct allowance once across all intervals.
-/
namespace SoraSwap.SharedSeries

open MultiSigner (Step Call ledger events invocations)
open PostedHistory (posted Batch)
open SharedSafety (Released Secure Coherent Aligned Earliest)
open SharedBudget (gross selected debit cap Within)
open SignerTimeline (Population Event)
open SharedObserver (Before)
open CanonicalRequest (Request Accepted signed)
open Ledger (State Asset)
open SigningBoundary (Seed)

variable {n : Nat} {p : Population} {s t : State n}
  {xs ys l r : List (Step p n)} {x : Call n} {k : Nat} {req : Accepted}

theorem ledger_append (s : State n) (xs ys : List (Step p n)) :
    ledger s (xs ++ ys) = ledger (ledger s xs) ys := by
  have aux (u : State n) (a b : List (AssetTrace.Invocation n)) :
      AssetTrace.execute u (a ++ b) = AssetTrace.execute (AssetTrace.execute u a) b := by
    induction a generalizing u with
    | nil => rfl
    | cons _ _ ih => exact ih _
  simp [ledger,invocations,aux]

theorem journal_append (s : State n) (xs ys : List (Step p n)) :
    AssetHistory.journal s (invocations (xs ++ ys)) =
      AssetHistory.journal s (invocations xs) ++ AssetHistory.journal (ledger s xs) (invocations ys) := by
  have aux (u : State n) (a b : List (AssetTrace.Invocation n)) :
      AssetHistory.journal u (a ++ b) =
        AssetHistory.journal u a ++ AssetHistory.journal (AssetTrace.execute u a) b := by
    induction a generalizing u with
    | nil => rfl
    | cons y a ih =>
      simp only [List.cons_append,AssetHistory.journal,AssetTrace.execute,Ledger.commit]
      cases h : Ledger.run y.auth u y.ops <;> simp [ih]
  simp [ledger,invocations,aux]

/-- Retain the exact browser witness from the tagged profile. Unlike a
    local first source, this property is stable under adding a prefix. -/
def Direct (l : List (Step p n)) (k : Nat) (req : Accepted) :=
  ∃ d, Event.send k (.browser d) ∈ events l ∧ Released p k req k d

def Signed (s : State n) (xs : List (Step p n)) :=
  ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ k req, x.tag = some (k,req) ∧ Direct l k req

theorem signed_at {users : MultiSigner.Directory} {allow : EffectAudit.Permits n}
    (ok : EffectAudit.accept users s xs allow = true) : Signed s xs := by
  intro l x r t whereAt ran active
  obtain ⟨k,req,tag,_,⟨sig,d,left,right,split,attached,exactReq,bound,_⟩,_⟩ :=
    EffectAudit.atCall ok whereAt ran active
  exact ⟨k,req,tag,d,by rw [split]; simp,rfl,rfl,exactReq,by rw [exactReq],sig,bound,attached⟩

theorem Signed.append (a : Signed s xs) (b : Signed (ledger s xs) ys) :
    Signed s (xs ++ ys) := by
  intro l x r t whereAt ran active
  rcases List.append_eq_append_iff.mp whereAt with ⟨tail,pre,rest⟩ | ⟨suffix,full,rest⟩
  · rw [pre,ledger_append] at ran
    obtain ⟨k,req,tag,d,mem,sent⟩ := b _ _ _ _ rest ran active
    exact ⟨k,req,tag,d,by rw [pre,show events (xs ++ tail) = events xs ++ events tail by simp [events]]
                          exact List.mem_append_right _ mem,sent⟩
  · cases suffix with
    | nil =>
      rw [List.append_nil] at full
      subst xs
      rw [List.nil_append] at rest
      obtain ⟨_,_,_,_,mem,_⟩ := b [] _ _ _ rest.symm ran active
      contradiction
    | cons y more =>
      rw [List.cons_append,List.cons.injEq] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact a _ _ _ _ full ran active

/-- The interval's direct signature is already available before the
    debit. Search the whole chronological prefix for its first origin. -/
theorem first (directory : Aligned (events xs) k) (good : SharedCheck.Clear xs k req)
    (subset : events l ⊆ events xs) (observed : Direct l k req) :
    ∃ j d, Earliest l k req j d := by
  obtain ⟨d,mem,sent⟩ := observed
  have prior : SharedCheck.Clear l k req :=
    ⟨fun j same hit => good.clean j same (subset hit),
     fun j e hit => good.browser j e (subset hit)⟩
  have seen : Before (events l) (events l).length (.signature k (signed (p.sha k) req.val)) :=
    (SharedSafety.available (directory.restrict subset) prior _).mpr ⟨k,d,by rw [List.take_length]; exact mem,sent⟩
  obtain ⟨left,e,right,j,split,_,aliasKey,threshold,path⟩ :=
    SharedObserver.first_request (p.sha k) req seen
  have hit : e ∈ events l := by rw [split]; simp
  rcases path with rfl | ⟨a,rfl,eq⟩
  · exact False.elim (prior.clean j (directory j (.inl (subset hit)) aliasKey).symm hit)
  · have same := (directory j (.inr ⟨a,subset hit⟩) aliasKey).symm
    obtain ⟨b,rfl,agree⟩ := prior.browser j a hit same eq.symm
    obtain ⟨sig,bound⟩ := BrowserSubmission.submitted b
    exact ⟨j,b,⟨aliasKey,same,agree,eq,sig,bound,by rw [agree]; exact bound.evidence.signature⟩,
      left,right,split,threshold⟩

def Protected (s : State n) (xs : List (Step p n)) :=
  ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ k req, x.tag = some (k,req) ∧ Direct l k req ∧ Secure xs l r t k req

theorem protected_history (directory : Coherent (events xs)) (ok : SharedCheck.accepted s xs = true)
    (authorized : Signed s xs) : Protected s xs := by
  intro l x r t loc ran active
  obtain ⟨k,req,tag,observed⟩ := authorized _ _ _ _ loc ran active
  have good := SharedCheck.cleared ok loc ran active tag
  have subset : events l ⊆ events xs := by
    rw [loc,show events (l ++ .invoke x :: r) = events l ++ events r by simp [events]]
    exact List.subset_append_left _ _
  have present : SharedSafety.Active (events xs) k := by
    obtain ⟨d,hit,_⟩ := observed
    exact .inr ⟨.browser d,subset hit⟩
  have directory := directory k present
  exact ⟨k,req,tag,observed,good,SharedSafety.protected_key directory good,
    first directory good subset observed,SharedSafety.available directory good,
    fun _ later _ _ other => SharedCheck.no_reuse ok loc ran active tag later other⟩

structure Wallet (n : Nat) where
  key : Seed
  asset : Asset
  account : Fin n
  amount : Request → Nat

variable {wallet : Wallet n} {book more : List Request}

structure Funded (s : State n) (xs : List (Step p n)) (wallet : Wallet n)
    (book : List Request) : Prop where
  owner : ∀ b ∈ posted s xs, 0 < gross wallet.asset wallet.account b.ops →
    selected p.verification wallet.key b = true
  prices : Within p.verification wallet.key wallet.asset wallet.account book wallet.amount (posted s xs)

theorem Funded.append (a : Funded s xs wallet book) (b : Funded (ledger s xs) ys wallet more) :
    Funded s (xs ++ ys) wallet (book ++ more) := by
  constructor
  · intro row mem
    rw [PostedHistory.append,List.mem_append] at mem
    exact mem.elim (a.owner row) (b.owner row)
  · intro row mem q tagged pos
    rw [PostedHistory.append,List.mem_append] at mem
    rcases mem with hit | hit
    · obtain ⟨allowed,charge⟩ := a.prices row hit q tagged pos
      exact ⟨List.mem_append_left _ allowed,charge⟩
    · obtain ⟨allowed,charge⟩ := b.prices row hit q tagged pos
      exact ⟨List.mem_append_right _ allowed,charge⟩

theorem Funded.before (h : Funded s (l ++ r) wallet book) : Funded s l wallet book := by
  have sub : posted s l ⊆ posted s (l ++ r) := by
    rw [PostedHistory.append]; exact List.subset_append_left _ _
  exact ⟨fun b mem => h.owner b (sub mem),fun b mem => h.prices b (sub mem)⟩

def outgoing (s : State n) (xs : List (Step p n)) (wallet : Wallet n) :=
  AssetHistory.total wallet.asset (Ledger.debit wallet.account)
    (AssetHistory.journal s (invocations xs))

theorem Funded.exact (h : Funded s xs wallet book) :
    outgoing s xs wallet = debit p.verification wallet.key wallet.asset wallet.account (posted s xs) := by
  rw [outgoing,← SharedBudget.total,debit]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b mem
  by_cases pos : 0 < gross wallet.asset wallet.account b.ops
  · rw [ite_eq_left (h.owner b mem pos)]
  · simp [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt pos)]

def Limited (s : State n) (xs : List (Step p n)) (wallet : Wallet n) (book : List Request) :=
  ∀ l r, xs = l ++ r →
    let paid := outgoing s l wallet
    let opening := s.balance wallet.asset wallet.account
    let closing := (ledger s l).balance wallet.asset wallet.account
    let income := AssetHistory.total wallet.asset (Ledger.credit wallet.account)
      (AssetHistory.journal s (invocations l))
    paid = debit p.verification wallet.key wallet.asset wallet.account (posted s l) ∧
    paid ≤ cap book wallet.amount ∧ closing + paid = opening + income ∧
    opening + income ≤ closing + cap book wallet.amount

theorem limited (ok : SharedCheck.accepted s xs = true)
    (coverage : Funded s xs wallet book) : Limited s xs wallet book := by
  intro l r cut
  subst xs
  have prefixOk := (SharedCheck.check_iff.mp (SharedCheck.split ok).1).requests
  have eq := coverage.before.exact
  have le := Nat.le_trans (Nat.le_of_eq eq) (SharedBudget.capped prefixOk coverage.before.prices)
  have flow := (AssetHistory.history s (invocations l) wallet.asset).wallets wallet.account
  exact ⟨eq,le,flow,Nat.le_trans (Nat.le_of_eq flow.symm) (Nat.add_le_add_left le _)⟩

end SoraSwap.SharedSeries
