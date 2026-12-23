/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedBudget
import SoraSwap.SharedCheckExamples
import SoraSwap.AssetPermitExamples

/-!
Synthetic approvals and posted histories. Two permitted profiles share one
public key and one request allowance. The second example uses the separate
browser funding fixture to check a tight bound on a nonempty history.
-/
namespace SoraSwap.SharedBudgetExamples

open SharedBudget (gross debit cap outside Funded check)
open SharedCheckExamples (entry opening settled retry second req)
open PermitFunding (people history permit)
open SignedFunding (unit start)
open SignedExample (pk)
open CanonicalRequest (Request)
open PostedHistory (posted batch)

def limit (_ : Request) := unit

section Approvals
open AssetPermitExamples (network users resolve fund)
open AssetPermit (Approval compile)

def alias : Approval 3 :=
  {(fund "1") with ticket := {(fund "1").ticket with key := 1}}

def records := [fund "1",alias]
def requests := records.map fun a => a.ticket.request
def issued : List (Ledger.Op 3) := [⟨10,.transfer 0 1 unit⟩]

private theorem ok : compile network users AssetSignatures.all resolve (fund "1") = some issued := by
  rw [← AssetPermitExamples.singleton]
  exact AssetPermitExamples.canonical.2.1

private theorem other : compile network users AssetSignatures.all resolve alias = some issued := ok

theorem coverage :
    check people.verification pk 10 0 requests limit network users AssetSignatures.all resolve
      records = true ∧
    check people.verification pk 10 0 requests (fun _ => unit - 1) network users AssetSignatures.all
      resolve records = false ∧
    check people.verification pk 10 0 [] limit network users AssetSignatures.all resolve
      records = false ∧
    check people.verification pk 10 1 [] limit network users AssetSignatures.all resolve
      records = true ∧ cap requests limit = unit := by
  simp only [check,records,List.all_cons,List.all_nil,ok,other]
  decide +kernel

theorem two_profiles :
    AssetPermitExamples.check records 0 (fund "1").ticket.request = some issued ∧
    AssetPermitExamples.check records 1 (fund "1").ticket.request = some issued ∧
    Funded people.verification pk 10 0 (AssetPermitExamples.check records) requests limit := by
  refine ⟨?_,?_,SharedBudget.funded coverage.1 (fun _ _ _ h => h)⟩
  · simp [AssetPermitExamples.check,AssetPermit.permits,records,AssetPermit.matchesRequest,
      show alias.ticket.key = 1 from rfl,show (fund "1").ticket.key = 0 from rfl,ok]
  · simp [AssetPermitExamples.check,AssetPermit.permits,records,AssetPermit.matchesRequest,
      show alias.ticket.key = 1 from rfl,show (fund "1").ticket.key = 0 from rfl,
      show alias.ticket.request = (fund "1").ticket.request from rfl,other]

end Approvals

section Browser

def book := [req.val,req.val]

private theorem same {r t : Request}
    (h : r.network = t.network ∧ r.method = t.method ∧ r.path = t.path ∧ r.pairs = t.pairs ∧
      r.body = t.body ∧ r.timestamp = t.timestamp ∧ r.nonce = t.nonce) :
    r = t := by
  cases r
  cases t
  simpa only [Request.mk.injEq] using h

theorem paid : Funded people.verification pk 7 0 permit book limit := by
  intro k q ops _ yes _
  unfold permit at yes
  dsimp only at yes
  split at yes
  · rename_i h
    cases yes
    exact ⟨List.mem_cons.mpr (.inl (same h.2)),Nat.le_refl _⟩
  · contradiction

theorem good : SharedSafety.accept PermitFunding.users start (history entry) permit = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,PermitFunding.pass (e := entry) rfl⟩
  change SharedCheck.accepted start (history entry) = true
  rw [SharedCheck.accepted,
    show posted start (history entry) = [batch (PermitFunding.request entry)] from rfl]
  change SharedCheck.check people.verification people.sha
    [.release 0 req.val true,.invoke (PermitFunding.request entry)]
    [batch (PermitFunding.request entry)] = true
  decide +kernel

theorem capacity : cap book limit = unit := by
  rw [SharedBudget.same_cap limit (r := [req.val]) (by simp [book])]
  rfl

theorem tight :
    (∀ l r, history entry = l ++ r → debit people.verification pk 7 0 (posted start l) ≤ unit) ∧
    debit people.verification pk 7 0 (posted start (history entry)) = unit ∧
    outside people.verification pk 7 0 (posted start (history entry)) = 0 := by
  have bound := SharedBudget.bound good paid
  rw [capacity] at bound
  exact ⟨bound,rfl,rfl⟩

theorem over :
    debit people.verification pk 7 0 (posted opening retry) = unit ∧
    debit people.verification pk 7 0 (posted settled second) = unit ∧
    cap book limit < debit people.verification pk 7 0 (posted opening (retry ++ second)) ∧
    SharedCheck.accepted opening (retry ++ second) = false := by
  refine ⟨rfl,rfl,?_,SharedCheckExamples.cross_window.2.2.2⟩
  rw [capacity]
  change unit < unit + unit
  decide

end Browser

theorem mixed :
    let ops : List (Ledger.Op 2) := [⟨7,.transfer 0 0 5⟩,⟨7,.burn 0 2⟩,⟨7,.mint 0 9⟩,
      ⟨7,.transfer 1 0 4⟩,⟨8,.burn 0 3⟩,⟨9,.registerOnce⟩]
    gross 7 0 ops = 7 ∧ gross 7 1 ops = 4 ∧ gross 8 0 ops = 3 ∧ gross 9 0 ops = 0 := by
  decide +kernel

end SoraSwap.SharedBudgetExamples
