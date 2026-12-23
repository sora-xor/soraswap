/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xAudit
import SoraSwap.N3xAuditExamples

/-! Signed deposit, redemption and fee payment. The token wallet has
    zero net change but its full mint and burn must still be counted. -/
namespace SoraSwap.N3xAuditResults
open N3xAuditExamples (policy invoke accepted history projected ok replay initial tagged)
open N3xContinuityExamples (hub start paid)
open N3xIntentExamples (opening units)
open N3xIntent (Route)
open N3xAudit (selected Bounds payout)
open N3xTerms (cap)
open PostedHistory (posted batch)
open PostedBook (flow used remainder)
open MultiSigner (ledger)
open RequestBook (Ticket limit book remaining)

set_option exponentiation.threshold 512

def request (r : Route) : Ticket := (0,(accepted r).val)
def requests := [request .deposit,request .burn,request .claim]

theorem consumed :
    used selected (posted opening history) = requests ∧
    remaining history (used selected (posted opening history)) = [] := by
  have seen : (MultiSigner.events history).filterMap RequestBook.browser = requests := rfl
  have paidAll : used selected (posted opening history) = requests := by
    rw [projected]
    have names (r : Route) : selected (batch (invoke r)).name = true := by cases r <;> rfl
    have req (r : Route) : (batch (invoke r)).tag = some (request r) := by
      simp [batch,tagged,request]
    simp only [used,List.filter_cons,names,ite_true,List.filter_nil,List.filterMap_cons,
      req,List.filterMap_nil,requests]
  refine ⟨paidAll,?_⟩
  rw [remaining,paidAll,List.filter_eq_nil_iff]
  intro t hit
  have mem : t ∈ requests := by
    rw [book,BodyBook.membership,seen] at hit
    exact hit
  simp [mem]

theorem reconciled (w : Fin 3) (away : w ≠ 1) (coin : Ledger.Asset) :
    limit (cap policy hub w coin) history =
      flow selected (Ledger.debit w) coin (posted opening history) ∧
    (requests.map (payout policy hub w coin)).sum =
      flow selected (Ledger.credit w) coin (posted opening history) := by
  obtain ⟨_,eq,got,_⟩ := N3xAudit.bounded replay ok (w := w) away coin
  rw [remainder,consumed.2,List.map_nil,List.sum_nil,Nat.add_zero] at eq
  rw [consumed.1] at got
  exact ⟨eq,got.symm⟩

theorem paidAmounts :
    limit (cap policy hub 0 10) history = units 10 ∧
    limit (cap policy hub 0 11) history = units 10 ∧
    limit (cap policy hub 0 12) history = units 20 ∧
    limit (cap policy hub 0 13) history = units 36 ∧
    (requests.map (payout policy hub 0 13)).sum = units 36 ∧
    (ledger opening history).balance 13 0 = opening.balance 13 0 := by
  have forUser := reconciled 0 (by decide)
  rw [(forUser 10).1,(forUser 11).1,(forUser 12).1,(forUser 13).1,(forUser 13).2,projected]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem received :
    (requests.map (payout policy hub 0 10)).sum = units 9 ∧
    (requests.map (payout policy hub 0 11)).sum = units 9 ∧
    (requests.map (payout policy hub 0 12)).sum = units 17 ∧
    (requests.map (payout policy hub 2 10)).sum = units 1 ∧
    (requests.map (payout policy hub 2 11)).sum = units 1 ∧
    (requests.map (payout policy hub 2 12)).sum = units 3 ∧
    limit (cap policy hub 2 12) history = 0 := by
  have user := reconciled 0 (by decide)
  have fees := reconciled 2 (by decide)
  rw [(user 10).2,(user 11).2,(user 12).2,(fees 10).2,(fees 11).2,(fees 12).2,(fees 12).1,projected]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cuts :
    ∀ l r, history = l ++ r →
    ∃ v, PostedHistory.scan (N3xContinuity.step policy hub) start (posted opening l) = some v ∧
      N3xContinuity.Valid hub v (ledger opening l) ∧
      v.paid = ((posted opening l).map (N3xContinuity.fee hub)).sum ∧
      ∀ w, w ≠ 1 → ∀ coin, Bounds policy hub opening w coin l := by
  intro l r split
  obtain ⟨v,atCut,valid,fees,bounds⟩ := N3xAudit.every initial replay ok split
  rw [show start.paid = 0 from rfl,Nat.zero_add] at fees
  exact ⟨v,atCut,valid,fees,bounds⟩

end SoraSwap.N3xAuditResults
