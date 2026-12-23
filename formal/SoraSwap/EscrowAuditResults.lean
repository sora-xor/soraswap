/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowAuditExamples

/-!
The same signed request history both spends and receives eleven input
units. Its fill request names an amount but has no output asset field.
A separate posted fixture charges the solver when the maker differs.
-/
namespace SoraSwap.EscrowAuditResults

open EscrowTerms (cap)
open EscrowCash (payout)
open PostedHistory (posted batch)
open EscrowPosted (allowed step)
open EscrowPostedExamples (unit)
open RequestBook (Ticket limit book remaining body)
open PostedBook (used flow remainder)
open MultiSigner (ledger)
open EscrowBrowser (accepted Phase)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384

private theorem count {bs bs' : List (PostedHistory.Batch 3)}
    {select : String → Bool} {metric : Ledger.Action 3 → Nat} {coin : Ledger.Asset}
    {amount : Ticket → Nat} {total : Nat}
    (check : PostedBook.Exact select metric coin bs amount) (eq : bs = bs')
    (value : flow select metric coin bs' = total) :
    ((used select bs).map amount).sum = total := by
  rw [← PostedBook.computed check,eq,value]

open EscrowPostedExamples.Intent in
/-- One denied attempt rolls back. The successful fill then pays four
    output units to the maker, who also receives the rounded input fee. -/
theorem distinct (p : SignerTimeline.Population) :
    let ts := used (allowed manager) (posted start.ledger (history p))
    (ts.map (cap policy manager paid 0 20 ∘ body)).sum = 4 * unit ∧
    (ts.map (payout policy manager paid 2 20)).sum = 4 * unit ∧
    (ts.map (payout policy manager paid 0 10)).sum = 10 * unit ∧
    (ts.map (payout policy manager paid 2 10)).sum = unit := by
  have solver := EscrowAudit.ordered ready (replay p).1 (w := 0) (by decide)
  have maker := EscrowAudit.ordered ready (replay p).1 (w := 2) (by decide)
  exact ⟨count (solver 20).1 (rollback p).2.2 rfl,
    count (maker 20).2 (rollback p).2.2 rfl,
    count (solver 10).2 (rollback p).2.2 rfl,
    count (maker 10).2 (rollback p).2.2 rfl⟩

open EscrowPostedExamples.Conditional in
/-- The owner's approved quantity is debited once. A later trigger has
    no amount argument and releases exactly that quantity to the taker. -/
theorem triggered (p : SignerTimeline.Population) :
    let ts := used (allowed manager) (posted start.ledger (history p))
    (ts.map (cap policy manager paid 0 10 ∘ body)).sum = unit ∧
    (ts.map (payout policy manager paid 2 10)).sum = unit := by
  have owner := EscrowAudit.ordered ready (replay p).1 (w := 0) (by decide) 10
  have taker := EscrowAudit.ordered ready (replay p).1 (w := 2) (by decide) 10
  have actual : posted start.ledger (history p) = [batch fund,batch pay] := rfl
  exact ⟨count owner.1 actual rfl,count taker.2 actual rfl⟩

open EscrowAuditExamples (start opening history policy manager paid replay initial ok approval
  tagged invoke projected read selected)

def request (r : Phase) : Ticket := (0,(accepted r).val)
def requests := [request .deposit,request .fill]

theorem consumed :
    used (allowed manager) (posted start.ledger history) = requests ∧
    remaining history (used (allowed manager) (posted start.ledger history)) = [] := by
  have seen : (MultiSigner.events history).filterMap RequestBook.browser = requests := rfl
  have paidAll : used (allowed manager) (posted opening history) = requests := by
    rw [projected]
    have names (r : Phase) : allowed manager (batch (invoke r)).name = true := by cases r <;> rfl
    have req (r : Phase) : (batch (invoke r)).tag = some (request r) := by
      simp [batch,tagged,request]
    simp only [used,List.filter_cons,names,ite_true,List.filter_nil,List.filterMap_cons,
      req,List.filterMap_nil,requests]
  refine ⟨paidAll,?_⟩
  change remaining history (used _ (posted opening history)) = []
  rw [remaining,paidAll,List.filter_eq_nil_iff]
  intro t hit
  have mem : t ∈ requests := by
    rw [book,BodyBook.membership,seen] at hit
    exact hit
  simp [mem]

theorem reconciled (w : Fin 3) (away : w ≠ 1) (coin : Ledger.Asset) :
    limit (cap policy manager paid w coin) history =
      flow (allowed manager) (Ledger.debit w) coin (posted opening history) ∧
    (requests.map (payout policy manager paid w coin)).sum =
      flow (allowed manager) (Ledger.credit w) coin (posted opening history) := by
  obtain ⟨_,got,_,_,eq,_⟩ := EscrowAudit.bounded initial replay ok (w := w) away coin
  rw [remainder,consumed.2,List.map_nil,List.sum_nil,Nat.add_zero] at eq
  rw [consumed.1] at got
  exact ⟨eq,got.symm⟩

theorem amounts :
    limit (cap policy manager paid 0 10) history = 11 * unit ∧
    (requests.map (payout policy manager paid 0 10)).sum = 11 * unit ∧
    (ledger opening history).balance 10 0 = opening.balance 10 0 ∧
    limit (cap policy manager paid 0 20) history = 0 ∧
    (requests.map (payout policy manager paid 0 20)).sum = 0 ∧
    (ledger opening history).balance 20 0 = 0 := by
  have user := reconciled 0 (by decide)
  rw [(user 10).1,(user 10).2,(user 20).1,(user 20).2,projected]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem prices (r : Phase) : EscrowTerms.decode policy manager (body (request r)) =
    some (0,match r with
      | .deposit => .fund 10 (11 * unit)
      | .fill => .deliver 1 (4 * unit)) := by
  cases r
  · exact EscrowTerms.decoded (t := (approval .deposit).ticket) (r := .openIntent)
      (i := EscrowPostedExamples.Intent.offer) (id := 1) (read .deposit) rfl rfl rfl rfl rfl
  · exact EscrowTerms.decoded (t := (approval .fill).ticket) (r := .fill)
      (i := .fill (4 * unit)) (id := 1) (read .fill) rfl rfl rfl rfl rfl

private theorem sumPair {x y : Ticket} {a b : EscrowTerms.Charge}
    (first : EscrowTerms.decode policy manager (body x) = some (0,a))
    (second : EscrowTerms.decode policy manager (body y) = some (0,b))
    (coin : Ledger.Asset) :
    ([x,y].map (EscrowTerms.limit policy manager 0 coin ∘ body)).sum =
      EscrowTerms.ceiling coin a + EscrowTerms.ceiling coin b := by
  simp [EscrowTerms.limit,EscrowTerms.price,first,second]

private theorem full (coin : Ledger.Asset) :
    limit (EscrowTerms.limit policy manager 0 coin) history =
      (requests.map (EscrowTerms.limit policy manager 0 coin ∘ body)).sum := by
  obtain ⟨once,seen⟩ := PostedBook.observed ok (allowed manager)
  have cost := RequestBook.reconcile once seen (EscrowTerms.limit policy manager 0 coin)
  have usedAll : used (allowed manager) (posted opening history) = requests := consumed.1
  have none : remaining history (used (allowed manager) (posted opening history)) = [] := consumed.2
  rw [none,usedAll,List.map_nil,List.sum_nil,Nat.add_zero] at cost
  exact cost

private theorem unspent {ts : List Ticket} {coin : Ledger.Asset} {a : Nat}
    (budget : (ts.map (EscrowTerms.limit policy manager 0 coin ∘ body)).sum = a)
    (zero : (ts.map (cap policy manager paid 0 coin ∘ body)).sum = 0) :
    (ts.map (EscrowAudit.unused policy manager paid 0 coin)).sum = a := by
  rw [EscrowAudit.split_limit policy manager paid,zero,Nat.zero_add] at budget
  exact budget

/-- Each possible output asset has a conservative four-unit allowance
    for the fill. Resolving the offer removes it from the actual debit. -/
theorem ceilings :
    limit (EscrowTerms.limit policy manager 0 10) history = 15 * unit ∧
    limit (EscrowTerms.limit policy manager 0 20) history = 4 * unit ∧
    (requests.map (EscrowAudit.unused policy manager paid 0 20)).sum = 4 * unit := by
  have total (coin : Ledger.Asset) :=
    (full coin).trans (sumPair (prices .deposit) (prices .fill) coin)
  have h : limit (EscrowTerms.limit policy manager 0 20) history = 4 * unit := (total 20).trans rfl
  refine ⟨(total 10).trans rfl,h,?_⟩
  have exactCost := (EscrowAudit.bounded initial replay ok (w := 0) (by decide) 20).1
  rw [consumed.1] at exactCost
  exact unspent ((full 20).symm.trans h)
    (exactCost.symm.trans ((reconciled 0 (by decide) 20).1.symm.trans amounts.2.2.2.1))

theorem rejected :
    (Ledger.run (invoke .fill).inv.auth paid.ledger (invoke .fill).inv.ops).isSome = true ∧
    step policy manager start (batch (invoke .fill)) = none ∧
    step policy manager paid (batch (invoke .fill)) = none := by
  simp only [step,selected,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

theorem cuts :
    ∀ l r, history = l ++ r →
    ∃ v, PostedHistory.scan (step policy manager) start (posted opening l) = some v ∧
      EscrowPosted.At manager start v (ledger opening l) ∧
      ∀ w, w ≠ 1 → ∀ coin, EscrowAudit.Bounds policy manager start v w coin l := by
  intro l r split
  exact EscrowAudit.every initial replay ok split

end SoraSwap.EscrowAuditResults
