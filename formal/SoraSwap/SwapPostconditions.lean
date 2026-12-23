/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapPosted
import SoraSwap.FundingTransfers

/-!
Exact balance and supply postconditions for all six swap roots.
Derive the least opening quantities from the actual ordered postings.
In particular the router needs no float, even though its gross volumes
are positive on both sides of a routed trade.
-/
namespace SoraSwap.SwapPostconditions

open FundingLedger (Cell change amount Funded book)
open FundingPlan (Flow total close)
open FundingTransfers (atKey)
open SwapIntent (Venue Route Quote instructions)
open SwapPosted (Checked Pool item Fixed)
open SwapContinuity (Applied)
open MultiSigner (Step ledger)
open PostedHistory (Policy Approved scan batch posted)
open AssetPermit (Approval)

variable {n : Nat} {v : Venue n} {q : Quote n} {r : Route}
  {s z start finish : SwapHistory.State n} {d : Policy n} {pool : Pool n}
  {x : MultiSigner.Call n} {a : Approval n}

def amounts (v : Venue n) (q : Quote n) (c : Cell n) : Flow :=
  ⟨atKey v.input q.trader q.used c + atKey v.output v.vault q.paid c,
   atKey v.input v.vault q.used c + atKey v.output q.trader q.paid c⟩

theorem transfer (v : Venue n) (r : Route) (q : Quote n) (c : Cell n) :
    total (change c) (instructions v r q) = amounts v q c := by
  unfold instructions
  split
  · rw [FundingTransfers.route,FundingTransfers.pair v.different]; rfl
  · rw [IndexedSwap.transfers,total,FundingLedger.single,FundingTransfers.pair v.different]; rfl

theorem minimum {l : Ledger.State n} :
    Funded l (instructions v r q) ↔
    q.used ≤ l.balance v.input q.trader ∧ q.paid ≤ l.balance v.output v.vault := by
  simp only [Funded,FundingLedger.required,transfer,amounts]
  constructor
  · intro all
    constructor
    · simpa [atKey,amount,v.different] using all (.balance v.input q.trader)
    · simpa [atKey,amount,Ne.symm v.different] using all (.balance v.output v.vault)
  · rintro ⟨trader,vault⟩ c
    by_cases one : c = .balance v.input q.trader
    · subst c
      simpa [atKey,amount,v.different] using trader
    · by_cases two : c = .balance v.output v.vault
      · rw [atKey,ite_eq_right one,two]
        simpa [atKey,amount] using vault
      · simp [atKey,one,two]

structure Post (v : Venue n) (r : Route) (q : Quote n) (x : MultiSigner.Call n)
    (s t : Ledger.State n) : Prop where
  name : x.inv.entry.name = r.name
  quote : 0 < q.used ∧ q.used ≤ q.amount ∧ 0 < q.paid ∧ q.minimum ≤ q.paid
  full : r.full = true → q.used = q.amount
  exactFunds : ∀ other, Funded other x.inv.ops ↔
    q.used ≤ other.balance v.input q.trader ∧ q.paid ≤ other.balance v.output v.vault
  opening : q.used ≤ s.balance v.input q.trader ∧ q.paid ≤ s.balance v.output v.vault
  balances : ∀ c, amount t c + (amounts v q c).need = amount s c + (amounts v q c).left
  supply : t.supply = s.supply
  policy : t.policy = s.policy
  router : r.via = true → ∀ coin,
    FundingLedger.required x.inv.ops (.balance coin v.router) = 0 ∧
    t.balance coin v.router = s.balance coin v.router

theorem post (ap : Applied (pool.policy d) s (item (batch x) a) z a r q) :
    Post (pool.snapshot a.ticket) r q x s.ledger z.ledger := by
  let venue := pool.snapshot a.ticket
  have ordered : instructions venue r q = x.inv.ops := ap.ordered
  have execution : Ledger.run pool.market.auth s.ledger (instructions venue r q) = some z.ledger := by
    rw [ordered]; exact ap.ledger
  obtain ⟨funded,_,eq⟩ := FundingAdmission.run_iff.mp execution
  have only : ∀ o ∈ instructions venue r q, ∃ i j u, o.action = .transfer i j u := by
    unfold instructions
    split <;> simp only [Flows.route,IndexedSwap.transfers,List.mem_cons,List.not_mem_nil,or_false]
    · rintro _ (rfl | rfl | rfl | rfl) <;> exact ⟨_,_,_,rfl⟩
    · rintro _ (rfl | rfl) <;> exact ⟨_,_,_,rfl⟩
  obtain ⟨policy,supply⟩ := FundingTransfers.transfer_only only s.ledger
  have net (c : Cell n) : amount z.ledger c + (amounts venue q c).need =
      amount s.ledger c + (amounts venue q c).left := by
    rw [eq,FundingLedger.result,transfer]
    apply (FundingPlan.exact _).mp rfl
    rw [← transfer venue r q]
    exact funded c
  refine ⟨ap.name,⟨ap.priced.debit.1,ap.priced.debit.2.1,ap.priced.credit⟩,ap.priced.debit.2.2,
    fun other => by rw [← ordered]; exact minimum,minimum.mp funded,net,
    by rw [eq]; exact supply,by rw [eq]; exact policy,?_⟩
  intro routed coin
  have mid : venue.router ≠ q.trader ∧ venue.router ≠ venue.vault := ap.priced.middle routed
  change FundingLedger.required x.inv.ops (.balance coin venue.router) = 0 ∧
    z.ledger.balance coin venue.router = s.ledger.balance coin venue.router
  rw [← ordered,FundingLedger.required,transfer]
  simp [amounts,atKey,mid.1,mid.2]
  simpa [amount,amounts,atKey,mid.1,mid.2] using net (.balance coin venue.router)

theorem each {p : SignerTimeline.Population} {xs : List (Step p n)}
    (ok : Checked d pool start xs finish) :
    ∀ l x rest t, xs = l ++ .invoke x :: rest →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ s z a r q, scan (SwapPosted.step d pool) start (posted start.ledger l) = some s ∧
      SwapPosted.step d pool s (batch x) = some z ∧ scan (SwapPosted.step d pool) z (posted t rest) = some finish ∧
      s.ledger = ledger start.ledger l ∧ z.ledger = t ∧ Approved d (batch x) a ∧ Fixed pool r a.ticket ∧
      Applied (pool.policy d) s (item (batch x) a) z a r q ∧
      Post (pool.snapshot a.ticket) r q x (ledger start.ledger l) t := by
  intro l x rest t cut ran live
  obtain ⟨s,z,a,r,q,before,hit,after,first,last,approved,fixed,ap⟩ := ok.each _ _ _ _ cut ran live
  exact ⟨s,z,a,r,q,before,hit,after,first.2.2,last.2.2,approved,fixed,ap,
    by rw [← first.2.2,← last.2.2]; exact post ap⟩

end SoraSwap.SwapPostconditions
