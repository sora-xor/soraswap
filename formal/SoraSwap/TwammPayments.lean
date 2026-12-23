/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammPaymentClauses
import SoraSwap.TickCredits

/-!
Consequences of the public payment clauses, with the selected order
followed through consecutive successful ticks. "Payment" describes a
net ledger change. Funding and commit are separate settlement conditions.
-/
namespace SoraSwap.TwammPayments
open Ledger (Asset)
open TickPublic (History)

variable {n m : Nat} {s b u v w z : Book n m} {k : Fin m}
  {a x y : Fin n} {q r d side minimum : Int} {coin : Asset}

def Book.inCoin (s : Book n m) (k : Fin m) : Asset :=
  if s.side k = 1 then s.base else s.quote

def Book.outCoin (s : Book n m) (k : Fin m) : Asset :=
  if s.side k = 1 then s.quote else s.base

structure Payment (s t : Book n m) (x y : Fin n) (coin : Asset) (q : Int) : Prop where
  amount : 0 ≤ q
  separate : 0 < q → x ≠ y
  supplies : ∀ c, t.supply c = s.supply c
  balances : ∀ who c, t.balance c who =
    s.balance c who - (if who = x ∧ c = coin then q else 0) +
      (if who = y ∧ c = coin then q else 0)

theorem Payment.rows (h : Payment s b x y coin q) :
    b.balance coin x = s.balance coin x - q ∧ b.balance coin y = s.balance coin y + q ∧
    ∀ c who, c ≠ coin ∨ (who ≠ x ∧ who ≠ y) → b.balance c who = s.balance c who := by
  have fromRow := h.balances x coin
  have toRow := h.balances y coin
  by_cases same : x = y
  · have zero : q = 0 := by
      have limit := h.amount
      have quiet : ¬ 0 < q := fun pos => h.separate pos same
      omega
    simp [h.balances,zero]
  refine ⟨by simpa [same] using fromRow,by simpa [Ne.symm same] using toRow,?_⟩
  intro c who elsewhere
  rcases elsewhere with different | ⟨source,dest⟩
  · simp [h.balances,different]
  · simp [h.balances,source,dest]

private theorem present {p : Option (Fin n)} (hp : p.isSome = true) (fallback : Fin n) :
    p = some (p.getD fallback) := by
  cases p <;> simp_all

theorem Schedule.escrowed (h : Schedule s b k a d side minimum) :
    s.owner k = none ∧ b.owner k = some a ∧ 0 < d ∧
    Payment s b a b.custody (b.inCoin k) d := by
  have fresh := h.fresh.1
  have owner := present h.fresh.2 b.custody
  rw [h.sender] at owner
  refine ⟨?_,owner,h.escrow.1,Int.le_of_lt h.escrow.1,fun _ => h.escrow.2,h.supplies,?_⟩
  · cases e : s.owner k <;> simp_all
  unfold Book.inCoin
  rw [h.direction.2]
  exact h.balances

/-- Cancellation needs the order owner. Stale removal can be initiated
    by anyone, and its refund must still be paid to that same owner. -/
inductive Close (s t : Book n m) (k : Fin m) (r : Int) : Prop where
  | cancel (a : Fin n) (done : Cancel s t k a r)
  | stale (done : Stale s t k r)

structure Refund (s t : Book n m) (k : Fin m) (r : Int) : Prop where
  active : s.status k = 1 ∧ (t.status k = 4 ∨ t.status k = 5)
  reduced : t.active + 1 = s.active
  amount : r = s.remaining k
  empty : t.remaining k = 0
  direction : t.side k = s.side k
  coins : t.base = s.base ∧ t.quote = s.quote ∧ t.custody = s.custody
  unchanged : t.input k = s.input k ∧ t.output k = s.output k ∧ t.claimed k = s.claimed k
  paid : ∃ owner, s.owner k = some owner ∧ t.owner k = some owner ∧
    Payment s t s.custody owner (s.inCoin k) r

theorem Close.refund (h : Close u v k r) : Refund u v k r := by
  cases h with
  | cancel _ h | stale h =>
    obtain ⟨⟨custody,base⟩,quote⟩ := h.config
    obtain ⟨⟨⟨⟨side,_⟩,_⟩,input⟩,output⟩ := h.recorded
    have owner := present h.owner.1.1 u.custody
    rw [← h.owner.2] at owner
    have terminal := h.closed
    refine ⟨⟨h.live,by omega⟩,h.count,h.refund,h.cleared,side,⟨base,quote,custody⟩,
      ⟨input,output,h.kept⟩,_,owner,present h.owner.1.2 v.custody,?_⟩
    have asset : u.inCoin k = v.inCoin k := by simp [Book.inCoin,side,base,quote]
    rw [← custody,asset]
    exact ⟨h.amount,fun pos => Ne.symm (h.distinct pos),h.supplies,h.balances⟩

theorem Cancel.authority (h : Cancel u v k a r) : u.owner k = some a := by
  rw [present h.owner.1.1 u.custody,← h.owner.2,h.condition]

theorem Stale.eligible (h : Stale u v k r) : u.maxSkips < u.skips k :=
  h.condition

theorem Close.once (h : Close u v k r) : ¬ Close v w k q := by
  intro again
  have started := again.refund.active.1
  have terminal := h.refund.active.2
  omega

structure Receipt (s t : Book n m) (k : Fin m) (a : Fin n) (q : Int) : Prop where
  owner : s.owner k = some a ∧ t.owner k = some a
  terminal : 3 ≤ s.status k ∧ s.status k ≤ 5 ∧ t.status k = s.status k
  amount : 0 < q ∧ q = s.unclaimed k
  paid : Payment s t s.custody a (s.outCoin k) q
  cleared : t.unclaimed k = 0
  remaining : t.remaining k = s.remaining k

theorem Claim.receipt (h : Claim v w k a q) : Receipt v w k a q := by
  have owner := present h.owner.1.1 v.custody
  have after := present h.owner.1.2 w.custody
  rw [← h.owner.2,h.sender] at owner
  rw [h.sender] at after
  have terminal := h.terminal
  refine ⟨⟨owner,after⟩,by omega,⟨h.positive,h.due⟩,?_,?_,h.remaining⟩
  · obtain ⟨⟨custody,base⟩,quote⟩ := h.config
    have different := h.distinct h.positive
    rw [h.sender] at different
    have side := h.recorded.1.1.1.1
    have asset : v.outCoin k = w.outCoin k := by simp [Book.outCoin,side,base,quote]
    rw [← custody,asset]
    exact ⟨Int.le_of_lt h.positive,fun _ => Ne.symm different,h.supplies,h.balances⟩
  · unfold TickPublic.View.unclaimed
    rw [h.paid,h.recorded.2]
    omega

theorem Claim.once (h : Claim v w k a q) : ¬ Claim w z k x r := by
  intro again
  have cleared := h.receipt.cleared
  have paid := again.receipt.amount
  omega

/-- A complete fill needs no cancellation. A partial order closes
    before its remaining escrow and output can both be collected. -/
def Exit (u v : Book n m) (k : Fin m) (r : Int) :=
  (u.remaining k = 0 ∧ v = u ∧ r = 0) ∨ Close u v k r

structure Settled (s b u v w : Book n m) (k : Fin m) (a : Fin n)
    (deposit side minimum refund output : Int) : Prop where
  depositPaid : Payment s b a b.custody (b.inCoin k) deposit
  sideKept : b.side k = side ∧ u.side k = side
  owner : u.owner k = some a ∧ v.owner k = some a ∧ w.owner k = some a
  split : 0 ≤ u.input k ∧ 0 ≤ refund ∧ u.input k + refund = deposit
  refundPaid : Payment u v u.custody a (u.inCoin k) refund
  outputPaid : Payment v w u.custody a (u.outCoin k) output
  proceeds : 0 < output ∧ output = u.output k
  limit : refund = 0 → minimum ≤ output
  recorded : w.placed k = deposit ∧ w.input k + refund = deposit ∧
    w.output k = output ∧ w.claimed k = output
  cleared : w.remaining k = 0 ∧ w.unclaimed k = 0
  supply : ∀ coin, w.supply coin = s.supply coin

theorem Exit.recorded (finish : Exit u v k r) :
    v.placed k = u.placed k ∧ v.input k = u.input k := by
  rcases finish with ⟨_,rfl,_⟩ | close
  · exact ⟨rfl,rfl⟩
  cases close with
  | cancel _ h | stale h => exact ⟨h.recorded.1.1.1.2,h.recorded.1.2⟩

theorem Exit.account (finish : Exit u v k r) (owner : u.owner k = some a) :
    r = u.remaining k ∧ v.remaining k = 0 ∧ v.owner k = some a ∧
    v.output k = u.output k ∧ v.claimed k = u.claimed k ∧
    v.outCoin k = u.outCoin k ∧ v.custody = u.custody ∧
    Payment u v u.custody a (u.inCoin k) r := by
  rcases finish with ⟨none,rfl,rfl⟩ | close
  · exact ⟨none.symm,none,owner,rfl,rfl,rfl,rfl,by constructor <;> simp⟩
  have h := close.refund
  obtain ⟨other,same,after,payment⟩ := h.paid
  have eq := Option.some.inj (owner.symm.trans same)
  subst other
  exact ⟨h.amount,h.empty,after,h.unchanged.2.1,h.unchanged.2.2,
    by simp [Book.outCoin,h.direction,h.coins.1,h.coins.2.1],h.coins.2.2,payment⟩

/-- The depositor, the owner receiving any refund, and the successful
    claimant agree. Each payment uses the actual configuration at that
    boundary. The projection does not assume the two coins are distinct. -/
theorem lifecycle (start : Schedule s b k a d side minimum)
    (ticks : History b.toView u.toView) (finish : Exit u v k r)
    (claim : Claim v w k x q) :
    x = a ∧ Settled s b u v w k a d side minimum r q := by
  have order := ticks.report.orders k
  obtain ⟨_,opened,positive,escrow⟩ := start.escrowed
  have owner := order.fixed.1.trans opened
  obtain ⟨refund,empty,held,output,previous,asset,custody,payment⟩ := finish.account owner
  have receipt := claim.receipt
  have same := Option.some.inj (receipt.owner.1.symm.trans held)
  subst x
  have paid := receipt.paid
  rw [custody,asset] at paid
  have reset := start.reset
  have first := start.funded
  have forward := order.forward
  have principal := order.principal
  have kept := order.fixed.2.2.2.2
  have amount := receipt.amount
  unfold TickPublic.View.unclaimed at amount
  have funds := payment.amount
  refine ⟨rfl,escrow,⟨start.direction.2,order.fixed.2.1.trans start.direction.2⟩,
    ⟨owner,held,receipt.owner.2⟩,by omega,payment,paid,by omega,?_,?_,
    ⟨receipt.remaining.trans empty,receipt.cleared⟩,?_⟩
  · intro noRefund
    have goal := order.complete (by omega) (by omega)
    have initial := start.placed.2
    omega
  · have book := finish.recorded
    have booked := order.fixed.2.2.2.1.trans start.placed.1
    have keptRecords := claim.recorded
    have taken := claim.paid
    omega
  · intro coin
    exact (paid.supplies coin).trans ((payment.supplies coin).trans
      ((ticks.report.supply coin).trans (start.supplies coin)))

/-- The amount absent from the book of input is precisely the refund
    actually paid. Later ticks cannot turn it back into trading credit. -/
theorem Settled.retained (h : Settled s b u v w k a d side minimum r q)
    (ticks : History w.toView z.toView) (nonnegative : 0 ≤ z.remaining k) :
    z.owner k = some a ∧ z.remaining k = 0 ∧ z.placed k = d ∧ z.placed k - z.input k = r ∧
    z.output k = q ∧ z.claimed k = q := by
  have fixed := (ticks.report.orders k).fixed
  have data := ticks.retired k h.cleared.1 nonnegative
  have recorded := h.recorded
  exact ⟨fixed.1.trans h.owner.2.2,by omega⟩

/-- Intervening ticks cannot reopen a paid order with no input left.
    The remaining quantity in the observed final book must be admitted. -/
theorem Settled.no_second_claim (h : Settled s b u v w k a d side minimum r q)
    (ticks : History w.toView z.toView) (nonnegative : 0 ≤ z.remaining k)
    {last : Book n m} {again : Int} : ¬ Claim z last k y again := by
  intro claim
  have paid := claim.receipt.amount
  have order := ticks.report.orders k
  have credit := order.credit.2.1
  have cleared := h.cleared
  omega

theorem Settled.no_replacement (h : Settled s b u v w k a d side minimum r q)
    (ticks : History w.toView z.toView) {last : Book n m} {d' side' min' : Int} :
    ¬ Schedule z last k y d' side' min' := by
  intro again
  have kept := (ticks.report.orders k).fixed.1.trans h.owner.2.2
  rw [again.escrowed.1] at kept
  contradiction

end SoraSwap.TwammPayments
