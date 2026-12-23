/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammPayments

/-!
Project successive public hook calls onto an arbitrary order. Only refunds
and proceeds for this ID contribute to the two sums. Other orders can share
owners, both assets and custody. Every transition uses the same endpoints
for its postconditions, including the two independently checked tick reports.
-/
namespace SoraSwap.TwammPayments
open TickPublic (Tick Order)

variable {n m : Nat} {s b t u : Book n m} {k j : Fin m} {a x : Fin n}
  {r p r' p' d side minimum : Int}

/-- `Step k s t r p` records the input returned and output paid for k. -/
inductive Step (k : Fin m) : Book n m → Book n m → Int → Int → Prop where
  | quiet {s t : Book n m} (call : Quiet s t) : Step k s t 0 0
  | tick {s t : Book n m} {x : Fin n} {height : Int} (call : Tick s.toView t.toView x height)
      (config : TickConfig s t) : Step k s t 0 0
  | schedule {s t : Book n m} {j : Fin m} {x : Fin n} {d side minimum : Int}
      (call : Schedule s t j x d side minimum) : Step k s t 0 0
  | close {s t : Book n m} {j : Fin m} {r : Int} (call : Close s t j r) : Step k s t (if k = j then r else 0) 0
  | claim {s t : Book n m} {j : Fin m} {x : Fin n} {p : Int}
      (call : Claim s t j x p) : Step k s t 0 (if k = j then p else 0)

inductive Trace (k : Fin m) : Book n m → Book n m → Int → Int → Prop where
  | start {s : Book n m} : Trace k s s 0 0
  | next {s t u : Book n m} {r p r' p' : Int}
      (before : Trace k s t r p) (step : Step k t u r' p') :
      Trace k s u (r + r') (p + p')

/-- Bookkeeping once an order exists. The upper bound on claims is
    conditional so it also transports the initial invariant. -/
structure Change (s t : Book n m) (k : Fin m) (r p : Int) : Prop where
  owner : t.owner k = s.owner k
  terms : t.side k = s.side k ∧ t.placed k = s.placed k ∧ t.minimum k = s.minimum k
  config : (t.custody = s.custody ∧ t.base = s.base) ∧ t.quote = s.quote
  supplies : ∀ coin, t.supply coin = s.supply coin
  positive : 0 ≤ r ∧ 0 ≤ p
  principal : t.remaining k + t.input k + r = s.remaining k + s.input k
  claimed : t.claimed k = s.claimed k + p
  due : s.claimed k ≤ s.output k → t.claimed k ≤ t.output k
  forward : s.input k ≤ t.input k ∧ s.output k ≤ t.output k
  exchange : s.input k < t.input k ↔ s.output k < t.output k
  live : 0 < t.remaining k → t.status k = s.status k
  limit : s.input k < t.input k → t.remaining k = 0 → r = 0 → s.minimum k ≤ t.output k

theorem Change.ofOrder (o : Order s.toView t.toView k)
    (config : TickConfig s t)
    (supplies : ∀ coin, t.supply coin = s.supply coin) : Change s t k 0 0 := by
  obtain ⟨⟨owner,side,min,placed,claimed⟩,forward,principal,exchange,complete⟩ := o
  exact ⟨owner,⟨side,placed,min⟩,config.config,supplies,by decide,by omega,by omega,by omega,
    forward,exchange,(config.live k).2,fun grew empty _ => complete grew empty⟩

theorem Change.unchanged (config : (t.custody = s.custody ∧ t.base = s.base) ∧ t.quote = s.quote)
    (supplies : ∀ coin, t.supply coin = s.supply coin)
    (row : (((((((((t.side k = s.side k ∧ t.placed k = s.placed k) ∧
      t.minimum k = s.minimum k) ∧ t.remaining k = s.remaining k) ∧ t.input k = s.input k) ∧
      t.output k = s.output k) ∧ t.claimed k = s.claimed k) ∧ t.status k = s.status k) ∧
      t.skips k = s.skips k) ∧ (t.owner k).isSome = (s.owner k).isSome) ∧
      (t.owner k).getD t.custody = (s.owner k).getD s.custody) : Change s t k 0 0 := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨side,placed⟩,min⟩,remaining⟩,input⟩,output⟩,claimed⟩,status⟩,_⟩,present⟩,fallback⟩ := row
  have owner : t.owner k = s.owner k := by
    cases h : t.owner k <;> cases g : s.owner k <;> simp [h,g] at present fallback ⊢
    exact fallback
  exact ⟨owner,⟨side,placed,min⟩,config,supplies,by decide,by omega,by omega,by omega,
    by omega,by omega,fun _ => status,by omega⟩

private theorem closing (h : Close s t k r) : Change s t k r 0 := by
  have refund := h.refund
  obtain ⟨_,before,after,payment⟩ := refund.paid
  have owner := after.trans before.symm
  have amount := payment.amount
  cases h with
  | cancel _ h | stale h =>
    obtain ⟨⟨⟨⟨side,placed⟩,min⟩,input⟩,output⟩ := h.recorded
    have returned := h.refund
    have empty := h.cleared
    have claimed := h.kept
    exact ⟨owner,⟨side,placed,min⟩,h.config,h.supplies,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega,by omega⟩

private theorem claiming (h : Claim s t k x p) : Change s t k 0 p := by
  obtain ⟨⟨⟨⟨side,placed⟩,min⟩,input⟩,output⟩ := h.recorded
  have owner := h.receipt.owner.2.trans h.receipt.owner.1.symm
  have empty := h.remaining
  have claimed := h.paid
  have due := h.due
  have positive := h.positive
  exact ⟨owner,⟨side,placed,min⟩,h.config,h.supplies,by omega,by omega,by omega,
    by omega,by omega,by omega,fun _ => h.receipt.terminal.2.2,by omega⟩

/-- Only scheduling this very key can escape the existing-row equations.
    A close or payout requires a recorded owner even when the refund is zero. -/
theorem Step.change_or_schedule (step : Step k s t r p) :
    Change s t k r p ∨
    (r = 0 ∧ p = 0 ∧ ∃ a d side minimum, Schedule s t k a d side minimum) := by
  cases step with
  | quiet h => exact .inl <| Change.unchanged h.config h.supplies (h.rows k)
  | tick h c => exact .inl <| Change.ofOrder (h.order k) c h.supplies
  | @schedule j x d side minimum h =>
    by_cases same : k = j
    · subst j
      exact .inr ⟨rfl,rfl,x,d,side,minimum,h⟩
    exact .inl <| Change.unchanged h.config h.supplies (h.others k same)
  | @close j _ h =>
    split
    · next eq => subst j; exact .inl (closing h)
    · next ne =>
        cases h with
        | cancel _ g | stale g => exact .inl <| Change.unchanged g.config g.supplies (g.others k ne)
  | @claim j _ _ h =>
    split
    · next eq => subst j; exact .inl (claiming h)
    · next ne => exact .inl <| Change.unchanged h.config h.supplies (h.others k ne)

theorem Step.change (step : Step k s t r p) (existsAt : s.owner k = some a) :
    Change s t k r p := by
  rcases step.change_or_schedule with change | ⟨_,_,_,_,_,_,start⟩
  · exact change
  rw [start.escrowed.1] at existsAt
  contradiction

theorem Change.trans (first : Change s t k r p) (last : Change t u k r' p') :
    Change s u k (r + r') (p + p') := by
  obtain ⟨a,⟨b,c,d⟩,⟨⟨e,f⟩,g⟩,h,i,j,l,q,v,w,live,x⟩ := first
  obtain ⟨a',⟨b',c',d'⟩,⟨⟨e',f'⟩,g'⟩,h',i',j',l',q',v',w',live',x'⟩ := last
  refine ⟨a'.trans a,⟨b'.trans b,c'.trans c,d'.trans d⟩,
    ⟨⟨e'.trans e,f'.trans f⟩,g'.trans g⟩,fun coin => (h' coin).trans (h coin),
    by omega,by omega,by omega,fun bound => q' (q bound),by omega,by omega,
    fun pos => (live' pos).trans (live (by omega)),?_⟩
  intro grew empty noRefund
  by_cases final : t.input k < u.input k
  · have limit := x' final empty (by omega)
    omega
  have limit := x (by omega) (by omega) (by omega)
  omega

theorem Trace.change (trace : Trace k s t r p) (owner : s.owner k = some a) :
    Change s t k r p := by
  induction trace with
  | start => constructor <;> simp
  | next _ step ih =>
    exact ih.trans (step.change (ih.owner.trans owner))

/-- Positive totals can only arise from a direct call that actually
    transfers those units to the recorded owner at the observed boundary. -/
theorem Step.payments (step : Step k s t r p) (owner : s.owner k = some a) :
    (0 < r → Payment s t s.custody a (s.inCoin k) r) ∧
    (0 < p → Payment s t s.custody a (s.outCoin k) p) ∧
    (r = 0 ∨ p = 0) := by
  cases step with
  | quiet _ | tick _ _ | schedule _ => simp
  | @close j _ h =>
    split
    · next eq =>
        subst j
        obtain ⟨x,before,_,payment⟩ := h.refund.paid
        have same := Option.some.inj (before.symm.trans owner)
        subst x
        exact ⟨fun _ => payment,by simp,Or.inr rfl⟩
    · simp
  | @claim j x _ h =>
    split
    · next eq =>
        subst j
        have same := Option.some.inj (h.receipt.owner.1.symm.trans owner)
        subst x
        exact ⟨by simp,fun _ => h.receipt.paid,Or.inl rfl⟩
    · simp

/-- Every intermediate payment uses the original account, asset pair and
    direction. In particular a cleanup caller cannot replace the payee. -/
theorem Trace.next_payments (before : Trace k b s r p) (owner : b.owner k = some a)
    (step : Step k s t r' p') :
    (0 < r' → Payment s t b.custody a (b.inCoin k) r') ∧
    (0 < p' → Payment s t b.custody a (b.outCoin k) p') ∧
    (r' = 0 ∨ p' = 0) := by
  have prior := before.change owner
  have paid := step.payments (prior.owner.trans owner)
  obtain ⟨⟨custody,base⟩,quote⟩ := prior.config
  simpa only [Book.inCoin,Book.outCoin,prior.terms.1,custody,base,quote] using paid

/-- The paid totals are derived from the calls. Neither the opening nor the
    closing ledger supplies a guessed refund or output amount. -/
theorem Schedule.account (start : Schedule s b k a d side minimum)
    (calls : Trace k b t r p) :
    t.owner k = some a ∧ t.placed k = d ∧ t.side k = side ∧ t.minimum k = minimum ∧
    t.custody = s.custody ∧ t.base = s.base ∧ t.quote = s.quote ∧
    (∀ coin, t.supply coin = s.supply coin) ∧
    0 ≤ r ∧ 0 ≤ p ∧ 0 ≤ t.input k ∧ t.remaining k + t.input k + r = d ∧
    t.claimed k = p ∧ p + t.unclaimed k = t.output k ∧ 0 ≤ t.unclaimed k ∧
    (t.remaining k = 0 → r = 0 → minimum ≤ t.output k) := by
  obtain ⟨_,owner,positive,_⟩ := start.escrowed
  have change := calls.change owner
  obtain ⟨⟨custody,base⟩,quote⟩ := change.config
  obtain ⟨⟨custody₀,base₀⟩,quote₀⟩ := start.config
  obtain ⟨dir,placed,price⟩ := change.terms
  have amounts := change.positive
  have principal := change.principal
  have claimed := change.claimed
  have reset := start.reset
  have limit := start.placed
  have due := change.due (by omega)
  have growth := change.forward
  have funded := start.funded
  refine ⟨change.owner.trans owner,placed.trans start.placed.1,dir.trans start.direction.2,
    price.trans start.placed.2,custody.trans custody₀,base.trans base₀,quote.trans quote₀,
    fun c => (change.supplies c).trans (start.supplies c),amounts.1,amounts.2,by omega,
    by omega,by omega,?_,?_,?_⟩
  · unfold TickPublic.View.unclaimed
    omega
  · unfold TickPublic.View.unclaimed
    omega
  · intro empty none
    have paid := change.limit (by omega) empty none
    omega

/-- A nonnegative final quantity suffices for the deposit bound at every
    prefix, including prefixes separated by actions on other orders. -/
theorem Schedule.at_prefix (start : Schedule s b k a d side minimum)
    (before : Trace k b t r p) (after : Trace k t u r' p') (valid : 0 ≤ u.remaining k) :
    0 ≤ t.remaining k ∧ 0 ≤ t.input k ∧ 0 ≤ r ∧ t.input k + r ≤ d ∧
    0 ≤ p ∧ p ≤ t.output k := by
  have account := start.account before
  have last := after.change account.1
  have positive := last.positive
  have forward := last.forward
  have principal := last.principal
  unfold TickPublic.View.unclaimed at account
  omega

theorem Trace.no_replacement (calls : Trace k s t r p) (owner : s.owner k = some a) :
    ¬ Schedule t u k x d side minimum := by
  intro again
  have kept := (calls.change owner).owner.trans owner
  rw [again.escrowed.1] at kept
  contradiction

/-- Once no input remains, every later call together can refund zero
    and can pay at most the outstanding output. -/
theorem Trace.closed (calls : Trace k s t r p) (owner : s.owner k = some a)
    (empty : s.remaining k = 0) (entitled : s.claimed k ≤ s.output k)
    (valid : 0 ≤ t.remaining k) :
    r = 0 ∧ t.remaining k = 0 ∧ t.input k = s.input k ∧ t.output k = s.output k ∧
    0 ≤ p ∧ p ≤ s.unclaimed k ∧ t.unclaimed k + p = s.unclaimed k := by
  have change := calls.change owner
  have positive := change.positive
  have principal := change.principal
  have forward := change.forward
  have exchange := change.exchange
  have claimed := change.claimed
  have due := change.due entitled
  unfold TickPublic.View.unclaimed
  omega

theorem Claim.no_more_payments (claim : Claim s b k a p) (empty : s.remaining k = 0)
    (calls : Trace k b t r' p') (valid : 0 ≤ t.remaining k) :
    r' = 0 ∧ p' = 0 ∧ t.unclaimed k = 0 ∧ ∀ endBook y amount, ¬ Claim t endBook k y amount := by
  have receipt := claim.receipt
  have zero := receipt.cleared
  have entitled : b.claimed k ≤ b.output k := by
    unfold TickPublic.View.unclaimed at zero
    omega
  have closed := calls.closed receipt.owner.2 (receipt.remaining.trans empty) entitled valid
  refine ⟨by omega,by omega,by omega,?_⟩
  intro endBook y q again
  have amount := again.receipt.amount
  omega

/-- A second close cannot return funds, even after other users act.
    This statement allows for calls that merely close an empty record. -/
theorem Close.no_more_refunds (close : Close s b k r) (calls : Trace k b t r' p')
    (valid : 0 ≤ t.remaining k) :
    r' = 0 ∧ t.remaining k = 0 ∧ ∀ u q, Close t u k q → q = 0 := by
  obtain ⟨_,_,owner,_⟩ := close.refund.paid
  have change := calls.change owner
  have empty := close.refund.empty
  have forward := change.forward
  have positive := change.positive
  have principal := change.principal
  refine ⟨by omega,by omega,?_⟩
  intro u q later
  have amount := later.refund.amount
  omega

theorem Step.payout (step : Step k s t r p) (positive : 0 < p) :
    ∃ x, Claim s t k x p := by
  cases step with
  | @claim j x _ claim =>
    by_cases same : k = j
    · subst j
      exact ⟨x,by simpa using claim⟩
    · simp [same] at positive
  | quiet _ | tick _ _ | close _ | schedule _ => omega

/-- A successful claim after scheduling forces exhaustion. A positive
    remaining amount would still have the opening live status. -/
theorem Schedule.exhausted (start : Schedule s b k a d side minimum)
    (calls : Trace k b t r p) (claim : Claim t u k x p')
    (valid : 0 ≤ t.remaining k) : t.remaining k = 0 := by
  have prior := calls.change start.escrowed.2.1
  by_cases positive : 0 < t.remaining k
  · have live := (prior.live positive).trans start.live
    have terminal := claim.receipt.terminal.1
    omega
  omega

/-- If any positive payout has occurred, no unclaimed output or input
    remains at the end of the observed calls. -/
theorem Schedule.paid (start : Schedule s b k a d side minimum)
    (calls : Trace k b t r p) (valid : 0 ≤ t.remaining k) (positive : 0 < p) :
    t.remaining k = 0 ∧ t.claimed k = t.output k := by
  induction calls with
  | start => omega
  | @next mid last r p r' p' before step ih =>
    have owner := (before.change start.escrowed.2.1).owner.trans start.escrowed.2.1
    have change := step.change owner
    have principal := change.principal
    have forward := change.forward
    have amounts := change.positive
    have previous : 0 ≤ mid.remaining k := by omega
    by_cases justPaid : 0 < p'
    · obtain ⟨_,claim⟩ := step.payout justPaid
      have empty := start.exhausted before claim previous
      have cleared := claim.receipt.cleared
      unfold TickPublic.View.unclaimed at cleared
      omega
    · obtain ⟨empty,claimed⟩ := ih previous (by omega)
      have exchange := change.exchange
      have paid := change.claimed
      omega

/-- Every successful claim arising from a scheduled order is the unique
    claim, goes to its depositor, and pays the entire output. Typed final
    input suffices even with intervening calls on other orders. -/
theorem Schedule.single_claim {last : Book n m} {q refund payout : Int}
    (start : Schedule s b k a d side minimum)
    (before : Trace k b t r p) (claim : Claim t u k x q)
    (after : Trace k u last refund payout) (valid : 0 ≤ last.remaining k) :
    x = a ∧ p = 0 ∧ q = t.output k ∧ t.remaining k = 0 ∧
    refund = 0 ∧ payout = 0 ∧ last.unclaimed k = 0 ∧
    (∀ endBook y amount, ¬ Claim last endBook k y amount) := by
  have receipt := claim.receipt
  have change := after.change receipt.owner.2
  have principal := change.principal
  have forward := change.forward
  have amounts := change.positive
  have kept := receipt.remaining
  have previous : 0 ≤ t.remaining k := by omega
  have empty := start.exhausted before claim previous
  have account := start.account before
  have who := Option.some.inj (receipt.owner.1.symm.trans account.1)
  have due := receipt.amount
  unfold TickPublic.View.unclaimed at due
  have none : p = 0 := by
    by_cases positive : 0 < p
    · have prior := (start.paid before previous positive).2
      omega
    omega
  exact ⟨who,none,by omega,empty,claim.no_more_payments empty after valid⟩

end SoraSwap.TwammPayments
