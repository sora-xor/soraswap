/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SalePair
import SoraSwap.SalePayout

/-!
Allocation records keyed by Name, abstracted as Nat. Each committed
purchase or payout has its actual ledger snapshots. Other operations may
change the ledger and the sale between those calls. Assume faithful map
lookup, atomicity and the sale book split for that allocation. The buyer
and all monetary fields are taken from the current stored record.
-/
namespace SoraSwap.SaleTickets
open SaleCustody.Projection (Factory)
open SalePayout.Projection (Ticket Request lookup asset payout)
open SalePair.Projection (Executor Pair purchase)
variable {n : Nat}

namespace Projection

structure Allocation (n : Nat) where
  sale : Nat
  buyer : Fin n
  paid : Nat
  bought : Nat

structure Row (n : Nat) where
  original : Allocation n
  claimed : Nat
  refunded : Bool

abbrev Table (n : Nat) := Nat → Option (Row n)

def put (m : Table n) (key : Nat) (r : Row n) : Table n :=
  fun k => if k = key then some r else m k

def issue (c : SaleIssuance.Terms n) (id : Nat) (buyer : Fin n) (paid : Nat) : Row n :=
  ⟨⟨id,buyer,paid,Pricing.down (paid * SaleIssuance.Projection.unit) c.price 1⟩,0,false⟩

def select (r : Row n) (left right : Launchpad.Book) (refund : Bool) : Request n :=
  let a := r.original
  let item : Launchpad.Allocation :=
    ⟨a.paid,a.bought,r.claimed,if r.refunded then a.paid else 0⟩
  let ticket : Ticket n := ⟨a.buyer,left,item,right⟩
  if refund then .refund ticket else .claim ticket

def advance (r : Row n) (refund : Bool) (q : Nat) :=
  if refund then { r with refunded := true } else { r with claimed := r.claimed + q }

end Projection
open Projection

/-- A credit is observed at the call that performed the transfer.
    Unrelated incoming transfers do not count towards the entitlement. -/
structure Credit (n : Nat) where
  refund : Bool
  recipient : Fin n
  coin : Nat
  qty : Nat
  before : Ledger.State n
  after : Ledger.State n

def exactCredit (f : Factory n) (a : Allocation n) (x : Credit n) :=
  let terms := f.terms a.sale
  x.recipient = a.buyer ∧ x.coin = (if x.refund then terms.payment else terms.token) ∧
  0 < x.qty ∧ x.after.balance x.coin a.buyer = x.before.balance x.coin a.buyer + x.qty

def total (refund : Bool) (xs : List (Credit n)) :=
  (xs.map fun x => if x.refund = refund then x.qty else 0).sum

/-- A single successful purchase fixes this allocation's owner and
    proves the simultaneous buyer debit and factory credit. -/
structure Charged (f : Factory n) (a : Allocation n) : Prop where
  positive : 0 < a.paid
  purchased : 0 < a.bought
  amount : a.bought = Pricing.down (a.paid * SaleIssuance.Projection.unit) (f.terms a.sale).price 1
  receipt : ∃ (s t : SaleIssuance.State n) (auth : Ledger.Admit n) (active fresh : Bool) (height : Nat),
    SaleIssuance.Projection.contribute (f.terms a.sale) auth s a.buyer active fresh true height a.paid = some t ∧
    t.ledger.balance (f.terms a.sale).payment a.buyer + a.paid =
      s.ledger.balance (f.terms a.sale).payment a.buyer ∧
    t.ledger.balance (f.terms a.sale).payment (f.terms a.sale).factory =
      s.ledger.balance (f.terms a.sale).payment (f.terms a.sale).factory + a.paid

structure Sound (f : Factory n) (r : Row n) (xs : List (Credit n)) : Prop where
  issued : Charged f r.original
  delivered : ∀ x ∈ xs, exactCredit f r.original x
  claims : total false xs = r.claimed
  returns : total true xs = if r.refunded then r.original.paid else 0
  limit : r.claimed ≤ r.original.bought
  exclusive : r.refunded → r.claimed = 0

abbrev Journal (n : Nat) := Nat → List (Credit n)

def append (j : Journal n) (k : Nat) (x : Credit n) : Journal n :=
  fun i => if i = k then x :: j i else j i

variable {f : Factory n} {e : Executor n} {cache : Option Pair} {m : Table n} {j : Journal n}
  {r : Row n} {key : Nat}

/-- A journal is proof data. It is not an additional public log. -/
inductive History (f : Factory n) (e : Executor n) : Table n → Journal n → Prop
  | init : History f e (fun _ => none) (fun _ => [])
  | buy {m : Table n} {j : Journal n} {k id paid height : Nat} {buyer : Fin n}
      {cache : Option Pair} {pair : Pair} {auth : Ledger.Admit n} {active : Bool}
      {s t : SaleIssuance.State n} :
      History f e m j → SalePair.Coherent e cache →
      purchase e cache (f.terms id) auth s buyer active (m k).isNone height paid = some (t,pair) →
      History f e (put m k (issue (f.terms id) id buyer paid)) j
  | pay {m : Table n} {j : Journal n} {k now tick q : Nat} {r : Row n} {caller : Fin n}
      {auth : Ledger.Admit n} {refund : Bool} {s t : Launchpad.Sale}
      {l out : Ledger.State n} {left right : Launchpad.Book} :
      History f e m j → m k = some r →
      Launchpad.Valid (f.terms r.original.sale).hard s →
      lookup s (select r left right refund) →
      (f.terms r.original.sale).start < (f.terms r.original.sale).finish →
      0 < tick → SalePayout.aligned tick (select r left right refund) →
      payout (f.terms r.original.sale) s l auth caller now tick (select r left right refund) =
        some (out,t,q) →
      History f e (put m k (advance r refund q))
        (append j k ⟨refund,caller,asset (f.terms r.original.sale) (select r left right refund),q,l,out⟩)

private theorem paid_bounds {c : SaleIssuance.Terms n} {s t : Launchpad.Sale}
    {l out : Ledger.State n} {auth : Ledger.Admit n} {caller : Fin n} {refund : Bool}
    {left right : Launchpad.Book} {now tick q : Nat}
    (pos : 0 < r.original.paid) (window : c.start < c.finish) (tickPos : 0 < tick)
    (scale : SalePayout.aligned tick (select r left right refund))
    (ok : payout c s l auth caller now tick (select r left right refund) = some (out,t,q)) :
    r.refunded = false ∧
    (if refund then r.claimed = 0 ∧ q = r.original.paid
     else r.claimed + q ≤ r.original.bought) := by
  unfold payout at ok
  split at ok
  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨⟨next, val⟩, plan, _, _, _, _, rfl⟩ := ok
    cases refund
    · have aligned : tick ∣ r.original.bought := scale
      have upper := (Launchpad.vesting (now := now) window tickPos aligned).1
      cases flag : r.refunded <;>
        simp [select, SalePayout.Projection.amount, flag, Nat.ne_of_gt pos] at plan <;> grind
    · cases flag : r.refunded <;>
        simp [select, SalePayout.Projection.amount, flag, Nat.ne_of_gt pos] at plan <;> grind
  · cases ok

theorem History.audit (h : History f e m j) (k : Nat) :
    match m k with
    | none => j k = []
    | some a => Sound f a (j k) := by
  induction h with
  | init => rfl
  | @buy m j key id paid height buyer cache pair auth active s t _ good ok ih =>
    by_cases same : k = key
    · subst k
      obtain ⟨_, _, purchaseOk⟩ := (SalePair.payment_iff good).mp ok
      obtain ⟨_, fresh, _, _, _, pos, bought, debit, credit, _, _⟩ :=
        SaleIssuance.paid_allocation purchaseOk
      have absent : m key = none := Option.isNone_iff_eq_none.mp fresh
      rw [absent] at ih
      simp only [put, ite_true]
      have empty : j key = [] := ih
      rw [empty]
      exact ⟨⟨pos, bought, rfl, s, t, auth, active, (m key).isNone, height, purchaseOk, debit, credit⟩,
        by simp, rfl, rfl, Nat.zero_le _, by simp [issue]⟩
    · simpa only [put, ite_eq_right same] using ih
  | @pay m j key now tick q row caller auth refund s t l out left right _ found valid slot window
      tickPos scale ok ih =>
    by_cases same : k = key
    · subst k
      rw [found] at ih
      have old : Sound f row (j key) := ih
      let req := select row left right refund
      let c := f.terms row.original.sale
      let tx : Credit n := ⟨refund,caller,asset c req,q,l,out⟩
      have paid := SalePayout.paid valid slot window tickPos scale ok
      have recipient := paid.authorized
      have buyer : caller = row.original.buyer := by
        cases refund <;> exact recipient
      have delivered : exactCredit f row.original tx := by
        refine ⟨buyer, ?_, paid.positive, ?_⟩
        · cases refund <;> rfl
        · dsimp only [tx, req, c]
          rw [← buyer]
          exact paid.credit
      obtain ⟨fresh, bounds⟩ := paid_bounds old.issued.positive window tickPos scale ok
      have returns := old.returns
      rw [fresh] at returns
      have all : ∀ x ∈ tx :: j key, exactCredit f row.original x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact delivered
        · exact old.delivered x hx
      simp only [put, append, ite_true]
      cases refund
      · refine ⟨old.issued, all, ?_, ?_, bounds, by simp [advance, fresh]⟩
        · simpa [total, advance, Nat.add_comm] using congrArg (· + q) old.claims
        · simpa [total, advance] using old.returns
      · simp only [ite_true] at bounds
        refine ⟨old.issued, all, ?_, ?_, old.limit, fun _ => bounds.1⟩
        · simpa [total, advance] using old.claims
        · simp [total, advance, bounds.2] at returns ⊢
          exact returns
    · simpa only [put, append, ite_eq_right same] using ih

theorem rights (h : History f e m j) (found : m key = some r) :
    Sound f r (j key) := by
  have ok := h.audit key
  rw [found] at ok
  exact ok

theorem exclusive (h : History f e m j) (found : m key = some r) :
    (total false (j key) ≤ r.original.bought ∧ total true (j key) = 0) ∨
    (total false (j key) = 0 ∧ total true (j key) = r.original.paid) := by
  have ok := rights h found
  rw [ok.claims, ok.returns]
  cases flag : r.refunded
  · exact Or.inl ⟨ok.limit, rfl⟩
  · exact Or.inr ⟨ok.exclusive flag, rfl⟩

theorem no_overwrite (found : m key = some r) (good : SalePair.Coherent e cache)
    (c : SaleIssuance.Terms n) (auth : Ledger.Admit n) (s : SaleIssuance.State n)
    (caller : Fin n) (active : Bool) (now paid : Nat) :
    purchase e cache c auth s caller active (m key).isNone now paid = none := by
  cases ok : purchase e cache c auth s caller active (m key).isNone now paid with
  | none => rfl
  | some pair =>
    obtain ⟨t, selected⟩ := pair
    have fresh := (SaleIssuance.paid_allocation ((SalePair.payment_iff good).mp ok).2.2).2.1
    simp [found] at fresh

/-- Every credit for this name goes to the buyer who made the
    purchase, regardless of which other names were updated meanwhile. -/
theorem recipient (h : History f e m j) (x : Credit n) (member : x ∈ j key) :
    ∃ current, m key = some current ∧ Charged f current.original ∧
      exactCredit f current.original x := by
  have valid := h.audit key
  cases found : m key with
  | none =>
    rw [found] at valid
    have empty : j key = [] := valid
    simp [empty] at member
  | some current =>
    have ok := rights h found
    exact ⟨current, rfl, ok.issued, ok.delivered x member⟩

end SoraSwap.SaleTickets
