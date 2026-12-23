/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SaleCustody

/-!
A buyer can settle only the allocation identified by the runtime lookup.
An owner's withdrawal retains all unclaimed vested and future entitlements.
Successful unseeded sales past their deadlines project to refundable. This
uses monotone block heights. The contract stores the original deadline.
-/
namespace SoraSwap.SalePayout
open Launchpad
open SaleCustody.Projection (Factory record)
variable {n : Nat}

namespace Projection

structure Ticket (n : Nat) where
  buyer : Fin n
  left : Launchpad.Book
  item : Allocation
  right : Launchpad.Book

inductive Request (n : Nat) where
  | claim (a : Ticket n)
  | refund (a : Ticket n)
  | withdraw

def lookup (s : Sale) : Request n → Prop
  | .claim a | .refund a => s.book = a.left ++ a.item :: a.right
  | .withdraw => True

def beneficiary (c : SaleIssuance.Terms n) : Request n → Fin n
  | .claim a | .refund a => a.buyer
  | .withdraw => c.owner

def asset (c : SaleIssuance.Terms n) : Request n → Ledger.Asset
  | .refund _ => c.payment
  | _ => c.token

def expire (s : Sale) (now : Nat) :=
  match s.phase with
  | .ready deadline => if deadline < now then { s with phase := .refundable } else s
  | _ => s

def amount (s : Sale) (start finish now tick : Nat) : Request n → Option (Sale × Nat)
  | .claim a =>
    let p := a.item
    let target := vested p.bought start finish now tick
    let q := target - p.claimed
    if p.refunded = 0 ∧ s.phase = .seeded ∧ target > p.claimed ∧ s.inventory ≥ q then
      some ({ s with
        book := a.left ++ { p with claimed := target } :: a.right
        inventory := s.inventory - q, claimed := s.claimed + q }, q)
    else none
  | .refund a =>
    let p := a.item
    if s.phase = .refundable ∧ p.refunded = 0 ∧ p.claimed = 0 ∧ p.paid > 0 then
      some ({ s with
        book := a.left ++ { p with refunded := p.paid } :: a.right
        refunded := s.refunded + p.paid }, p.paid)
    else none
  | .withdraw =>
    let keep := reserve s
    let q := s.inventory - keep + s.seed
    if (s.phase = .seeded ∨ s.phase = .refundable) ∧ s.inventory ≥ keep ∧ q > 0 then
      some ({ s with inventory := keep, seed := 0 }, q)
    else none

def payout (c : SaleIssuance.Terms n) (s : Sale) (l : Ledger.State n) (auth : Ledger.Admit n)
    (caller : Fin n) (now tick : Nat) (r : Request n) : Option (Ledger.State n × Sale × Nat) :=
  if caller = beneficiary c r ∧ caller ≠ c.factory then do
    let (next, q) ← amount (expire s now) c.start c.finish now tick r
    let out ← Ledger.step auth l ⟨asset c r, .transfer c.factory caller q⟩
    some (out, next, q)
  else none

end Projection

open Projection
variable {s t : Sale} {now tick q : Nat} {c : SaleIssuance.Terms n} {r : Request n}
  {l out : Ledger.State n} {auth : Ledger.Admit n} {caller : Fin n}

/-- The sale amount is aligned to the queried unit. A created token sale
    with 28 decimal places has tick one. -/
def aligned (tick : Nat) : Request n → Prop
  | .claim a => tick ∣ a.item.bought
  | _ => True

theorem expiration (valid : Valid c.hard s) (slot : lookup s r) (now : Nat) :
    Valid c.hard (expire s now) ∧ lookup (expire s now) r ∧
    cash (expire s now) = cash s ∧ stock (expire s now) = stock s := by
  unfold expire
  split
  · rename_i deadline waiting
    split
    · rename_i late
      obtain ⟨v, p, k⟩ := preserves valid (.expire deadline now waiting late)
      refine ⟨v, ?_, p, k⟩
      cases r <;> exact slot
    · exact ⟨valid, slot, rfl, rfl⟩
  · exact ⟨valid, slot, rfl, rfl⟩

private theorem accepted (slot : lookup s r) (window : c.start < c.finish)
    (positive : tick > 0) (scale : aligned tick r)
    (sent : amount s c.start c.finish now tick r = some (t, q)) :
    0 < q ∧ Step c.hard s t 0 (match r with | .refund _ => q | _ => 0)
      0 (match r with | .refund _ => 0 | _ => q) := by
  cases r with
  | claim a =>
    simp only [amount] at sent
    split at sent
    · rename_i guards
      obtain ⟨_, seeded, more, _⟩ := guards
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj sent)
      exact ⟨Nat.sub_pos_of_lt more, .claim _ _ _ slot seeded _ more (vesting window positive scale).1⟩
    · cases sent
  | refund a =>
    simp only [amount] at sent
    split at sent
    · rename_i guards
      obtain ⟨failed, fresh, _, paid⟩ := guards
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj sent)
      exact ⟨paid, .refund _ _ _ slot failed fresh paid⟩
    · cases sent
  | withdraw =>
    simp only [amount] at sent
    split at sent
    · rename_i guards
      obtain ⟨final, _, paid⟩ := guards
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj sent)
      exact ⟨paid, .withdraw final⟩
    · cases sent

def allocated (c : SaleIssuance.Terms n) (s : Sale) (a : Nat) :=
  (if a = c.token then stock s else 0) + (if a = c.payment then cash s else 0)

structure Paid (c : SaleIssuance.Terms n) (s t : Sale) (l out : Ledger.State n)
    (caller : Fin n) (r : Request n) (q : Nat) : Prop where
  authorized : caller = beneficiary c r
  separated : caller ≠ c.factory
  positive : 0 < q
  valid : Valid c.hard t
  credit : out.balance (asset c r) caller = l.balance (asset c r) caller + q
  debit : ∀ a, out.balance a c.factory + (if a = asset c r then q else 0) = l.balance a c.factory
  assigned : ∀ a, allocated c t a + (if a = asset c r then q else 0) = allocated c s a
  backing : Ledger.Backed l → Ledger.Backed out
  supply : ∀ a, out.supply a = l.supply a

theorem paid (valid : Valid c.hard s) (slot : lookup s r) (window : c.start < c.finish)
    (positive : tick > 0) (scale : aligned tick r)
    (ok : payout c s l auth caller now tick r = some (out, t, q)) :
    Paid c s t l out caller r q := by
  unfold payout at ok
  split at ok
  · rename_i guards
    obtain ⟨who, sep⟩ := guards
    simp only [bind, Option.bind] at ok
    cases plan : amount (expire s now) c.start c.finish now tick r with
    | none => simp [plan] at ok
    | some pair =>
      obtain ⟨next, value⟩ := pair
      rw [plan] at ok
      cases moved : Ledger.step auth l ⟨asset c r, .transfer c.factory caller value⟩ with
      | none => simp [moved] at ok
      | some result =>
        simp only [moved, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl, rfl⟩ := ok
        obtain ⟨v, place, money, tokens⟩ := expiration valid slot now
        obtain ⟨pos, op⟩ := accepted place window positive scale plan
        obtain ⟨after, cashEq, stockEq⟩ := preserves v op
        have delta := (Ledger.exact_step moved).2.1
        refine ⟨who, sep, pos, after, ?_, ?_, ?_, Ledger.preserves moved, ?_⟩
        · simpa [Ledger.credit, Ledger.debit, sep] using (delta caller).2
        · intro a
          by_cases eq : a = asset c r
          · simpa [eq, Ledger.credit, Ledger.debit, Ne.symm sep] using (delta c.factory).2
          · simp [eq, (Ledger.frame moved a eq).2.2]
        · intro a
          rw [money] at cashEq
          rw [tokens] at stockEq
          cases r <;> simp only [allocated, asset, Nat.add_zero] at cashEq stockEq ⊢ <;>
            grind
        · intro a
          by_cases eq : a = asset c r
          · simpa [eq, Ledger.destroyed, Ledger.issued] using (Ledger.exact_step moved).2.2
          · exact (Ledger.frame moved a eq).2.1
  · cases ok

/-- Re-read the same allocation after updating its stored counters. -/
def reread (q : Nat) : Request n → Request n
  | .claim a => .claim { a with item := { a.item with claimed := a.item.claimed + q } }
  | .refund a => .refund { a with item := { a.item with refunded := q } }
  | .withdraw => .withdraw

theorem no_second (start finish : Nat)
    (done : amount s start finish now tick r = some (t, q)) :
    lookup t (reread q r) ∧ amount t start finish now tick (reread q r) = none := by
  cases r with
  | claim a =>
    simp only [amount] at done
    split at done
    · rename_i guards
      obtain ⟨_, _, more, _⟩ := guards
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
      simp [lookup, amount, reread, Nat.add_sub_of_le (Nat.le_of_lt more)]
    · cases done
  | refund a =>
    simp only [amount] at done
    split at done
    · rename_i guards
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
      simp [lookup, amount, reread, Nat.ne_of_gt guards.2.2.2]
    · cases done
  | withdraw =>
    simp only [amount] at done
    split at done
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
      simp [lookup, amount, reread, reserve]
    · cases done

private theorem finalized (done : amount s c.start c.finish now tick r = some (t, q)) :
    t.phase = .seeded ∨ t.phase = .refundable := by
  cases r <;> simp only [amount] at done <;> split at done
  all_goals first | contradiction | obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
  all_goals simp only; grind

theorem no_replay (ok : payout c s l auth caller now tick r = some (out, t, q))
    (other : Ledger.Admit n) (who : Fin n) :
    lookup t (reread q r) ∧ payout c t out other who now tick (reread q r) = none := by
  unfold payout at ok
  split at ok
  · simp only [bind, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨updated, amountPaid⟩, plan, sent⟩ := ok
    simp only [Option.some.injEq, Prod.mk.injEq] at sent
    obtain ⟨_, _, _, rfl, rfl⟩ := sent
    have same : expire updated now = updated := by
      rcases finalized plan with eq | eq <;> simp [expire, eq]
    have again := no_second c.start c.finish plan
    exact ⟨again.1, by simp [payout, same, again.2]⟩
  · cases ok

theorem refunded_forever (a : Ticket n) (pos : 0 < q) (later : Nat) :
    payout c s l auth caller later tick (reread q (.refund a)) = none := by
  simp [payout, amount, reread, Nat.ne_of_gt pos]

variable {f : Factory n} {origin : Ledger.State n} {names : List Nat}
  {b : SaleLifecycle.Projection.Book} {id : Nat}

def dueFor (f : Factory n) (b : SaleLifecycle.Projection.Book) (a id : Nat) :=
  allocated (f.terms id) (b.sale id) a

structure Pool (f : Factory n) (origin l : Ledger.State n) (names : List Nat)
    (b : SaleLifecycle.Projection.Book) : Prop where
  unique : names.Nodup
  backed : Ledger.Backed l
  rows : ∀ x ∈ names, (f.terms x).factory = f.account ∧ Valid (f.terms x).hard (b.sale x)
  balance : ∀ a, l.balance a f.account =
    origin.balance a f.account + (names.map (dueFor f b a)).sum

theorem start (prior : SaleCustody.Safe f origin l names b) : Pool f origin l names b := by
  refine ⟨prior.unique, prior.backed, fun x hx =>
    ⟨(prior.prices x hx).1, prior.indexed.sound.backing x⟩, ?_⟩
  intro a
  rw [prior.balances]
  have same : names.map (SaleCustody.Projection.assigned f b a) = names.map (dueFor f b a) := by
    apply List.map_congr_left
    intro x hx
    have p := (prior.prices x hx).2
    simp [SaleCustody.Projection.assigned, dueFor, allocated, stock, cash, p.beforeSeed, p.refunded]
  rw [SaleCustody.Projection.total, same]

/-- Replace one row after a batch, preserving every other sale's backing.
    The row and the ledger must decrease by the same total for every asset. -/
theorem Pool.reduce (pool : Pool f origin l names b) (known : id ∈ names)
    (valid : Valid (f.terms id).hard t) (backing : Ledger.Backed out)
    (delta : Nat → Nat)
    (ledger : ∀ a, out.balance a f.account + delta a = l.balance a f.account)
    (assigned : ∀ a, allocated (f.terms id) t a + delta a = allocated (f.terms id) (b.sale id) a) :
    Pool f origin out names (record b id t) := by
  obtain ⟨vault, _⟩ := pool.rows id known
  refine ⟨pool.unique, backing, ?_, ?_⟩
  · intro x hx
    by_cases eq : x = id
    · simpa [eq, record, vault] using valid
    · simpa [record, eq] using pool.rows x hx
  · intro a
    have debit := ledger a
    rw [pool.balance] at debit
    have change : (names.map (dueFor f b a)).sum =
        (names.map (dueFor f (record b id t) a)).sum + delta a := by
      apply SaleCustody.sum_change _ _ pool.unique known
      · intro x ne
        simp [dueFor, record, ne]
      · simpa [dueFor, record] using (assigned a).symm
    rw [change] at debit
    omega

theorem Pool.release (pool : Pool f origin l names b) (known : id ∈ names)
    (ok : Paid (f.terms id) (b.sale id) t l out caller r q) :
    Pool f origin out names (record b id t) := by
  apply pool.reduce known ok.valid (ok.backing pool.backed)
    (fun a => if a = asset (f.terms id) r then q else 0) _ ok.assigned
  rw [← (pool.rows id known).1]
  exact ok.debit

theorem settle (pool : Pool f origin l names b) (known : id ∈ names)
    (slot : lookup (b.sale id) r) (window : (f.terms id).start < (f.terms id).finish)
    (positive : tick > 0) (scale : aligned tick r)
    (ok : payout (f.terms id) (b.sale id) l auth caller now tick r = some (out, t, q)) :
    Pool f origin out names (record b id t) ∧ Paid (f.terms id) (b.sale id) t l out caller r q := by
  have proof := paid (pool.rows id known).2 slot window positive scale ok
  exact ⟨pool.release known proof, proof⟩

end SoraSwap.SalePayout
