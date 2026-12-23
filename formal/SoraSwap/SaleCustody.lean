/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SaleLifecycle
import SoraSwap.SaleIssuance

/-!
Shared factory custody from token creation through closing. No external
ledger changes, activation, withdrawals, claims, or refunds in this history.
Names persist when the open slot is released. Terms are fixed per name.
-/
namespace SoraSwap.SaleCustody
open SaleLifecycle SaleLifecycle.Projection
open SaleIssuance.Projection (unit)
variable {n : Nat}

namespace Projection

structure Factory (n : Nat) where
  account : Fin n
  terms : Nat → SaleIssuance.Terms n
  grace : Nat

def config (f : Factory n) : Terms :=
  ⟨fun i => (f.terms i).start, fun i => (f.terms i).soft, fun i => (f.terms i).hard,
   f.grace, fun i => (f.terms i).owner.val⟩

def status (a : SaleIssuance.Status n) (names : List Nat) (b : Book) (id : Nat) :=
  { a with index := b.table.count + 1, fresh := decide (id ∉ names) }

def row (f : Factory n) (l : Ledger.State n) (b : Book) (id : Nat) : SaleIssuance.State n :=
  ⟨l, b.sale id, (f.terms id).supply⟩

def record (b : Book) (id : Nat) (s : Launchpad.Sale) :=
  { b with sale := fun x => if x = id then s else b.sale x }

def assigned (f : Factory n) (b : Book) (asset id : Nat) :=
  let s := b.sale id
  (if asset = (f.terms id).token then s.inventory + s.seed else 0) +
    (if asset = (f.terms id).payment then s.raised else 0)

def total (f : Factory n) (b : Book) (asset : Nat) (names : List Nat) :=
  (names.map (assigned f b asset)).sum

end Projection
open Projection

variable {f : Factory n} {l origin : Ledger.State n} {b t : Book}
  {names : List Nat} {id now : Nat} {s : SaleIssuance.State n}
  {auth : Ledger.Admit n} {a : SaleIssuance.Status n}

/-- The same terms determine the sale's creation, purchases and close.
    A host refusal contributes no committed transition. -/
inductive History (f : Factory n) (origin : Ledger.State n) :
    Ledger.State n → List Nat → Book → Prop
  | init : History f origin origin [] empty
  | create {l : Ledger.State n} {names : List Nat} {b : Book} {id : Nat}
      {s : SaleIssuance.State n} {a : SaleIssuance.Status n} {auth : Ledger.Admit n} :
      History f origin l names b → (f.terms id).factory = f.account →
      SaleIssuance.Projection.create (f.terms id) (status a names b id) auth l = some s →
      History f origin s.ledger (id :: names) (addSale b id s.sale)
  | pay {l : Ledger.State n} {names : List Nat} {b : Book} {id : Nat}
      {s : SaleIssuance.State n} {buyer : Fin n} {auth : Ledger.Admit n}
      {active fresh pair : Bool} {height paid : Nat} :
      History f origin l names b → id ∈ names →
      SaleIssuance.Projection.contribute (f.terms id) auth (row f l b id)
        buyer active fresh pair height paid = some s →
      History f origin s.ledger names (record b id s.sale)
  | close {l : Ledger.State n} {names : List Nat} {b t : Book}
      {id now caller : Nat} {byOwner : Bool} :
      History f origin l names b →
      request (config f) now caller id byOwner b = some t → History f origin l names t
  | tick {l : Ledger.State n} {names : List Nat} {b : Book} {now limit : Nat} :
      History f origin l names b →
      History f origin l names (SaleLifecycle.Projection.tick (config f) now limit b).1

structure Priced (c : SaleIssuance.Terms n) (s : Launchpad.Sale) : Prop where
  beforeSeed : s.phase ≠ .seeded
  refunded : s.refunded = 0
  positive : 0 < c.price
  cap : c.hard * unit ≤ s.inventory * c.price
  sold : s.sold * c.price ≤ s.raised * unit

structure Safe (f : Factory n) (origin l : Ledger.State n) (names : List Nat) (b : Book) : Prop where
  indexed : Indexed (config f) names b
  unique : names.Nodup
  backed : Ledger.Backed l
  prices : ∀ x ∈ names, (f.terms x).factory = f.account ∧ Priced (f.terms x) (b.sale x)
  balances : ∀ asset, l.balance asset f.account =
    origin.balance asset f.account + total f b asset names

theorem Safe.enough (h : Safe f origin l names b) (known : id ∈ names) :
    (b.sale id).sold ≤ (b.sale id).inventory := by
  have p := (h.prices id known).2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans p.sold
    (Nat.le_trans (Nat.mul_le_mul_right _ (h.indexed.sound.backing id).cap) p.cap)) p.positive

private theorem issue_delta (ok :
    SaleIssuance.Projection.create (f.terms id) (status a names b id) auth l = some s)
    (backed : Ledger.Backed l) (vault : (f.terms id).factory = f.account) (asset : Nat) :
    s.ledger.balance asset f.account = l.balance asset f.account +
      assigned f (addSale b id s.sale) asset id := by
  obtain ⟨_, batch, initial, _⟩ := SaleIssuance.accepted ok
  by_cases eq : asset = (f.terms id).token
  · subst asset
    have held := (SaleIssuance.issuance ok backed).2.2.2.2.1
    rw [vault] at held
    simp [assigned, addSale, held, SaleIssuance.empty_balance ok backed, initial, Launchpad.initial]
  · have delta := (Accounting.exact_batch asset f.account batch).1
    unfold SaleIssuance.Projection.issue at delta
    dsimp only at delta
    split at delta <;>
      simpa [Accounting.sumFor, Ne.symm eq, assigned, addSale, eq, initial, Launchpad.initial] using delta

theorem Safe.create (h : Safe f origin l names b) (vault : (f.terms id).factory = f.account)
    (ok : SaleIssuance.Projection.create (f.terms id) (status a names b id) auth l = some s) :
    Safe f origin s.ledger (id :: names) (addSale b id s.sale) := by
  obtain ⟨guards, _, sale, _⟩ := SaleIssuance.accepted ok
  simp only [SaleIssuance.Projection.approved, status, decide_eq_true_eq] at guards
  obtain ⟨_, _, _, _, fresh, _, _, _, _, _, _, _, space, _, _⟩ := guards
  have covered := (SaleIssuance.inventory (.create h.backed ok)).1
  refine ⟨admit_sale h.indexed fresh space covered.valid (by rw [sale]; rfl),
    List.nodup_cons.mpr ⟨fresh, h.unique⟩, covered.backed, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · simp only [addSale, ite_true]
      exact ⟨vault, by simp [sale, Launchpad.initial], by rw [sale]; rfl,
        covered.positive, by rw [covered.claims]; exact covered.terms, covered.priceBound⟩
    · have ne : x ≠ id := fun eq => fresh (eq ▸ old)
      simpa [addSale, ne] using h.prices x old
  · intro asset
    have keep : names.map (assigned f (addSale b id s.sale) asset) =
        names.map (assigned f b asset) := by
      apply List.map_congr_left
      intro x hx
      have ne : x ≠ id := fun eq => fresh (eq ▸ hx)
      simp [assigned, addSale, ne]
    rw [issue_delta ok h.backed vault, h.balances]
    simp only [total, List.map_cons, List.sum_cons, keep]
    omega

theorem sum_change (p q : Nat → Nat) (nd : names.Nodup) (known : id ∈ names)
    (only : ∀ x, x ≠ id → q x = p x) (delta : Nat) (changed : q id = p id + delta) :
    (names.map q).sum = (names.map p).sum + delta := by
  induction names with
  | nil => simp at known
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases eq : x = id
    · subst x
      have same : xs.map q = xs.map p :=
        List.map_congr_left fun y hy => only y (fun e => fresh (e ▸ hy))
      rw [same, changed]
      omega
    · rw [only x eq, ih tail ((List.mem_cons.mp known).resolve_left (Ne.symm eq))]
      omega

private theorem updated (h : Indexed (config f) names b) (v : Launchpad.Sale)
    (same : v.phase = (b.sale id).phase) (ok : Launchpad.Valid (f.terms id).hard v) :
    Indexed (config f) names (record b id v) := by
  have phases : ∀ x, ((record b id v).sale x).phase = (b.sale x).phase := by
    intro x
    by_cases eq : x = id <;> simp [record, eq, same]
  refine ⟨⟨h.sound.dense, fun x live => (phases x).trans (h.sound.active x live), ?_⟩,
    h.limit, fun x => by rw [phases]; exact h.lookup x⟩
  intro x
  by_cases eq : x = id
  · simpa [record, eq, config] using ok
  · simpa [record, eq] using h.sound.backing x

private theorem successful {α : Type} {p : Prop} [Decidable p] {v : Option α} {x : α}
    (ok : (if p then v else none) = some x) : v = some x := by
  split at ok
  · exact ok
  · cases ok

theorem Safe.pay {buyer : Fin n} {active fresh pair : Bool} {height paid : Nat}
    (h : Safe f origin l names b) (known : id ∈ names)
    (ok : SaleIssuance.Projection.contribute (f.terms id) auth (row f l b id)
      buyer active fresh pair height paid = some s) :
    Safe f origin s.ledger names (record b id s.sale) := by
  obtain ⟨vault, price⟩ := h.prices id known
  obtain ⟨_, _, _, _, _, _, _, _, received, _, step⟩ := SaleIssuance.paid_allocation ok
  have valid := (Launchpad.preserves (h.indexed.sound.backing id) step).1
  unfold SaleIssuance.Projection.contribute at ok
  dsimp only [row] at ok
  · obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp (successful ok)
    dsimp only [row] at valid received ⊢
    rw [vault] at received
    refine ⟨updated h.indexed _ rfl valid, h.unique, Ledger.preserves moved h.backed, ?_, ?_⟩
    · intro x hx
      by_cases eq : x = id
      · subst x
        simp only [record, ite_true]
        refine ⟨vault, price.beforeSeed, price.refunded, price.positive, price.cap, ?_⟩
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add price.sold (Pricing.floor_spec _ _ _ price.positive (by decide)).1
      · simpa [record, eq] using h.prices x hx
    · intro asset
      let delta := if asset = (f.terms id).payment then paid else 0
      have balance : out.balance asset f.account = l.balance asset f.account + delta := by
        by_cases eq : asset = (f.terms id).payment
        · simpa [delta, eq] using received
        · simp [delta, eq, (Ledger.frame moved asset eq).2.2]
      rw [balance, h.balances, Nat.add_assoc]
      congr 1
      unfold total
      symm
      apply sum_change _ _ h.unique known _ delta
      · simp only [assigned, record, ite_true]
        unfold delta
        by_cases eq : asset = (f.terms id).payment <;> simp [eq, Nat.add_assoc]
      · intro x ne
        simp [assigned, record, ne]

/-- Both kinds of close change a phase, never removing the associated
    inventory or payments from the total. -/
private theorem close_rows (h : Safe f origin l names b) (idx : Indexed (config f) names t)
    (rows : ∀ x, t.sale x = b.sale x ∨ t.sale x = finish (config f) now x (b.sale x)) :
    Safe f origin l names t := by
  refine ⟨idx, h.unique, h.backed, ?_, ?_⟩
  · intro x hx
    obtain ⟨vault, price⟩ := h.prices x hx
    rcases rows x with eq | eq <;> rw [eq]
    · exact ⟨vault, price⟩
    · exact ⟨vault, by simp only [finish]; split <;> simp, price.refunded,
        price.positive, price.cap, price.sold⟩
  · intro asset
    rw [h.balances]
    have same : assigned f t asset = assigned f b asset := by
      funext x
      rcases rows x with eq | eq <;> simp [assigned, eq, finish]
    rw [total, total, same]

theorem Safe.close {caller : Nat} {byOwner : Bool}
    (h : Safe f origin l names b) (ok : request (config f) now caller id byOwner b = some t) :
    Safe f origin l names t := by
  apply close_rows (now := now) h (indexed_request h.indexed caller byOwner ok)
  intro x
  unfold request at ok
  · cases successful ok
    simp only [closeAt]
    split
    · rename_i eq
      rw [← eq]
      exact .inr rfl
    · exact .inl rfl

theorem Safe.tick (h : Safe f origin l names b) (now limit : Nat) :
    Safe f origin l names (SaleLifecycle.Projection.tick (config f) now limit b).1 := by
  apply close_rows (now := now) h (indexed_tick h.indexed limit now)
  intro x
  rcases (tick_ok (now := now) h.indexed.sound limit).1.rows x with ⟨_, eq⟩ | ⟨_, _, _, eq⟩
  · exact .inl eq
  · exact .inr eq

theorem History.safe (trace : History f origin l names b) (backed : Ledger.Backed origin) :
    Safe f origin l names b := by
  induction trace with
  | init => exact ⟨start, List.nodup_nil, backed, by simp, by simp [total]⟩
  | create _ vault ok ih => exact ih.create vault ok
  | pay _ known ok ih => exact ih.pay known ok
  | close _ ok ih => exact ih.close ok
  | tick _ ih => exact ih.tick _ _

end SoraSwap.SaleCustody
