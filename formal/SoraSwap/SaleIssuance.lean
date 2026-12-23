/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Launchpad
import SoraSwap.Flows

/-!
Token sales created by SaleFactory. Quantities and prices are in units
of 10⁻²⁸. The new definition admits all 28 digits. Assume the runtime
resolves the asset and domain, caller, configuration, sale and executor
pair correctly. The allocation list projects away identifiers and owners.
-/
namespace SoraSwap.SaleIssuance
open Ledger Launchpad

variable {n : Nat}

structure Terms (n : Nat) where
  owner : Fin n
  factory : Fin n
  treasury : Fin n
  token : Asset
  payment : Asset
  supply : Nat
  claims : Nat
  seed : Nat
  price : Nat
  soft : Nat
  hard : Nat
  start : Nat
  finish : Nat

structure Status (n : Nat) where
  caller : Fin n
  enabled : Bool
  fresh : Bool
  height : Nat
  duration : Nat
  index : Nat

structure State (n : Nat) where
  ledger : Ledger.State n
  sale : Sale
  initialSupply : Nat

namespace Projection

def unit := 10 ^ 28

def approved (c : Terms n) (a : Status n) : Bool := decide (
  c.owner = a.caller ∧ 0 < c.supply ∧ c.claims + c.seed ≤ c.supply ∧
  a.enabled ∧ a.fresh ∧ 0 < c.price ∧ 0 < c.soft ∧ c.soft ≤ c.hard ∧
  c.start > a.height ∧ c.finish > c.start ∧ c.start - a.height ≤ a.duration ∧
  1 ≤ a.index ∧ a.index ≤ 64 ∧ c.treasury ≠ c.factory ∧
  c.claims ≥ Pricing.up (c.hard * unit) c.price)

def issue (c : Terms n) : List (Op n) :=
  let rest := c.supply - c.claims - c.seed
  [⟨c.token, .registerOnce⟩, ⟨c.token, .mint c.factory c.supply⟩] ++
    if rest > 0 then [⟨c.token, .transfer c.factory c.treasury rest⟩] else []

def create (c : Terms n) (a : Status n) (auth : Admit n) (l : Ledger.State n) :
    Option (State n) :=
  if approved c a then
    (run auth l (issue c)).map fun out => ⟨out, initial c.claims c.seed, c.supply⟩
  else none

/-- Project a contribution to this existing 28-place sale. -/
def contribute (c : Terms n) (auth : Admit n) (s : State n) (buyer : Fin n)
    (enabled fresh pair : Bool) (height paid : Nat) : Option (State n) :=
  let next := s.sale.raised + paid
  let bought := Pricing.down (paid * unit) c.price 1
  if enabled ∧ fresh ∧ s.sale.phase = .collecting ∧ height < c.start ∧
      paid > 0 ∧ pair ∧ next ≤ c.hard ∧ bought > 0 ∧ buyer ≠ c.factory then
    (step auth s.ledger ⟨c.payment, .transfer buyer c.factory paid⟩).map fun out =>
      { s with ledger := out, sale := { s.sale with
        book := ⟨paid, bought, 0, 0⟩ :: s.sale.book
        raised := next
        sold := s.sale.sold + bought } }
  else none

end Projection

open Projection

variable {l : Ledger.State n} {auth : Admit n} {a : Status n}
  {c : Terms n} {s t : State n} {buyer : Fin n} {enabled fresh pair : Bool} {height paid : Nat}

theorem accepted (ok : create c a auth l = some s) :
    approved c a ∧ run auth l (issue c) = some s.ledger ∧
    s.sale = initial c.claims c.seed ∧ s.initialSupply = c.supply := by
  unfold create at ok
  split at ok
  · rename_i guards
    obtain ⟨out, batch, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨guards, batch, rfl, rfl⟩
  · contradiction

private theorem fresh_asset (ok : create c a auth l = some s) :
    l.policy c.token = .absent ∧ l.supply c.token = 0 := by
  have batch := (accepted ok).2.1
  simp only [issue, List.cons_append, run] at batch
  obtain ⟨_, reg, _⟩ := Option.bind_eq_some_iff.mp batch
  simp [step, allowed] at reg
  exact reg.1.2

theorem empty_balance (ok : create c a auth l = some s) (backed : Backed l)
    (i : Fin n) : l.balance c.token i = 0 := by
  have zero := (backed c.token).trans (fresh_asset ok).2
  have mem := List.mem_map_of_mem (f := l.balance c.token) (List.mem_finRange i)
  generalize (List.finRange n).map (l.balance c.token) = xs at zero mem
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rw [List.sum_cons] at zero
    rcases List.mem_cons.mp mem with head | rest
    · omega
    · exact ih (by omega) rest

theorem issuance (ok : create c a auth l = some s) (backed : Backed l) :
    a.caller = c.owner ∧ a.fresh ∧ c.treasury ≠ c.factory ∧
    s.ledger.supply c.token = s.initialSupply ∧
    s.ledger.balance c.token c.factory = s.sale.inventory + s.sale.seed ∧
    s.ledger.balance c.token c.treasury = c.supply - c.claims - c.seed ∧
    s.ledger.policy c.token = .closed := by
  obtain ⟨guards, batch, sale, supply⟩ := accepted ok
  simp only [approved, decide_eq_true_eq] at guards
  obtain ⟨owner, _, cap, _, new, _, _, _, _, _, _, _, _, sep, _⟩ := guards
  have equal : issue c = Flows.launch c.token c.factory c.treasury c.supply c.claims c.seed := by
    unfold issue Flows.launch
    simp only [show (c.supply - c.claims - c.seed > 0) ↔ c.claims + c.seed < c.supply by omega]
  rw [equal] at batch
  rw [supply, sale]
  exact ⟨owner.symm, new, sep, Flows.launch_allocation (Ne.symm sep) cap
    (empty_balance ok backed) (fresh_asset ok).2 batch⟩

theorem no_reissuance (ok : create c a auth l = some s) (backed : Backed l)
    (host : Admit n) (ops : List (Op n)) :
    (commit host s.ledger ops).policy c.token = .closed ∧
    (commit host s.ledger ops).supply c.token ≤ c.supply := by
  obtain ⟨_, _, _, supply, _, _, closed⟩ := issuance ok backed
  rw [← (accepted ok).2.2.2, ← supply]
  exact closed_forever closed host ops

/-- Registration and mint are rolled back if the final treasury transfer fails. -/
theorem treasury_rollback {u : Ledger.State n}
    (prefixDone : run auth l [⟨c.token, .registerOnce⟩, ⟨c.token, .mint c.factory c.supply⟩] = some u)
    (positive : c.supply - c.claims - c.seed > 0)
    (reject : step auth u ⟨c.token, .transfer c.factory c.treasury
      (c.supply - c.claims - c.seed)⟩ = none) :
    create c a auth l = none ∧ commit auth l (issue c) = l := by
  have trace : run auth l (issue c) = none := by
    simp only [run] at prefixDone
    obtain ⟨mid, reg, rest⟩ := Option.bind_eq_some_iff.mp prefixDone
    obtain ⟨out, mint, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [issue, positive, run, reg, mint, reject]
  simp [create, commit, trace]

theorem paid_allocation
    (ok : contribute c auth s buyer enabled fresh pair height paid = some t) :
    enabled ∧ fresh ∧ pair ∧ height < c.start ∧ buyer ≠ c.factory ∧ 0 < paid ∧
    0 < Pricing.down (paid * unit) c.price 1 ∧
    t.ledger.balance c.payment buyer + paid = s.ledger.balance c.payment buyer ∧
    t.ledger.balance c.payment c.factory = s.ledger.balance c.payment c.factory + paid ∧
    t.sale.book = ⟨paid, Pricing.down (paid * unit) c.price 1, 0, 0⟩ :: s.sale.book ∧
    Launchpad.Step c.hard s.sale t.sale paid 0 0 0 := by
  unfold contribute at ok
  dsimp only at ok
  split at ok
  · rename_i guards
    obtain ⟨on, new, active, time, amount, supported, room, positive, sep⟩ := guards
    obtain ⟨_, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
    have delta := (exact_step moved).2.1
    refine ⟨on, new, supported, time, sep, amount, positive, ?_, ?_, rfl,
      .contribute _ _ active room⟩
    · simpa [credit, debit, sep] using (delta buyer).2
    · simpa [credit, debit, Ne.symm sep] using (delta c.factory).2
  · contradiction

/-- Coverage holds even if the payment and sale IDs coincide. In that case
    the two obligations must fit the very same factory balance. -/
structure Covered (c : Terms n) (s : State n) : Prop where
  backed : Backed s.ledger
  valid : Valid c.hard s.sale
  positive : 0 < c.price
  terms : c.hard * unit ≤ c.claims * c.price
  claims : s.sale.inventory = c.claims
  seed : s.sale.seed = c.seed
  priceBound : s.sale.sold * c.price ≤ s.sale.raised * unit
  held : ∀ coin,
    (if coin = c.token then c.claims + c.seed else 0) +
    (if coin = c.payment then s.sale.raised else 0) ≤ s.ledger.balance coin c.factory
  supply : s.ledger.supply c.token = c.supply
  closed : s.ledger.policy c.token = .closed

private theorem start (ok : create c a auth l = some s) (backed : Backed l) : Covered c s := by
  obtain ⟨guards, batch, sale, supply⟩ := accepted ok
  simp only [approved, decide_eq_true_eq] at guards
  obtain ⟨_, _, _, _, _, price, _, _, _, _, _, _, _, _, cap⟩ := guards
  obtain ⟨_, _, _, actual, held, _, closed⟩ := issuance ok backed
  have after := batch_preserves auth (issue c) backed
  simp only [commit, batch, Option.getD_some] at after
  refine ⟨after, ?_, price, (Pricing.ceil_iff _ _ _ price).mp cap, ?_, ?_, ?_, ?_,
    actual.trans supply, closed⟩
  · rw [sale]
    exact (accounting (.start _ _)).1
  · rw [sale]; rfl
  · rw [sale]; rfl
  · simp [sale, initial]
  · intro coin
    by_cases same : coin = c.token
    · simp [same, held, sale, initial]
    · simp [same, sale, initial]

private theorem add (prev : Covered c s)
    (ok : contribute c auth s buyer enabled fresh pair height paid = some t) : Covered c t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, stepSale⟩ := paid_allocation ok
  have valid := (Launchpad.preserves prev.valid stepSale).1
  unfold contribute at ok
  dsimp only at ok
  split at ok
  · rename_i guards
    obtain ⟨_, _, _, _, _, _, _, _, sep⟩ := guards
    obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨Ledger.preserves moved prev.backed, valid, prev.positive, prev.terms,
      prev.claims, prev.seed, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add prev.priceBound (Pricing.floor_spec _ _ _ prev.positive (by decide)).1
    · intro coin
      have hold := prev.held coin
      dsimp only
      by_cases same : coin = c.payment
      · subst coin
        have delta := ((exact_step moved).2.1 c.factory).2
        simp [credit, debit, Ne.symm sep] at delta
        simp only [ite_true] at hold ⊢
        omega
      · simpa [same, (frame moved coin same).2.2] using hold
    · dsimp only
      by_cases same : c.token = c.payment
      · have eq := (exact_step moved).2.2
        simp [destroyed, issued, ← same] at eq
        exact eq.trans prev.supply
      · exact (frame moved _ same).2.1.trans prev.supply
    · dsimp only
      by_cases same : c.token = c.payment
      · have eq := transfer_policy moved
        rw [← same] at eq
        exact eq.trans prev.closed
      · exact (frame moved _ same).1.trans prev.closed
  · contradiction

/-- One issuance and any sequence of admitted contributions to this sale. -/
inductive Collection (c : Terms n) : State n → Prop
  | create {l : Ledger.State n} {a : Status n} {auth : Admit n} {s : State n} :
      Backed l → Projection.create c a auth l = some s → Collection c s
  | contribute {s t : State n} {auth : Admit n} {buyer : Fin n}
      {enabled fresh pair : Bool} {height paid : Nat} :
      Collection c s →
      Projection.contribute c auth s buyer enabled fresh pair height paid = some t →
      Collection c t

/-- The ceiling at the hard cap covers even a fragmented collection
    of individually rounded-down purchases. No seed inventory is needed. -/
theorem inventory (calls : Collection c s) :
    Covered c s ∧ s.sale.sold ≤ s.sale.inventory := by
  have holds : Covered c s := by
    induction calls with
    | create backed ok => exact start ok backed
    | contribute _ ok ih => exact add ih ok
  refine ⟨holds, ?_⟩
  rw [holds.claims]
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans holds.priceBound
    (Nat.le_trans (Nat.mul_le_mul_right _ holds.valid.cap) holds.terms)) holds.positive

end SoraSwap.SaleIssuance
