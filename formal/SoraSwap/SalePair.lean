/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SaleCustody

/-!
Refinement of SaleCustody with a fixed executor. One deployed factory
pins one executor address, whose configuration view is assumed faithful
and stable. Cache entries for that address are populated together on a
successful configuration or contribution. Failed transactions roll back.
The executor's pause flag and configured factory are not checked by
assert_seed_pair. This history does not include seeding, init_sale,
external ledger writes or changes to the projection's fixed terms.
-/
namespace SoraSwap.SalePair

open SaleCustody.Projection
open SaleLifecycle.Projection
variable {n : Nat}

namespace Projection

structure Pair where
  base : Ledger.Asset
  quote : Ledger.Asset
  deriving DecidableEq

structure Executor (n : Nat) where
  pair : Pair
  account : Fin n
  owner : Fin n
  factory : Fin n
  guardian : Fin n

def setup (e : Executor n) : Option Pair :=
  if e.pair.base ≠ e.pair.quote ∧ e.account ≠ e.owner ∧ e.factory ≠ e.owner ∧
     e.factory ≠ e.account ∧ e.guardian ≠ e.owner ∧ e.guardian ≠ e.account ∧
     e.guardian ≠ e.factory then some e.pair else none

def checkPair (e : Executor n) (cache : Option Pair) (c : SaleIssuance.Terms n) :=
  let p := cache.getD e.pair
  if c.payment = p.base ∧ c.token = p.quote then some p else none

def configure (e : Executor n) (cache : Option Pair) (c : SaleIssuance.Terms n)
    (s : Launchpad.Sale) (caller : Fin n) (payment tokens : Nat) : Option Pair := do
  if caller ≠ c.owner ∨ s.phase = .seeded then none else
  let p ← checkPair e cache c
  if 0 < payment ∧ 0 < tokens then some p else none

def purchase (e : Executor n) (cache : Option Pair) (c : SaleIssuance.Terms n)
    (auth : Ledger.Admit n) (s : SaleIssuance.State n) (buyer : Fin n)
    (active fresh : Bool) (height paid : Nat) : Option (SaleIssuance.State n × Pair) := do
  let p ← checkPair e cache c
  let out ← SaleIssuance.Projection.contribute c auth s buyer active fresh true height paid
  return (out, p)

inductive History (e : Executor n) (f : Factory n) (origin : Ledger.State n) :
    Ledger.State n → List Nat → Book → Option Pair → Prop
  | init : setup e = some e.pair → History e f origin origin [] empty none
  | create {l : Ledger.State n} {names : List Nat} {b : Book} {id : Nat} {cache : Option Pair}
      {s : SaleIssuance.State n} {a : SaleIssuance.Status n} {auth : Ledger.Admit n} :
      History e f origin l names b cache → (f.terms id).factory = f.account →
      SaleIssuance.Projection.create (f.terms id) (status a names b id) auth l = some s →
      History e f origin s.ledger (id :: names) (addSale b id s.sale) cache
  | configure {l : Ledger.State n} {names : List Nat} {b : Book} {id : Nat}
      {cache : Option Pair} {p : Pair} {caller : Fin n} {payment tokens : Nat} :
      History e f origin l names b cache → id ∈ names →
      Projection.configure e cache (f.terms id) (b.sale id) caller payment tokens = some p →
      History e f origin l names b (some p)
  | pay {l : Ledger.State n} {names : List Nat} {b : Book} {id : Nat}
      {cache : Option Pair} {p : Pair} {s : SaleIssuance.State n} {auth : Ledger.Admit n}
      {buyer : Fin n} {active fresh : Bool} {height paid : Nat} :
      History e f origin l names b cache → id ∈ names →
      purchase e cache (f.terms id) auth (row f l b id) buyer active fresh height paid = some (s, p) →
      History e f origin s.ledger names (record b id s.sale) (some p)
  | close {l : Ledger.State n} {names : List Nat} {b t : Book} {cache : Option Pair}
      {id now caller : Nat} {byOwner : Bool} :
      History e f origin l names b cache →
      request (config f) now caller id byOwner b = some t → History e f origin l names t cache
  | tick {l : Ledger.State n} {names : List Nat} {b : Book} {cache : Option Pair} {now limit : Nat} :
      History e f origin l names b cache →
      History e f origin l names (SaleLifecycle.Projection.tick (config f) now limit b).1 cache

end Projection

open Projection

variable {e : Executor n} {cache : Option Pair} {p : Pair} {c : SaleIssuance.Terms n}
  {f : Factory n} {l origin : Ledger.State n} {names : List Nat} {b : Book}
  {s t : SaleIssuance.State n} {auth : Ledger.Admit n} {buyer : Fin n}
  {active fresh : Bool} {height paid : Nat}

structure Coherent (e : Executor n) (cache : Option Pair) : Prop where
  ready : setup e = some e.pair
  correct : cache = none ∨ cache = some e.pair

def Compatible (p : Pair) (c : SaleIssuance.Terms n) : Prop :=
  c.payment = p.base ∧ c.token = p.quote ∧ c.payment ≠ c.token

theorem checked (h : Coherent e cache) (ok : checkPair e cache c = some p) :
    p = e.pair ∧ Compatible e.pair c := by
  have distinct := h.ready
  unfold setup at distinct
  split at distinct
  · rename_i conditions
    rcases h.correct with rfl | rfl <;>
      simp [checkPair] at ok <;> unfold Compatible <;> grind
  · contradiction

theorem payment_iff (h : Coherent e cache) :
    purchase e cache c auth s buyer active fresh height paid = some (t, p) ↔
    p = e.pair ∧ Compatible e.pair c ∧
    SaleIssuance.Projection.contribute c auth s buyer active fresh true height paid = some t := by
  unfold purchase
  constructor
  · intro ok
    obtain ⟨q, selected, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨out, moved, done⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj done
    obtain ⟨same, matchesPair⟩ := checked h selected
    exact ⟨same, matchesPair, moved⟩
  · rintro ⟨rfl, ⟨base, quoteEq, _⟩, moved⟩
    rcases h.correct with rfl | rfl <;> simp [checkPair, base, quoteEq, moved]

theorem wrong_pair (h : Coherent e cache) (wrong : ¬Compatible e.pair c) :
    purchase e cache c auth s buyer active fresh height paid = none := by
  cases result : purchase e cache c auth s buyer active fresh height paid with
  | none => rfl
  | some pair =>
    obtain ⟨out, selected⟩ := pair
    exact False.elim (wrong ((payment_iff h).mp result).2.1)

theorem Projection.History.coherent (trace : History e f origin l names b cache) :
    Coherent e cache := by
  induction trace with
  | init ready => exact ⟨ready, Or.inl rfl⟩
  | create _ _ _ ih | close _ _ ih | tick _ ih => exact ih
  | pay _ _ ok ih =>
    exact ⟨ih.ready, .inr (congrArg some ((payment_iff ih).mp ok).1)⟩
  | configure _ _ ok ih =>
    unfold Projection.configure at ok
    split at ok
    · cases ok
    obtain ⟨q, selected, more⟩ := Option.bind_eq_some_iff.mp ok
    split at more
    · cases more
      exact ⟨ih.ready, .inr (congrArg some (checked ih selected).1)⟩
    · cases more

theorem Projection.History.custody (trace : History e f origin l names b cache) :
    SaleCustody.History f origin l names b := by
  induction trace with
  | init => exact .init
  | create _ vault ok ih => exact .create ih vault ok
  | pay earlier known ok ih => exact .pay ih known ((payment_iff earlier.coherent).mp ok).2.2
  | configure _ _ _ ih => exact ih
  | close _ ok ih => exact .close ih ok
  | tick _ ih => exact .tick ih

theorem Projection.History.safe (trace : History e f origin l names b cache)
    (backed : Ledger.Backed origin) : SaleCustody.Safe f origin l names b :=
  trace.custody.safe backed

private theorem successful {α : Type} {p : Prop} [Decidable p] {v : Option α} {x : α}
    (ok : (if p then v else none) = some x) : v = some x := by
  split at ok
  · exact ok
  · cases ok

theorem Projection.History.funded (trace : History e f origin l names b cache)
    (backed : Ledger.Backed origin) (id : Nat) (raised : 0 < (b.sale id).raised) :
    cache = some e.pair ∧ Compatible e.pair (f.terms id) := by
  induction trace with
  | init => simp [empty, Launchpad.initial] at raised
  | @create l names b x cache row a auth prior vault ok ih =>
    by_cases same : id = x
    · simp [addSale, same, (SaleIssuance.accepted ok).2.2.1, Launchpad.initial] at raised
    · exact ih (by simpa [addSale, same] using raised)
  | configure previous known ok ih =>
    exact ⟨(History.configure previous known ok).coherent.correct.resolve_left (by simp), (ih raised).2⟩
  | @pay l names b x cache p row auth buyer active fresh height paid prior known ok ih =>
    obtain ⟨same, supported, _⟩ := (payment_iff prior.coherent).mp ok
    refine ⟨congrArg some same, ?_⟩
    by_cases eq : id = x
    · exact eq.symm ▸ supported
    · exact (ih (by simpa [record, eq] using raised)).2
  | close _ ok ih =>
    unfold request at ok
    rw [← Option.some.inj (successful ok)] at raised
    simp only [closeAt] at raised
    apply ih
    split at raised
    · rename_i same
      rw [same]
      exact raised
    · exact raised
  | @tick l names b cache now limit prior ih =>
    apply ih
    rcases (SaleLifecycle.tick_ok (now := now) (prior.safe backed).indexed.sound limit).1.rows id with
      ⟨_, eq⟩ | ⟨_, _, _, eq⟩ <;> rw [eq] at raised <;> exact raised

/-- All admitted names, including closed ones, retain a distinct definition
    whose one permitted mint has been consumed. This part does not depend
    on the choice of executor. -/
structure Minted (f : Factory n) (l : Ledger.State n) (names : List Nat) : Prop where
  closed : ∀ i ∈ names, l.policy (f.terms i).token = .closed
  unique : ∀ i ∈ names, ∀ j ∈ names, (f.terms i).token = (f.terms j).token → i = j

theorem minted (trace : SaleCustody.History f origin l names b) (backed : Ledger.Backed origin) :
    Minted f l names := by
  induction trace with
  | init => exact ⟨by simp, by simp⟩
  | close _ _ ih | tick _ ih => exact ih
  | @create l names b id issued a auth prior _ ok ih =>
    have batch := (SaleIssuance.accepted ok).2.1
    have closed := (SaleIssuance.issuance ok (prior.safe backed).backed).2.2.2.2.2.2
    have fresh : l.policy (f.terms id).token = .absent := by
      simp only [SaleIssuance.Projection.issue, List.cons_append, Ledger.run] at batch
      obtain ⟨_, reg, _⟩ := Option.bind_eq_some_iff.mp batch
      simp [Ledger.step, Ledger.allowed] at reg
      exact reg.1.2.1
    have different (i : Nat) (hi : i ∈ names) : (f.terms id).token ≠ (f.terms i).token := by
      intro same
      rw [same, ih.closed i hi] at fresh
      contradiction
    constructor
    · intro i member
      rcases List.mem_cons.mp member with rfl | old
      · exact closed
      simpa [Ledger.commit, batch] using (Ledger.closed_forever (ih.closed i old)
        auth (SaleIssuance.Projection.issue (f.terms id))).1
    · intro i hi j hj equal
      rcases List.mem_cons.mp hi with rfl | ai <;> rcases List.mem_cons.mp hj with rfl | aj
      · rfl
      · exact False.elim (different j aj equal)
      · exact False.elim (different i ai equal.symm)
      · exact ih.unique i ai j aj equal
  | @pay l names b id out buyer auth active fresh pair height paid prior _ ok ih =>
    refine ⟨?_, ih.unique⟩
    intro i hi
    unfold SaleIssuance.Projection.contribute at ok
    dsimp only [row] at ok
    obtain ⟨after, moved, rfl⟩ := Option.map_eq_some_iff.mp (successful ok)
    simpa [Ledger.commit, Ledger.run, moved] using
      (Ledger.closed_forever (ih.closed i hi) auth
        [⟨(f.terms id).payment, .transfer buyer (f.terms id).factory paid⟩]).1

/-- At most one newly issued sale can receive payments via a fixed executor.
    The argument relies on fresh asset registration and excludes init_sale. -/
theorem Projection.History.one_funded_sale (trace : History e f origin l names b cache)
    (backed : Ledger.Backed origin) {i j : Nat} (hi : i ∈ names) (hj : j ∈ names)
    (first : 0 < (b.sale i).raised) (second : 0 < (b.sale j).raised) : i = j := by
  have x := (trace.funded backed i first).2.2.1
  have y := (trace.funded backed j second).2.2.1
  exact (minted trace.custody backed).unique i hi j hj (x.trans y.symm)

end SoraSwap.SalePair
