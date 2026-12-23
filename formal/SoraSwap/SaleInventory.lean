/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SaleActivation

/-!
Owner deposits and the composite finalize_sale_activation operation.
All stored names, terms, balances and contract identities are assumed
to resolve to the corresponding fields. Failed calls are atomic.
-/
namespace SoraSwap.SaleInventory
open SalePayout
open SaleLifecycle.Projection (Book request)
open SaleCustody.Projection (Factory config record)
open SaleActivation.Projection (Route activate seeded)
variable {n : Nat}

namespace Projection

def deposit (c : SaleIssuance.Terms n) (s : Launchpad.Sale) (l : Ledger.State n)
    (auth : Ledger.Admit n) (caller : Fin n) (seed : Bool) (amount : Nat) :=
  if caller = c.owner ∧ (seed = false ∨ s.phase ≠ .seeded) ∧
      amount > 0 ∧ caller ≠ c.factory then
    (Ledger.step auth l ⟨c.token, .transfer caller c.factory amount⟩).map fun out =>
      (out, { s with
        inventory := s.inventory + (if seed then 0 else amount)
        seed := s.seed + (if seed then amount else 0) })
  else none

def prepare (f : Factory n) (b : Book) (id : Nat)
    (caller : Fin n) (now : Nat) :=
  if caller = (f.terms id).owner then
    if (b.sale id).phase = .collecting then request (config f) now caller.val id true b
    else some b
  else none

def addClaims (f : Factory n) (l : Ledger.State n) (b : Book) (id : Nat)
    (auth : Ledger.Admit n) (caller : Fin n) (amount : Nat) :=
  if amount > 0 then
    (deposit (f.terms id) (b.sale id) l auth caller false amount).map fun (out,sale) =>
      (out, record b id sale)
  else some (l,b)

def finalize (f : Factory n) (l : Ledger.State n) (b : Book) (id : Nat)
    (e : Route n) (r : Liquidity.Request) (base quote : Liquidity.Side) (amount : Nat)
    (execAuth poolAuth saleAuth : Ledger.Admit n) := do
  let closed ← prepare f b id e.caller e.now
  let (posted, sales) ← addClaims f l closed id saleAuth e.caller amount
  let z ← activate (f.terms id) (sales.sale id) e r base quote posted execAuth poolAuth saleAuth
  some (z.ledger, record sales id (seeded (sales.sale id) r), z.terms.minted)

def commit (l : Ledger.State n) (b : Book) (result : Option (Ledger.State n × Book × Nat)) :=
  result.getD (l,b,0)

end Projection
open Projection

variable {c : SaleIssuance.Terms n} {s t : Launchpad.Sale} {amount id now : Nat}
  {l out origin : Ledger.State n} {auth : Ledger.Admit n} {caller : Fin n} {seed : Bool}
  {b u : Book} {f : Factory n} {names : List Nat}

theorem received (valid : Launchpad.Valid c.hard s)
    (ok : deposit c s l auth caller seed amount = some (out,t)) :
    caller = c.owner ∧ caller ≠ c.factory ∧ 0 < amount ∧
    (seed → s.phase ≠ .seeded) ∧ Launchpad.Valid c.hard t ∧
    out.balance c.token caller + amount = l.balance c.token caller ∧
    (Ledger.Backed l → Ledger.Backed out) ∧
    (∀ a, out.supply a = l.supply a) ∧
    ∀ a, out.balance a c.factory = l.balance a c.factory + (if a = c.token then amount else 0) ∧
      allocated c t a = allocated c s a + (if a = c.token then amount else 0) := by
  unfold deposit at ok
  split at ok
  · rename_i guards
    obtain ⟨who, phase, pos, sep⟩ := guards
    obtain ⟨u, moved, eq⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have update := Launchpad.preserves valid
      (.deposit (if seed then 0 else amount) (if seed then amount else 0))
    obtain ⟨_, delta, supply⟩ := Ledger.exact_step moved
    refine ⟨who, sep, pos, by grind, update.1, ?_, Ledger.preserves moved, ?_, ?_⟩
    · simpa [Ledger.debit, Ledger.credit, sep] using (delta caller).2
    · intro a
      by_cases eq : a = c.token
      · simpa [eq, Ledger.issued, Ledger.destroyed] using supply
      · exact (Ledger.frame moved a eq).2.1
    · intro a
      constructor
      · by_cases eq : a = c.token
        · simpa [eq, Ledger.debit, Ledger.credit, Ne.symm sep] using (delta c.factory).2
        · simp [eq, (Ledger.frame moved a eq).2.2]
      · simp only [allocated, Launchpad.stock, Launchpad.cash]
        grind
  · cases ok

theorem funding (pool : Pool f origin l names b) (known : id ∈ names)
    (ok : deposit (f.terms id) (b.sale id) l auth caller seed amount = some (out,t)) :
    Pool f origin out names (record b id t) := by
  obtain ⟨vault, valid⟩ := pool.rows id known
  obtain ⟨_, _, _, _, next, _, backing, _, delta⟩ := received valid ok
  refine ⟨pool.unique, backing pool.backed, ?_, ?_⟩
  · intro x hx
    by_cases eq : x = id
    · simpa [eq, vault, record] using next
    · simpa [record, eq] using pool.rows x hx
  · intro a
    obtain ⟨ledger, row⟩ := delta a
    rw [vault, pool.balance, Nat.add_assoc] at ledger
    rw [ledger]
    congr 1
    symm
    apply SaleCustody.sum_change _ _ pool.unique known
    · intro x ne
      simp [dueFor, record, ne]
    · simpa [dueFor, record] using row

theorem prepared (prior : SaleCustody.Safe f origin l names b)
    (ok : prepare f b id caller now = some u) :
    SaleCustody.Safe f origin l names u := by
  unfold prepare at ok
  split at ok
  · split at ok
    · exact prior.close ok
    · cases ok; exact prior
  · cases ok

theorem posted (prior : Pool f origin l names b) (known : id ∈ names)
    (ok : addClaims f l b id auth caller amount = some (out,u)) :
    Pool f origin out names u := by
  unfold addClaims at ok
  split at ok
  · obtain ⟨⟨next, sale⟩, funded, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact funding prior known funded
  · cases ok; exact prior

variable {e : Route n} {r : Liquidity.Request} {base quote : Liquidity.Side}
  {execAuth poolAuth saleAuth : Ledger.Admit n} {shares : Nat}

theorem finalized (prior : SaleCustody.Safe f origin l names b) (known : id ∈ names)
    (bound : SaleActivation.Bound (f.terms id) e)
    (ok : finalize f l b id e r base quote amount execAuth poolAuth saleAuth = some (out,u,shares)) :
    Pool f origin out names u ∧ (u.sale id).phase = .seeded ∧ u.table.index id = 0 ∧
      e.caller = (f.terms id).owner ∧ shares > 0 := by
  simp only [finalize, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨closed, closeOk, ⟨pending, sales⟩, addOk, z, activation, rfl, rfl, rfl⟩ := ok
  have ready := prepared prior closeOk
  have pool := posted (SalePayout.start ready) known addOk
  have result := SaleActivation.custody pool known bound activation
  have h := SaleActivation.legs activation
  refine ⟨result, by simp [record, seeded], ?_, (SaleActivation.guards h.permission).1,
    (Liquidity.admission h.terms).positive⟩
  have closedIndex : closed.table.index id = 0 := by
    unfold prepare at closeOk
    split at closeOk
    · split at closeOk
      · exact (SaleLifecycle.explicit_close prior.indexed.sound e.caller.val true closeOk).2.2.1
      · rename_i wasClosed
        cases closeOk
        have iffOpen := prior.indexed.lookup id
        grind
    · cases closeOk
  unfold addClaims at addOk
  split at addOk
  · obtain ⟨⟨next, sale⟩, _, eq⟩ := Option.map_eq_some_iff.mp addOk
    cases eq
    exact closedIndex
  · cases addOk; exact closedIndex

/-- Even if a slot has already been removed and the optional transfer
    succeeded, a refused activation cannot publish either prefix. -/
theorem rollback {closed sales : Book} {pending : Ledger.State n}
    (first : prepare f b id e.caller e.now = some closed)
    (second : addClaims f l closed id saleAuth e.caller amount = some (pending, sales))
    (fail : activate (f.terms id) (sales.sale id) e r base quote pending
      execAuth poolAuth saleAuth = none) :
    commit l b (finalize f l b id e r base quote amount execAuth poolAuth saleAuth) = (l,b,0) := by
  simp [commit, finalize, first, second, fail]

end SoraSwap.SaleInventory
