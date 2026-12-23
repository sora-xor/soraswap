/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Ledger

/-!
Generated from the linked native_twamm_tick postconditions by
scripts/check_tick_clauses.py. Use a common finite indexing covering
the support of all order maps. Missing numeric entries read as zero.
Balances and quantities are signed integers in units of 10⁻²⁸.
-/
namespace SoraSwap.TickPublic
open Ledger (Asset)

def total {m : Nat} (f : Fin m → Int) := ((List.finRange m).map f).sum

structure View (n m : Nat) where
  initialized : Int
  withdrawal : Int
  enabled : Int
  last : Int
  cadence : Int
  active : Int
  processed : Int
  input : Fin m → Int
  output : Fin m → Int
  remaining : Fin m → Int
  minimum : Fin m → Int
  placed : Fin m → Int
  claimed : Fin m → Int
  side : Fin m → Int
  owner : Fin m → Option (Fin n)
  balance : Asset → Fin n → Int
  supply : Asset → Int

structure Tick {n m : Nat} (s t : View n m) (actor : Fin n) (height : Int) : Prop where
  slot : ((t.last = s.last) ∨ (t.last = height))
  count : ((t.last = s.last) ∨ ((t.processed ≥ 0) ∧ (t.processed ≤ 64)))
  supplies : (∀ (coin : Asset), (t.supply coin = s.supply coin))
  quiet : (((((((s.initialized = 0) ∨ (s.withdrawal = 1)) ∨ (s.enabled = 0)) ∨ (height ≠ (s.last +
    s.cadence))) ∨ (s.active = 0)) ∨ (t.processed = 0)) → (∀ (who : Fin n) (coin : Asset),
    (t.balance coin who = s.balance coin who)))
  early : (((((s.initialized = 0) ∨ (s.withdrawal = 1)) ∨ (s.enabled = 0)) ∨ (height < (s.last +
    s.cadence))) → ((t.last = s.last) ∧ (t.processed = s.processed)))
  empty : (((¬ ((((s.initialized = 0) ∨ (s.withdrawal = 1)) ∨ (s.enabled = 0)) ∨ (height < (s.last +
    s.cadence)))) ∧ ((height > (s.last + s.cadence)) ∨ (s.active = 0))) → ((t.last = height) ∧
    (t.processed = 0)))
  totals : ((((total t.input - total s.input) ≥ 0) ∧ ((total t.output - total s.output) ≥ 0)) ∧
    (((total t.input - total s.input) + (total t.remaining - total s.remaining)) = 0))
  bound : (∀ (who : Fin n) (coin : Asset), ((((t.balance coin who - s.balance coin who) + ((((total
    t.input - total s.input) + (total t.output - total s.output)) + (total t.input - total s.input))
    + (total t.output - total s.output))) ≥ 0) ∧ ((t.balance coin who - s.balance coin who) ≤
    ((((total t.input - total s.input) + (total t.output - total s.output)) + (total t.input - total
    s.input)) + (total t.output - total s.output)))))
  orders : (∀ (key : Fin m), (((((((t.input key - s.input key) ≥ 0) ∧ ((t.output key - s.output key)
    ≥ 0)) ∧ ((t.input key - s.input key) ≤ (total t.input - total s.input))) ∧ ((t.output key -
    s.output key) ≤ (total t.output - total s.output))) ∧ (((t.input key - s.input key) +
    (t.remaining key - s.remaining key)) = 0)) ∧ (((t.input key - s.input key) = 0) = ((t.output key
    - s.output key) = 0))))
  filled : (∀ (key : Fin m), ((((t.input key - s.input key) > 0) ∧ (t.remaining key = 0)) →
    (t.output key ≥ t.minimum key)))
  progress : ((((((((s.initialized = 0) ∨ (s.withdrawal = 1)) ∨ (s.enabled = 0)) ∨ (height ≠ (s.last
    + s.cadence))) ∨ (s.active = 0)) ∨ (t.processed = 0)) = ((total t.input - total s.input) = 0)) ∧
    (((total t.input - total s.input) = 0) = ((total t.output - total s.output) = 0)))
  terms : (∀ (key : Fin m), (((((((t.minimum key - s.minimum key) = 0) ∧ ((t.placed key - s.placed
    key) = 0)) ∧ ((t.claimed key - s.claimed key) = 0)) ∧ ((t.side key - s.side key) = 0)) ∧
    ((t.owner key).isSome = (s.owner key).isSome)) ∧ ((t.owner key).getD actor = (s.owner key).getD
    actor)))

end SoraSwap.TickPublic
