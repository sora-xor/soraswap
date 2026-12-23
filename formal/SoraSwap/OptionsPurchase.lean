/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsCustody
import SoraSwap.Pricing

/-!
Option entry prices, utilisation and writer custody, in integer counts of
10⁻²⁸. Assume the current series and guard fields are loaded faithfully,
the current positive position counter is mapped to the supplied fresh key,
the settlement tick is positive, and arithmetic and ledger operations are
representable and atomic. Permissions are authenticated by the host.
-/
namespace SoraSwap.OptionsPurchase
open OptionsCustody OptionsCustody.Projection Pricing
variable {n m p : Nat}

namespace Projection

structure Guard where
  activate : Nat
  deactivate : Nat
  pause : Nat
  bump : Nat

structure Series where
  kind : Nat
  status : Nat
  expiry : Nat
  maximum : Nat
  rate : Nat
  multiplier : Nat
  tick : Nat
  guard : Guard
  active : Bool

structure Context where
  assetOps : Bool
  registered : Bool
  withdrawalOnly : Bool
  safeMode : Bool
  backlog : Nat
  cap : Nat
  now : Nat
  position : Nat

def amount (q bps tick : Nat) := down (q * bps) 10000 tick

def utilisation (total maximum : Nat) :=
  up (up (total * 1000000000000) maximum * 10000) 1000000000000

def update (g : Guard) (active : Bool) (u : Nat) : Bool :=
  if g.activate > 0 ∧ u ≥ g.activate then true
  else if g.activate = 0 ∨ u ≤ g.deactivate then false
  else active

def premium (s : Series) (q : Nat) :=
  let base := amount q s.rate s.tick
  if s.active then base + amount base s.guard.bump s.tick else base

def collateral (s : Series) (q : Nat) := amount q s.multiplier s.tick

def allowed (ctx : Context) (s : Series) (expected current q : Nat) : Bool :=
  let total := current + q
  decide (ctx.assetOps ∧ ctx.registered ∧ (expected = 1 ∨ expected = 2) ∧
    ¬ctx.withdrawalOnly ∧ ¬ctx.safeMode ∧ ctx.backlog ≤ ctx.cap ∧
    s.status = 1 ∧ ctx.now < s.expiry ∧ s.kind = expected ∧ 0 < q ∧
    total ≤ s.maximum ∧ 0 < s.maximum ∧ utilisation total s.maximum ≤ s.guard.pause ∧
    0 < ctx.position ∧ ctx.position < 1000000000 ∧
    0 < premium s q ∧ q ≤ collateral s q)

def purchase (c : Config n) (auth : Ledger.Admit n) (f : Factory n m p) (who : Fin n)
    (i : Fin m) (key : Fin p) (ctx : Context) (s : Series) (expected q : Nat) :
    Option (Factory n m p × Bool) := do
  let current := (f.book.seats i).notional
  guard (allowed ctx s expected current q)
  let result ← execute c auth f who (.buy i key q (premium s q) (collateral s q))
  return (result, update s.guard s.active (utilisation (current + q) s.maximum))

end Projection
open Projection

/-- The two roundings accept exactly the unrounded cross-product bound.
    This includes zero utilisation, exact equality and single-unit excess. -/
theorem pause_iff {total maximum limit : Nat} (pos : 0 < maximum) :
    utilisation total maximum ≤ limit ↔ total * 10000 ≤ limit * maximum := by
  unfold utilisation
  rw [ceil_iff _ _ _ (by decide)]
  have cancel (a b : Nat) : a * 10000 ≤ b * 1000000000000 ↔ a ≤ b * 100000000 := by omega
  rw [cancel, ceil_iff _ _ _ pos, Nat.mul_right_comm limit 100000000 maximum]
  omega

theorem utilisation_exact {total maximum : Nat} (pos : 0 < maximum) :
    utilisation total maximum = up (total * 10000) maximum := by
  apply Nat.le_antisymm
  · rw [pause_iff pos, ← ceil_iff _ _ _ pos]
    exact Nat.le_refl _
  · rw [ceil_iff _ _ _ pos, ← pause_iff pos]
    exact Nat.le_refl _

theorem band (g : Guard) (was : Bool) (u : Nat) :
    update g was u ↔
      0 < g.activate ∧ (g.activate ≤ u ∨ (g.deactivate < u ∧ was)) := by
  unfold update
  split <;> simp_all <;> grind

/-- Equal thresholds activate at equality, while a zero threshold disables
    the bump. A series of observations inside the open band leaves it alone. -/
theorem retained (g : Guard) (was : Bool) (xs : List Nat)
    (inside : ∀ u ∈ xs, g.deactivate < u ∧ u < g.activate) :
    xs.foldl (update g) was = was := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    simp at inside
    have same : update g was u = was := by unfold update; split <;> grind
    rw [List.foldl_cons, same]
    exact ih inside.2

def Valid (s : Series) : Prop :=
  0 < s.tick ∧ 0 < s.rate ∧ s.rate ≤ 10000 ∧ 10000 ≤ s.multiplier ∧
  s.guard.deactivate ≤ s.guard.activate ∧ s.guard.activate ≤ s.guard.pause ∧
  s.guard.pause ≤ 10000 ∧ s.guard.bump ≤ 10000

def surcharge (s : Series) := if s.active then s.guard.bump else 0

private theorem two_floors {q b t r d : Nat} (lo : b * 10000 ≤ q) (hi : q < (b + t) * 10000)
    (lo' : d * 10000 ≤ b * r) (hi' : b * r < (d + t) * 10000)
    (limit : r ≤ 10000) :
    (b + d) * 100000000 ≤ q * (10000 + r) ∧
    q * (10000 + r) < (b + d + 3 * t) * 100000000 := by
  have lower := Nat.mul_le_mul_right r lo
  have upper := Nat.mul_le_mul_right r (Nat.le_of_lt hi)
  rw [Nat.mul_right_comm b] at lower
  rw [Nat.mul_right_comm (b + t), Nat.add_mul] at upper
  have small := Nat.mul_le_mul_left t limit
  rw [Nat.mul_add q]
  omega

/-- Both floors combined lose strictly less than three settlement ticks
    relative to the exact rational price, even with a 100% surcharge. -/
theorem price {s : Series} (valid : Valid s) (q : Nat) :
    let ideal := q * s.rate * (10000 + surcharge s)
    premium s q * 100000000 ≤ ideal ∧ ideal < (premium s q + 3 * s.tick) * 100000000 ∧
    s.tick ∣ premium s q ∧ premium s q ≤ 2 * q := by
  obtain ⟨tick, _, rate, _, _, _, _, bump⟩ := valid
  let b := amount q s.rate s.tick
  let r := surcharge s
  have limit : r ≤ 10000 := by unfold r surcharge; split <;> omega
  have eq : premium s q = b + amount b r s.tick := by
    unfold b r premium surcharge
    split <;> simp [*, amount, down]
  obtain ⟨l, h, aligned⟩ := floor_spec (q * s.rate) 10000 _ (by decide) tick
  change b * 10000 ≤ _ at l
  change _ < (b + s.tick) * 10000 at h
  have bb : b ≤ q := proportional_bound q rate (by decide) tick
  have delta : amount b r s.tick ≤ b := proportional_bound b limit (by decide) tick
  obtain ⟨l', h', aligned'⟩ := floor_spec (b * r) 10000 _ (by decide) tick
  rw [eq]
  have bounds := two_floors l h l' h' limit
  exact ⟨bounds.1, bounds.2, Nat.dvd_add aligned aligned', by omega⟩

theorem covered {s : Series} (valid : Valid s) {q : Nat} (aligned : s.tick ∣ q) :
    q ≤ collateral s q := by
  obtain ⟨tick, _, _, multiplier, _⟩ := valid
  have lo := Nat.mul_le_mul_left q multiplier
  obtain ⟨_, hi, aligned'⟩ := floor_spec (q * s.multiplier) 10000 _ (by decide) tick
  apply Nat.le_of_not_gt
  intro bad
  have gap : s.tick ≤ q - collateral s q := Nat.le_of_dvd (by omega) (Nat.dvd_sub aligned aligned')
  unfold collateral amount at gap
  omega

variable {c : Config n} {auth : Ledger.Admit n} {f next : Factory n m p} {who : Fin n}
    {i : Fin m} {key : Fin p} {ctx : Context} {s : Series} {expected q : Nat} {active : Bool}

theorem purchase_iff :
    purchase c auth f who i key ctx s expected q = some (next, active) ↔
    allowed ctx s expected (f.book.seats i).notional q ∧
    execute c auth f who (.buy i key q (premium s q) (collateral s q)) = some next ∧
    active = update s.guard s.active (utilisation ((f.book.seats i).notional + q) s.maximum) := by
  cases h : execute c auth f who (.buy i key q (premium s q) (collateral s q)) <;>
    simp [purchase, h, guard, Option.bind_eq_bind, failure, Alternative.failure] <;> grind

theorem admitted
    (ok : purchase c auth f who i key ctx s expected q = some (next, active)) :
    ctx.assetOps ∧ ctx.registered ∧ (expected = 1 ∨ expected = 2) ∧
    ¬ctx.withdrawalOnly ∧ ¬ctx.safeMode ∧ ctx.backlog ≤ ctx.cap ∧
    s.status = 1 ∧ ctx.now < s.expiry ∧ s.kind = expected ∧ 0 < ctx.position ∧
    ctx.position < 1000000000 ∧
    (f.book.seats i).notional + q ≤ s.maximum ∧
    ((f.book.seats i).notional + q) * 10000 ≤ s.guard.pause * s.maximum ∧
    active = update s.guard s.active (up (((f.book.seats i).notional + q) * 10000) s.maximum) := by
  obtain ⟨gate, _, change⟩ := purchase_iff.mp ok
  simp only [allowed, decide_eq_true_eq] at gate
  obtain ⟨ops, exists_, kindOK, ready, safe, backlog, status, clock, kind, _, cap, pos, pause, start, stop, _⟩ := gate
  rw [utilisation_exact pos] at change
  exact ⟨ops, exists_, kindOK, ready, safe, backlog, status, clock, kind, start, stop, cap,
    (pause_iff pos).mp pause, change⟩

theorem funded_purchase (safe : Sound c f)
    (ok : purchase c auth f who i key ctx s expected q = some (next, active)) :
    Sound c next ∧ next.ledger.supply = f.ledger.supply ∧ excess c next = excess c f ∧
    0 < premium s q ∧ q ≤ collateral s q ∧
    next.book.positions key = some ⟨who,i,q,collateral s q,premium s q,0,false⟩ ∧
    (next.book.seats i).free + collateral s q = (f.book.seats i).free + premium s q ∧
    next.book.reserved = f.book.reserved + collateral s q ∧
    Ledger.step auth f.ledger ⟨c.asset, .transfer who c.factory (premium s q)⟩ = some next.ledger := by
  have step := (purchase_iff.mp ok).2.1
  obtain ⟨backed, supply, _, surplus⟩ := preserves safe step
  obtain ⟨_, _, lock, paid, _, ticket, free, reserve, leg⟩ := purchased step
  exact ⟨backed, supply, by simpa [withdrawn] using surplus, paid, lock, ticket, free, reserve, leg⟩

end SoraSwap.OptionsPurchase
