/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Accounting
import SoraSwap.PerpsFunding

/-!
PerpsEngine, one scanned candidate. Assume a valid market snapshot,
correct candidate/position/owner and market lookups, representable
intermediates, and admission of the scan. Native processing pays no
keeper. A manual keeper may also be the owner. Collateral is in whole
units until the final transfers, which are in units of 10⁻²⁸.
-/
namespace SoraSwap.Liquidation

open Reserves PerpsFunding PerpsFunding.Projection

structure Result where
  pool : Pool
  keeper : Nat
  residual : Nat
  owed : Nat

namespace Projection

def maintenance (size : Int) (mark bps : Nat) :=
  let notional := (size.natAbs * mark + 10000 - 1) / 10000
  (notional * bps + 10000 - 1) / 10000

/-- Return code, new position status and queue slot. -/
def scan (status queued now : Nat) (net : Int) (required : Nat) : Nat × Nat × Nat :=
  if status ≠ 1 ∧ status ≠ 3 then (0, status, queued)
  else if status = 1 then
    if net < (required : Int) then (1, 3, now) else (0, status, queued)
  else if net ≥ (required : Int) then (2, 1, 0)
  else if now > queued then (3, 4, 0)
  else (0, status, queued)

def splitPayout (x : Accrual) (profit : Int) (native : Bool) (fee : Nat) : Result :=
  let budget := x.margin + surplus x.pool
  let request := x.margin * fee / 10000
  let keeper := if native then 0 else min (min (min request x.margin) budget) x.pool.cash
  let desired := equity x profit - keeper
  let residual := min (min desired (budget - keeper)) (x.pool.cash - keeper)
  let kept := min (-x.pending).toNat (x.margin - keeper - residual)
  ⟨⟨x.pool.cash - keeper - residual, x.pool.reserved - x.margin,
    x.pool.earmarked + kept, x.pool.selected + kept⟩, keeper, residual,
    min x.pending.toNat (desired - residual)⟩

def process (s : Pool) (p : Position) (mark : Nat) (index : Int)
    (bps status queued now : Nat) (native : Bool) (fee : Nat) : Option Result :=
  let net := (p.margin : Int) + pnl p mark + pending p index
  if (scan status queued now net (maintenance p.size mark bps)).1 = 3 then
    some (splitPayout (settle s p.margin (pending p index)) (pnl p mark) native fee)
  else none

def payments {n : Nat} (asset : Ledger.Asset) (vault keeper owner : Fin n) (t : Result) :=
  send asset vault keeper t.keeper ++ send asset vault owner t.residual

end Projection

open Projection

theorem maintenance_rounds_up (size : Int) (mark bps cap : Nat) :
    maintenance size mark bps ≤ cap ↔
      ∃ notional, size.natAbs * mark ≤ notional * 10000 ∧ notional * bps ≤ cap * 10000 := by
  change Pricing.up (Pricing.up (size.natAbs * mark) 10000 * bps) 10000 ≤ cap ↔ _
  rw [Pricing.ceil_iff _ _ _ (by decide)]
  have first := fun k => Pricing.ceil_iff (size.natAbs * mark) 10000 k (by decide)
  constructor
  · exact fun bound => ⟨_, (first _).mp (Nat.le_refl _), bound⟩
  · rintro ⟨v, lo, hi⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ ((first v).mpr lo)) hi

theorem timing (status queued now : Nat) (net : Int) (required : Nat) :
    let r := scan status queued now net required
    (r.1 = 3 ↔ status = 3 ∧ net < (required : Int) ∧ queued < now) ∧
    (r.1 = 3 → r.2 = (4,0) ∧ ∀ slot equity maintenance,
      (scan r.2.1 r.2.2 slot equity maintenance).1 = 0) ∧
    (status = 1 → net < (required : Int) → r = (1,3,now)) ∧
    (status = 3 → net ≥ (required : Int) → r = (2,1,0)) := by
  unfold scan
  dsimp only
  repeat' split
  all_goals simp_all <;> omega

variable {s : Pool} {p : Position} {x : Accrual} {t : Result}
  {mark bps status queued now fee : Nat} {index profit : Int} {native : Bool}

theorem eligible :
    process s p mark index bps status queued now native fee = some t ↔
    status = 3 ∧ (p.margin : Int) + pnl p mark + pending p index < (maintenance p.size mark bps : Int) ∧
    queued < now ∧ t = splitPayout (settle s p.margin (pending p index)) (pnl p mark) native fee := by
  simp only [process, (timing _ _ _ _ _).1]
  split
  · rename_i guards
    obtain ⟨a,b,c⟩ := guards
    simp [a, b, c, eq_comm (a := t)]
  · rename_i bad
    simp only [reduceCtorEq, false_iff]
    exact fun h => bad ⟨h.1,h.2.1,h.2.2.1⟩

def target (p : Position) (mark : Nat) (index : Int) :=
  ((p.margin : Int) + pnl p mark + pending p index).toNat

theorem split_exact (safe : Backed x.pool) (locked : x.margin ≤ x.pool.reserved)
    (profit : Int) (native : Bool) (fee : Nat) :
    let z := splitPayout x profit native fee
    let due := equity x profit
    let budget := x.margin + surplus x.pool
    z.keeper = (if native then 0 else min (x.margin * fee / 10000) x.margin) ∧
    z.keeper ≤ x.margin ∧ z.residual = min (due - z.keeper) (budget - z.keeper) ∧
    z.keeper + z.residual ≤ budget ∧ z.keeper + z.residual = min (max due z.keeper) budget ∧
    z.owed = min x.pending.toNat (due - z.keeper - z.residual) ∧
    z.pool.cash + z.keeper + z.residual = x.pool.cash ∧ Backed z.pool ∧
    z.pool.reserved = x.pool.reserved - x.margin ∧
    z.pool.earmarked - z.pool.selected = x.pool.earmarked - x.pool.selected := by
  let request := if native then 0 else x.margin * fee / 10000
  let budget := x.margin + surplus x.pool
  let k := min (min request x.margin) budget
  let o := min (equity x profit - k) (budget - k)
  obtain ⟨bound, total, limit, balance, valid, rest⟩ :=
    Reserves.Perps.close_or_liquidate safe x.margin (equity x profit)
      request (-x.pending).toNat locked
  change k ≤ x.margin at bound
  change k + o ≤ budget at total
  change budget ≤ x.pool.cash at limit
  have first : (if native then 0 else
      min (min (min (x.margin * fee / 10000) x.margin) budget) x.pool.cash) = k := by
    cases native
    · exact Nat.min_eq_left (Nat.le_trans (Nat.min_le_right _ budget) limit)
    · simp [k, request]
  have second : min o (x.pool.cash - k) = o := Nat.min_eq_left (by omega)
  have amount : k = (if native then 0 else min (x.margin * fee / 10000) x.margin) := by
    have enough : min request x.margin ≤ budget :=
      Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_right _ _)
    unfold k
    rw [Nat.min_eq_left enough]
    cases native <;> simp [request]
  have exactTotal (desired : Nat) (enough : k ≤ budget) :
      k + min (desired - k) (budget - k) = min (max desired k) budget := by omega
  dsimp only [splitPayout]
  simp only [show x.margin + surplus x.pool = budget from rfl, first, show
    min (equity x profit - k) (budget - k) = o from rfl, second]
  exact ⟨amount, bound, trivial, total, exactTotal _ (by omega), trivial, balance, valid, trivial, rest⟩

theorem native_close (x : Accrual) (profit : Int) (fee : Nat) :
    let z := splitPayout x profit true fee
    let t := PerpsFunding.Projection.close x profit
    z.keeper = 0 ∧ z.pool = t.pool ∧ z.residual = t.paid ∧ z.owed = t.owed := by
  simp [splitPayout, PerpsFunding.Projection.close]

/-- On an underwater position a keeper can still receive a reward. Bound
    that reward by settled margin, and the owner's residual and all later
    funding receipts by the nonnegative equity remaining after the reward. -/
theorem budget (safe : Backed s) (locked : p.margin ≤ s.reserved)
    (ok : process s p mark index bps status queued now native fee = some t) :
    let margin := (settle s p.margin (pending p index)).margin
    t.keeper = (if native then 0 else min (margin * fee / 10000) margin) ∧
    t.residual + t.owed ≤ target p mark index - t.keeper ∧
    t.keeper + t.residual + t.owed ≤ max (target p mark index) t.keeper ∧
    t.owed = min ((pending p index).toNat - (s.selected + surplus s))
      (target p mark index - t.keeper - t.residual) ∧
    Backed t.pool ∧ t.pool.cash + t.keeper + t.residual = s.cash ∧
    t.pool.reserved = s.reserved - p.margin ∧
    t.pool.earmarked - t.pool.selected = s.earmarked - s.selected := by
  obtain ⟨_, _, _, rfl⟩ := eligible.mp ok
  obtain ⟨valid, enough, cash, reserve, pot, same, remaining, _⟩ :=
    settle_exact safe locked (pending p index)
  obtain ⟨reward, _, amount, _, _, debt, paid, backed, frozen, pots⟩ :=
    split_exact valid enough (pnl p mark) native fee
  have desired : equity (settle s p.margin (pending p index)) (pnl p mark) =
      target p mark index := by
    unfold target equity
    omega
  rw [desired] at amount debt
  rw [remaining] at debt
  exact ⟨reward, by omega, by omega, debt, backed, paid.trans cash,
    frozen.trans reserve, pots.trans pot⟩

open Ledger Accounting
variable {n : Nat} {asset : Asset} {vault keeper owner : Fin n}
  {l u : State n} {auth : Admit n}

theorem two_batches {xs ys : List (Op n)} (ran : run auth l (xs ++ ys) = some u) :
    ∃ v, run auth l xs = some v ∧ run auth v ys = some u := by
  induction xs generalizing l with
  | nil => exact ⟨l,rfl,ran⟩
  | cons op xs ih =>
    simp only [List.cons_append, run, Option.bind_eq_some_iff] at ran
    obtain ⟨v, first, tail⟩ := ran
    obtain ⟨w, middle, last⟩ := ih tail
    exact ⟨w, by simp [run, first, middle], last⟩

private theorem payment_if {amount : Nat} (sep : amount > 0 → vault ≠ owner)
    (ok : run auth l (send asset vault owner amount) = some u) :
    u.balance asset vault + amount * 10^28 = l.balance asset vault ∧
    u.balance asset owner = l.balance asset owner + amount * 10^28 ∧
    (∀ a i, a ≠ asset ∨ (i ≠ vault ∧ i ≠ owner) → u.balance a i = l.balance a i) ∧
    u.supply = l.supply := by
  by_cases pos : amount > 0
  · exact payment (sep pos) ok
  · have zero : amount = 0 := by omega
    simp [send, zero, run] at ok
    simp [zero, ok]

private theorem beneficiary {amount : Nat} (sep : amount > 0 → vault ≠ owner)
    (ok : run auth l (send asset vault owner amount) = some u)
    (i : Fin n) (outside : i ≠ vault) :
    u.balance asset i = l.balance asset i + (if i = owner then amount * 10^28 else 0) := by
  obtain ⟨_, credit, frame, _⟩ := payment_if sep ok
  by_cases same : i = owner
  · subst i
    simpa using credit
  · simpa [same] using frame asset i (.inr ⟨outside, same⟩)

/-- A single physical credit equation handles a keeper who is also
    the owner. Zero legs are skipped. All other assets remain fixed. -/
theorem cashflow (t : Result) (sepK : t.keeper > 0 → vault ≠ keeper)
    (sepO : t.residual > 0 → vault ≠ owner)
    (ran : run auth l (payments asset vault keeper owner t) = some u) :
    u.balance asset vault + (t.keeper + t.residual) * 10^28 = l.balance asset vault ∧
    (∀ i, i ≠ vault → u.balance asset i =
      l.balance asset i + ((if i = keeper then t.keeper * 10^28 else 0) +
        (if i = owner then t.residual * 10^28 else 0))) ∧
    (∀ a, a ≠ asset → u.balance a = l.balance a) ∧ u.supply = l.supply := by
  obtain ⟨v, first, second⟩ := two_batches (xs := send asset vault keeper t.keeper)
    (ys := send asset vault owner t.residual) ran
  obtain ⟨debitK, _, frameK, supplyK⟩ := payment_if sepK first
  obtain ⟨debitO, _, frameO, supplyO⟩ := payment_if sepO second
  refine ⟨?_, ?_, ?_, supplyO.trans supplyK⟩
  · rw [Nat.add_mul, Nat.add_comm (t.keeper * _), ← Nat.add_assoc, debitO, debitK]
  · intro i away
    rw [beneficiary sepO second i away, beneficiary sepK first i away, Nat.add_assoc]
  · intro coin other
    funext i
    exact (frameO coin i (.inl other)).trans (frameK coin i (.inl other))

theorem reconcile (safe : Backed s) (locked : p.margin ≤ s.reserved)
    (ok : process s p mark index bps status queued now native fee = some t)
    (sepK : vault ≠ keeper) (sepO : vault ≠ owner)
    (cash : l.balance asset vault = s.cash * 10^28) (idle : Bool) (marketOwed : Nat)
    (ran : run auth l (payments asset vault keeper owner t) = some u)
    {remaining later : Nat} (history : Claims asset vault owner t.owed remaining later) :
    let final := release t.pool idle marketOwed
    Backed final ∧ u.balance asset vault = final.cash * 10^28 ∧
    t.residual + later + remaining ≤ target p mark index - t.keeper ∧
    t.keeper + t.residual + later + remaining ≤ max (target p mark index) t.keeper ∧
    (native = true → t.keeper = 0) ∧ u.supply = l.supply := by
  obtain ⟨reward, bound, combined, _, valid, spent, _⟩ := budget safe locked ok
  obtain ⟨paid, _, _, supply⟩ := cashflow t (fun _ => sepK) (fun _ => sepO) ran
  obtain ⟨backed, same, _⟩ := release_safe valid idle marketOwed
  have held := (receipts history).1
  refine ⟨backed, ?_, ?_, ?_, fun h => by simp [reward, h], supply⟩
  case refine_2 => rw [Nat.add_assoc, held]; exact bound
  case refine_3 => rw [Nat.add_assoc, held]; exact combined
  rw [same]
  rw [cash, ← spent, Nat.add_assoc t.pool.cash, Nat.add_mul t.pool.cash] at paid
  exact Nat.add_right_cancel paid

end SoraSwap.Liquidation
