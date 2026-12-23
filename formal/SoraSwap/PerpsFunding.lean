/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetRefunds

/-!
PerpsEngine funding and ordinary closes. Internal accounting uses whole
units. The ledger transfer below uses units of 10⁻²⁸. Assume admitted,
representable arithmetic and correct retrieval of the selected position
and market. A close uses the same price and funding index throughout.
Admission checks, oracle accuracy, liquidation and keeper rewards are
separate. Owed amounts are claims, without a guarantee of future liquidity.
-/
namespace SoraSwap.PerpsFunding

open Reserves Reserves.Perps

structure Position where
  size : Int
  entry : Int
  settledIndex : Int
  margin : Nat
  owed : Nat

structure Accrual where
  pool : Pool
  margin : Nat
  pending : Int

structure Exit where
  pool : Pool
  paid : Nat
  owed : Nat

namespace Projection

def gain (scaled : Int) :=
  if scaled ≥ 0 then scaled.tdiv 10000 else 0 - (10000 - 1 - scaled).tdiv 10000

def pending (p : Position) (index : Int) :=
  gain (p.size * (p.settledIndex - index)) + p.owed

def pnl (p : Position) (mark : Int) := gain (p.size * (mark - p.entry))

def settle (s : Pool) (m : Nat) (f : Int) : Accrual :=
  if (m : Int) + f < 0 then ⟨s, m, f⟩
  else if f > 0 then
    let paid := draw s f.toNat
    ⟨receipt s f.toNat true, m + paid, f - paid⟩
  else
    let q := (-f).toNat
    ⟨⟨s.cash, s.reserved - q, s.earmarked + q, s.selected + q⟩, m - q, 0⟩

def equity (x : Accrual) (profit : Int) := ((x.margin : Int) + profit + x.pending).toNat

def close (x : Accrual) (profit : Int) : Exit :=
  let desired := equity x profit
  let paid := min (min desired (x.margin + surplus x.pool)) x.pool.cash
  let retained := min (-x.pending).toNat (x.margin - paid)
  ⟨⟨x.pool.cash - paid, x.pool.reserved - x.margin, x.pool.earmarked + retained,
     x.pool.selected + retained⟩, paid, min x.pending.toNat (desired - paid)⟩

def release (s : Pool) (idle : Bool) (marketOwed : Nat) : Pool :=
  if idle then
    let kept := min s.selected marketOwed
    ⟨s.cash, s.reserved, s.earmarked - (s.selected - kept), kept⟩
  else s

def claim (s : Pool) (owed : Nat) : Option Exit :=
  let paid := draw s owed
  if owed > 0 ∧ paid > 0 ∧ min paid s.cash = paid then
    some ⟨receipt s owed false, paid, owed - paid⟩
  else none

end Projection

open Projection

/-- The implementation uses truncating division on nonnegative magnitudes.
    The resulting signed quotient is always the mathematical floor. -/
theorem floor_gain (x : Int) :
    gain x = x / 10000 ∧ 10000 * gain x ≤ x ∧ x < 10000 * (gain x + 1) := by
  unfold gain
  split
  · rename_i h
    rw [Int.tdiv_eq_ediv_of_nonneg h]
    omega
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega

variable {s : Pool} {p : Position} {m : Nat} {x : Accrual} {f : Int}

/-- A partially funded receipt and an uncollectible payment both stay in
    equity. The reserves for all other positions and markets are unchanged. -/
theorem settle_exact (h : Backed s) (locked : m ≤ s.reserved) (f : Int) :
    let y := settle s m f
    Backed y.pool ∧ y.margin ≤ y.pool.reserved ∧ y.pool.cash = s.cash ∧
    y.pool.reserved - y.margin = s.reserved - m ∧
    y.pool.earmarked - y.pool.selected = s.earmarked - s.selected ∧
    (y.margin : Int) + y.pending = (m : Int) + f ∧
    y.pending.toNat = f.toNat - (s.selected + surplus s) ∧
    (y.pending < 0 → y.pending = f ∧ (m : Int) + f < 0) := by
  simp only [settle]
  split
  · simp [Backed] at *
    omega
  split
  · obtain ⟨paid, _, backed, unchanged, cash, add⟩ := funding h f.toNat true
    simp only [ite_true, Nat.add_zero] at cash add
    simp [backed, cash, add, unchanged]
    omega
  · have enough : (-f).toNat ≤ s.reserved := by omega
    simp only [Backed] at h
    simp [Backed]
    omega

theorem payout (h : Backed x.pool) (locked : x.margin ≤ x.pool.reserved) (profit : Int) :
    let t := close x profit
    t.paid = min (equity x profit) (x.margin + surplus x.pool) ∧
    t.pool = exitPool x.pool x.margin (equity x profit) 0 (-x.pending).toNat ∧
    t.owed = min x.pending.toNat (equity x profit - t.paid) := by
  have budget := (close_or_liquidate h x.margin (equity x profit) 0 (-x.pending).toNat locked).2.2.1
  have le := Nat.le_trans (Nat.min_le_right (equity x profit) _) budget
  simp [close, exitPool, Nat.min_eq_left le]

/-- The sum of the settled payout and every subsequently collectible unit
    is bounded by pre-settlement equity, including for a loss or a short.
    The pool can retain a funding payment only out of margin it keeps. -/
theorem owner_close (h : Backed s) (locked : p.margin ≤ s.reserved) (mark index : Int) :
    let y := settle s p.margin (pending p index)
    let t := close y (pnl p mark)
    let target := ((p.margin : Int) + pnl p mark + pending p index).toNat
    t.paid = min target (y.margin + surplus y.pool) ∧
    t.owed = min ((pending p index).toNat - (s.selected + surplus s)) (target - t.paid) ∧
    t.paid + t.owed ≤ target ∧ Backed t.pool ∧ t.pool.cash + t.paid = s.cash ∧
    t.pool.reserved = s.reserved - p.margin ∧
    t.pool.earmarked - t.pool.selected = s.earmarked - s.selected := by
  intro y t target
  obtain ⟨backed, enough, cash, reserve, other, unchanged, due, _⟩ :=
    settle_exact h locked (pending p index)
  have eq : equity y (pnl p mark) = target := by
    unfold equity
    change (y.margin : Int) + y.pending = _ at unchanged
    unfold target
    omega
  obtain ⟨paid, state, owed⟩ := payout backed enough (pnl p mark)
  change t.paid = min (equity y _) _ at paid
  change t.owed = min y.pending.toNat (equity y _ - t.paid) at owed
  rw [eq] at paid owed
  rw [due] at owed
  obtain ⟨_, _, _, bal, valid, rest⟩ :=
    close_or_liquidate backed y.margin (equity y (pnl p mark)) 0 (-y.pending).toNat enough
  have inv : t.pool = _ := state
  refine ⟨paid, owed, ?_, inv.symm ▸ valid, ?_, ?_, ?_⟩
  · omega
  · rw [inv, paid, ← eq]
    simpa [exitPool, cash] using bal
  · rw [inv]
    exact reserve
  · rw [inv, rest, other]

theorem release_safe (h : Backed s) (idle : Bool) (owed : Nat) :
    let t := release s idle owed
    Backed t ∧ t.cash = s.cash ∧ t.reserved = s.reserved ∧
    t.earmarked - t.selected = s.earmarked - s.selected ∧
    min s.selected owed ≤ t.selected := by
  cases idle <;> simp [release, Backed] at * <;> omega

theorem claim_exact {owed : Nat} {t : Exit} (h : Backed s) (ok : claim s owed = some t) :
    0 < t.paid ∧ t.paid = min owed (s.selected + surplus s) ∧ t.paid + t.owed = owed ∧
    Backed t.pool ∧ t.pool.cash + t.paid = s.cash ∧
    t.pool.reserved = s.reserved ∧
    t.pool.earmarked - t.pool.selected = s.earmarked - s.selected := by
  simp only [claim] at ok
  split at ok
  · rename_i guard
    cases ok
    obtain ⟨paid, bound, backed, other, cash, reserve⟩ := funding h owed false
    exact ⟨guard.2.1, paid, Nat.add_comm _ _ |>.trans bound, backed, cash, by simpa using reserve, other⟩
  · contradiction

/-- A claim can be called by any admitted operator. Its recipient is the
    position owner. The trace includes no cash movement for a zero payout. -/
def send {n : Nat} (asset : Ledger.Asset) (vault owner : Fin n) (q : Nat) :
    List (Ledger.Op n) :=
  if q > 0 then [⟨asset, .transfer vault owner (q * 10^28)⟩] else []

variable {n : Nat} {asset : Ledger.Asset} {vault owner : Fin n}
  {l r : Ledger.State n} {auth : Ledger.Admit n} {q : Nat}

theorem payment (separate : vault ≠ owner)
    (paid : Ledger.run auth l (send asset vault owner q) = some r) :
    r.balance asset vault + q * 10^28 = l.balance asset vault ∧
    r.balance asset owner = l.balance asset owner + q * 10^28 ∧
    (∀ coin i, coin ≠ asset ∨ (i ≠ vault ∧ i ≠ owner) → r.balance coin i = l.balance coin i) ∧
    r.supply = l.supply := by
  cases q with
  | zero =>
    simp [send, Ledger.run] at paid
    subst r
    simp
  | succ k =>
    have commit : AssetRefunds.Paid auth l r ⟨vault, owner, asset, (k+1)*10^28⟩ := by
      simpa [send, Ledger.run, AssetRefunds.Paid] using paid
    exact AssetRefunds.exact_payment separate commit

/-- External activity between attempts may replenish the pool. It must
    leave this position's unpaid amount and beneficiary unchanged. The
    total counts only payments in this history, in whole units. -/
inductive Claims (asset : Ledger.Asset) (vault owner : Fin n) (initial : Nat) :
    Nat → Nat → Prop where
  | start : Claims asset vault owner initial initial 0
  | next {owed total : Nat} {s : Pool} {t : Exit}
      {l r : Ledger.State n} {auth : Ledger.Admit n}
      (prior : Claims asset vault owner initial owed total)
      (safe : Backed s) (ok : claim s owed = some t)
      (commit : Ledger.run auth l (send asset vault owner t.paid) = some r) :
      Claims asset vault owner initial t.owed (total + t.paid)

theorem receipts {initial owed total : Nat} (h : Claims asset vault owner initial owed total) :
    total + owed = initial ∧
    (owed = 0 → ∀ pool, claim pool owed = none) := by
  induction h with
  | start => exact ⟨Nat.zero_add _, fun empty pool => by simp [empty, claim]⟩
  | next prior safe ok commit ih =>
    have split := (claim_exact safe ok).2.2.1
    exact ⟨by omega, fun cleared pool => by simp [cleared, claim]⟩

theorem payout_limit (safe : Backed s) (locked : p.margin ≤ s.reserved)
    (mark index : Int) (owed total : Nat)
    (history : Claims asset vault owner
      (close (settle s p.margin (pending p index)) (pnl p mark)).owed owed total) :
    (close (settle s p.margin (pending p index)) (pnl p mark)).paid + total + owed ≤
      ((p.margin : Int) + pnl p mark + pending p index).toNat := by
  rw [Nat.add_assoc, (receipts history).1]
  exact (owner_close safe locked mark index).2.2.1

/-- Replacement of a selected position's previous receipt in each of
    the market and global accumulators preserves every other share. -/
def replaceOwed (aggregate prior next : Nat) := aggregate - prior + next

theorem totals {prior market globalTotal : Nat} (next : Nat) (hm : prior ≤ market)
    (hg : market ≤ globalTotal) :
    let a := replaceOwed market prior next
    let b := replaceOwed globalTotal prior next
    next ≤ a ∧ a ≤ b ∧ a - next = market - prior ∧ b - a = globalTotal - market := by
  simp only [replaceOwed]
  omega

/-- The same physical cash reconciliation applies to the ordinary close
    and to each later receipt, including when the market goes idle. -/
theorem reconcile (idle : Bool) (marketOwed : Nat) (t : Exit)
    (safe : Backed t.pool) (cash : t.pool.cash + t.paid = s.cash)
    (backing : l.balance asset vault = s.cash * 10^28) (separate : vault ≠ owner)
    (commit : Ledger.run auth l (send asset vault owner t.paid) = some r) :
    let final := release t.pool idle marketOwed
    Backed final ∧ r.balance asset vault = final.cash * 10^28 ∧
    r.balance asset owner = l.balance asset owner + t.paid * 10^28 ∧
    (∀ coin i, coin ≠ asset ∨ (i ≠ vault ∧ i ≠ owner) → r.balance coin i = l.balance coin i) ∧
    r.supply = l.supply := by
  obtain ⟨debit, credit, frame, supply⟩ := payment separate commit
  obtain ⟨valid, same, _⟩ := release_safe safe idle marketOwed
  refine ⟨valid, ?_, credit, frame, supply⟩
  rw [backing, ← cash, Nat.add_mul] at debit
  rw [same]
  exact Nat.add_right_cancel debit

end SoraSwap.PerpsFunding
