"""Synthetic clearing, deadline, reserve and source-drift controls for AuctionClose."""
from fractions import Fraction
import json
import math
from pathlib import Path
from random import Random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_close as proof
from lean_test_support import build_lean_modules


PREAMBLE = """
import SoraSwap.AuctionClose
open SoraSwap SoraSwap.AuctionSettlement SoraSwap.AuctionSettlement.Projection
open SoraSwap.AuctionClose SoraSwap.AuctionClose.Projection
"""


def lean(program):
    build_lean_modules("SoraSwap.AuctionClose")
    run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                         cwd=ROOT / "formal", input=PREAMBLE + program, text=True, capture_output=True)
    if run.returncode:
        raise AssertionError(run.stdout + run.stderr)
    return run.stdout


class AuctionClose(unittest.TestCase):
    def test_exact_reserve_after_reverse_settlement(self):
        # Pay the ask first. Its bid counterparty still needs both a payout and a refund.
        lean("""
def grid : Grid := ⟨1000000, 1000000, 1, none, none⟩
def a : Slot := ⟨true, 10, 1000000, 1⟩
def b : Slot := ⟨false, 6, 1000000, 1⟩
def e : Epoch := ⟨2, 1000000, 6, 10, 6, none, none⟩
def pool : Pool 3 := ⟨0, 1, 2, by decide⟩
def init : Ledger.State 3 :=
  ⟨fun _ => .closed, fun x => if x = 1 then 8 else 13,
    fun x i => if i = 0 then (if x = 1 then 8 else 13) else 0⟩
def auth : Ledger.Admit 3 := fun _ _ => true
def first := (settle auth init e b [a] 2 2 0 1 2).getD (⟨0,0,0,0,0⟩, init)
def second := (settle auth first.2 e a [] 1 1 0 1 2).getD (⟨0,0,0,0,0⟩, init)
def paid (o : Slot) := {o with status := 3}
theorem ask : History pool e init [a,b] first.2 [a, paid b] 1 :=
  .pay (l := [a]) (o := b) (after := []) (auth := auth) (r := first.1)
    (caller := 2) (owner := 2) .init rfl
theorem both : History pool e init [a,b] second.2 [paid a, paid b] 2 :=
  .pay (l := []) (o := a) (after := [paid b]) (auth := auth) (r := second.1)
    (caller := 1) (owner := 1) ask rfl
example : first.2.balance 1 0 = 8 ∧ first.2.balance 2 0 = 7 := by decide
example : 2 + 6 ≤ first.2.balance 1 0 ∧ 3 + 4 ≤ first.2.balance 2 0 :=
  covered (g := grid) (xs := [a,b]) (e := e) (p := pool) (origin := init)
    (l := []) (o := a) (r := [paid b]) (native := true) (now := 15)
    (status := 1) (deadline := 12) (time := 15) (disable := true)
    (baseExtra := 2) (quoteExtra := 3)
    (by unfold legal; decide) (by simp [Ready, a, b]) rfl ⟨rfl, rfl⟩ ask
example : settle auth first.2 e (paid b) [a] 2 2 0 1 2 = none := rfl
example : settle auth first.2 e a [] 2 1 0 1 2 = none := rfl
example : second.2.balance 1 1 = 6 ∧ second.2.balance 2 1 = 4 ∧
    second.2.balance 2 2 = 6 := by decide
example : second.2.balance 1 0 = 2 ∧ second.2.balance 2 0 = 3 ∧
    ∀ o ∈ [paid a, paid b], o.status ≠ 1 :=
  complete (g := grid) (xs := [a,b]) (e := e) (p := pool) (origin := init)
    (native := false) (now := 12) (status := 1) (deadline := 12)
    (time := 12) (disable := false) (baseExtra := 2) (quoteExtra := 3)
    (by unfold legal; decide) (by simp [Ready, a, b]) rfl ⟨rfl, rfl⟩ both
""")

    def test_differential_grid_rounding_and_close(self):
        cases = list(samples())
        # Distinct rounding lots produce a non-optimal midpoint. The next
        # case has a winning midpoint whose bid/ask totals differ from the low.
        self.assertEqual(outcome(*cases[0])[:5], [2, 300000, 4, 4, 4])
        self.assertEqual(outcome(*cases[1])[:5], [2, 1100000, 4, 4, 5])
        program = """
def fields (e : Epoch) := [e.status, e.tick, e.matched, e.bids, e.asks]
def rows (e : Epoch) (pre : List Slot) : List Slot → List Nat
  | [] => []
  | o :: xs =>
    let d := due e pre o
    d.1 :: d.2 :: rows e (pre ++ [o]) xs
def observe (g : Grid) (xs : List Slot) (native : Bool) (status now : Nat) : List Nat :=
  let e := compute g xs
  let action := match close g xs native status 12 now with
    | none => [0]
    | some a => [1, a.disable.toNat] ++ match a.write with
      | none => [0]
      | some (w, t) => [1, t] ++ fields w
  let d := locked xs
  let u := pending e [] xs
  fields e ++ fields (AuctionClose.Cache.read g xs) ++ action ++
    [d.1, d.2, u.1, u.2] ++ rows e [] xs
#eval [""" + ",\n".join(to_lean(*c) for c in cases) + "]\n"
        observed = json.loads(lean(program))
        for case, row in zip(cases, observed, strict=True):
            with self.subTest(case=case):
                self.assertEqual(outcome(*case), row)

    def test_contract_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check("// comment\n" + source, model)
        for term, replacement in (
            ("pre_commit;", "post_commit;"),
            ("trigger soraswap_epoch", "trigger extra -> close_epoch {} trigger soraswap_epoch"),
            ("base_asset != quote_asset", "base_asset == quote_asset"),
            ("EpochStatusById[EpochId] = EpochStatus", "EpochStatusById[EpochId] = 1"),
            ("EpochBidBaseAtClearing = bid_base_at_clearing", "EpochBidBaseAtClearing = clearing_base"),
            ("EpochLastCloseSlot = close_slot", "EpochLastCloseSlot = EpochEndSlot"),
            ("int tick, int scale, int quote_scale", "int tick, int quote_scale, int scale"),
            ("left <= right", "left >= right"),
            ("return right - left", "return left - right"),
            ("OrderEpoch.get(order_id).unwrap_or(0) == EpochId", "OrderEpoch.get(order_id).unwrap_or(0) != EpochId"),
            ("if index >= NextOrderIndex", "if index > NextOrderIndex"),
            ("if OrderStatus.get(order_id).unwrap_or(0) == 1", "if true"),
            ("for offset in range(64)", "for offset in range(63)"),
            ("step in range(2)", "step in range(3)"),
            ("imbalance < best_imbalance", "imbalance <= best_imbalance"),
            ("best_bid = totals.0", "best_bid = totals.1"),
            ("EpochSweepLastBest - EpochSweepFirstBest", "EpochSweepLastBest + EpochSweepFirstBest"),
            ("tick: midpoint,", "tick: EpochSweepLastBest,"),
            ("clearing_tick = midpoint", "clearing_tick = EpochSweepLastBest"),
            ("var clearing_tick = EpochSweepFirstBest", "var clearing_tick = EpochSweepLastBest"),
            ("tick_count <= 64", "tick_count <= 65"),
            ("EpochLowerTick = lower_tick", "EpochLowerTick = upper_tick"),
            ("if current_slot < EpochEndSlot", "if current_slot <= EpochEndSlot"),
            ("if EpochOrderCount == 0", "if EpochOrderCount == 1"),
            ("ask_base_at_clearing: ask_base", "ask_base_at_clearing: bid_base"),
            ("close_epoch() authorize(Entry)", "close_epoch() authorize(Admin)"),
            ("close_epoch_impl(1);", "close_epoch_impl(0);"),
            ("close_epoch_impl(0);", "close_epoch_impl(1);"),
            ("enabled: 0 == 1", "enabled: 1 == 1"),
            ("OrderStatus.get(prior).unwrap_or(0) != 2", "OrderStatus.get(prior).unwrap_or(0) == 1"),
            ("amount: quote_refund", "amount: base_refund"),
        ):
            with self.subTest(term=term):
                self.assertIn(term, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(term, replacement, 1), model)

    def test_model_drift(self):
        source, model, grid = proof.CONTRACT.read_text(), proof.MODEL.read_text(), proof.CLEARING.read_text()
        for term in ("count g ≤ 64", "o.status = 1 ∧ o.bid", "o.status == 1", "now < deadline",
                     "blank g 0", "o.amount - f.1", "o with status := r.status", "Clearing.Better b prev.1",
                     "steps > 0", "steps * g.spacing", "q.2 * unit e.quoteScale"):
            with self.subTest(term=term):
                self.assertIn(term, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(term, "changed", 1))
        for term in ("min b.bids.sum", "gap b < w.imbalance", "Tie (f (middle w)) w", "else some w.lo"):
            with self.subTest(term=term):
                self.assertIn(term, grid)
                with self.assertRaises(ValueError):
                    proof.check(source, model, grid.replace(term, "changed", 1))


def samples():
    yield (300000, 500000, 100000, 0, 0), [(True, 2, 500000, 1), (False, 4, 300000, 1)], False, 1, 12
    yield (1000000, 1200000, 100000, 4, 4), [
        (True, 5, 1200000, 1), (False, 4, 1000000, 1), (False, 1, 1100000, 1)], True, 1, 18
    for native in (True, False):
        for status, now in ((0, 1), (2, 13), (1, 11), (1, 12), (1, 13)):
            yield (1, 1, 1, None, None), [], native, status, now
        yield (1, 2, 1, 3, 3), [(True, 1, 1, 2)], native, 1, 12
        yield (1, 2, 1, 3, 3), [(True, 10**6, 1, 1), (False, 10**6, 2, 1)], native, 1, 12
    # Full-sized, aligned grid and book. Tombstones count toward the slot cap.
    yield (10000, 640000, 10000, None, None), [
        (i % 2 == 0, 100 + i, 10000 * (i + 1), 1 if i % 7 else 2) for i in range(64)
    ], True, 1, 12
    rng = Random(22871)
    for i in range(26):
        b, q = rng.choice([(2, 5), (5, 2), (0, None), (None, 0), (None, None), (1, 1)])
        low, spacing = rng.randint(1, 2000000), rng.randint(1, 400000)
        high = low + spacing * rng.randrange(8)
        orders = []
        for _ in range(rng.randrange(2, 13)):
            bid = rng.choice([True, False])
            scale = q if bid else b
            quantity = rng.randrange(1, 15) * 10**(28 if scale is None else scale)
            limit = rng.randrange(low, high + 1, spacing)
            orders.append((bid, quantity, limit, rng.choice([1, 1, 1, 2])))
        yield (low, high, spacing, b, q), orders, bool(i % 2), 1, 12


def to_lean(grid, orders, native, status, now):
    low, high, spacing, b, q = grid
    scale = lambda x: "none" if x is None else f"some {x}"
    g = f"⟨{low},{high},{spacing},{scale(b)},{scale(q)}⟩"
    rows = ", ".join("⟨" + ", ".join(map(json.dumps, order)) + "⟩" for order in orders)
    return f"observe {g} [{rows}] {json.dumps(native)} {status} {now}"


def outcome(grid, orders, native, status, now):
    """Exhaustive independent oracle in exact physical base and quote units."""
    low, high, spacing, b, q = grid
    tick = lambda scale: Fraction(1, 10**(28 if scale is None else scale))
    base, quote = tick(b), tick(q)

    def at(price):
        lot = math.ceil(quote / price / base) * base
        sizes = []
        for bid, size, limit, code in orders:
            eligible = Fraction(limit, 10**6) >= price if bid else Fraction(limit, 10**6) <= price
            raw = size * quote / price if bid else size * base
            sizes.append((raw // lot) * lot if eligible and code == 1 else 0)
        totals = [sum(qty for order, qty in zip(orders, sizes) if order[0] == side) for side in (False, True)]
        return (min(totals), -abs(totals[0] - totals[1])), totals, sizes, lot

    ticks = range(low, high + 1, spacing)
    ranked = {k: at(Fraction(k, 10**6)) for k in ticks}
    best = max(item[0] for item in ranked.values())
    ties = [k for k in ticks if ranked[k][0] == best]
    mid = ties[0] + (ties[-1] - ties[0]) // (2 * spacing) * spacing
    chosen = mid if mid in ties else ties[0]
    (matched, _), totals, sizes, lot = ranked[chosen]
    fields = [2, chosen, matched // base, totals[1] // base, totals[0] // base] if matched else [2, 0, 0, 0, 0]
    if status == 1 and now >= 12:
        action = [1, int(native), 1, now] + fields
    else:
        action = [1, int(status != 1), 0] if native else [0]

    locked = [0, 0]
    prior = [0, 0]
    rows = []
    for (bid, size, _, code), cap in zip(orders, sizes, strict=True):
        if code == 2:
            rows.extend([0, 0])
            continue
        locked[bid] += size
        ratio = matched / totals[bid] if matched else 0
        before = ((prior[bid] * ratio) // lot) * lot
        prior[bid] += cap
        after = ((prior[bid] * ratio) // lot) * lot
        paid = lambda amount: amount * Fraction(chosen, 10**6) // quote
        traded, cost = (after - before) // base, paid(after) - paid(before)
        rows.extend([traded, size - cost] if bid else [size - traded, cost])
    return fields + fields + action + locked + locked + rows


if __name__ == "__main__":
    unittest.main()
