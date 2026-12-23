"""RWA redemption correspondence on synthetic ledgers, with independent exact quotes."""
from copy import deepcopy
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_redemption as proof
from lean_test_support import build_lean_modules

UNIT = 10**28


class Case(NamedTuple):
    tick: int = UNIT // 100
    price: int = 5 * UNIT // 4
    q: int = 2 * UNIT
    owner: int = 2
    admin: int = 1
    settler: int = 1
    canceller: int = 2
    slots: int = 3
    report: int = 2 * UNIT
    total: int = 6 * UNIT
    status: int = 1
    time: int = 15
    deny: int = 0  # 1 escrow, 2 cash, 3 returned shares, 4 cancellation
    same: int = 0  # NAV and share asset IDs coincide
    floor: int = 0  # smallest payout accepted by the first ticket's holder


def examples():
    c = Case()
    for scale in (0, 1, 6, 18, 27, 28):
        tick = 10 ** (28 - scale)
        # Quantities bracketing the first positive quote at this scale.
        minimum = math.ceil(Fraction(tick * UNIT, c.price))
        for q in sorted({0, 1, minimum - 1, minimum, minimum + 1, UNIT - 1, UNIT, 2 * UNIT + 1}):
            yield c._replace(tick=tick, q=q)
    for field, values in (
        ("q", (7 * UNIT, 8 * UNIT, 8 * UNIT + 1)), ("admin", (0, 2)),
        ("settler", (0, 2)), ("canceller", (0, 1)), ("slots", (0, 1, 1000000, 1000001)),
        ("report", (0, 1, UNIT - 1)), ("total", (0, 3 * UNIT - 1, 3 * UNIT, 4 * UNIT)),
        ("status", (0, 2, 3, 4)), ("time", (14, 16, 8000)), ("deny", (1, 2, 3, 4)),
    ):
        for value in values:
            yield c._replace(**{field: value})
    # The minimum binds at the rounded payout, on both sides of one unit.
    for q in (UNIT, 2 * UNIT, 2 * UNIT + 1):
        payout = math.floor(Fraction(q * c.price, UNIT * c.tick)) * c.tick
        for floor in (1, payout - 1, payout, payout + 1, payout + c.tick):
            yield c._replace(q=q, floor=floor)
    for owner in range(3):
        for same in (0, 1):
            for q in (UNIT, 2 * UNIT, 7 * UNIT + 1):
                yield c._replace(owner=owner, same=same, q=q, canceller=owner)
    for t in (7212, 7213):
        yield c._replace(slots=0, time=t)


def reference(c):
    # Custody is 0, controller 1, ordinary holder 2. Shares outstanding
    # are a report, deliberately different from ledger supply.
    cash = [[2 * UNIT, 7 * UNIT, 11 * UNIT], [3 * UNIT, 9 * UNIT, 2 * UNIT]]
    tickets = [[0] * 6 for _ in range(3)]
    price, total, status, window = c.price, 9 * UNIT, 1, 7200

    def reserved(book):
        return sum(t[1] for t in book if t[5] == 1)

    def show(balances, book):
        return ([price, total, reserved(book), status, window] +
                [v for row in balances for v in [sum(row), *row]] + [v for row in book for v in row])

    def transfer(balances, coin, src, dst, q):
        if q > balances[coin][src]:
            return False
        balances[coin][src] -= q
        balances[coin][dst] += q
        return True

    def request(i, owner, q, now, floor=0):
        payout = math.floor(Fraction(q * price, UNIT * c.tick)) * c.tick
        if status != 1 or not payout or payout < floor or reserved(tickets) + q > total or (i == 0 and c.deny == 1):
            return False
        if not transfer(cash, 0, owner, 0, q):
            return False
        tickets[i] = [owner, q, price, payout, now + window, 1]
        return True

    first = request(1, 2, UNIT, 10)
    updated = c.admin == 1 and 1 <= c.slots <= 1000000
    if updated:
        window = c.slots
    opened = request(0, c.owner, c.q, 12, c.floor)
    opening = show(cash, tickets)
    reported = c.admin == 1 and c.report > 0 and 1 <= c.status <= 3 and c.total >= reserved(tickets)
    if reported:
        price, total, status = c.report, c.total, c.status
    window = 5
    later = request(2, 2, UNIT, 13)
    before = show(cash, tickets)
    outcomes = [int(v) for v in (first, updated, opened, reported, later)]

    # Try both possible resolutions independently from the same snapshot.
    # Discard both settlement effects if either leg fails.
    paid, done = deepcopy(cash), deepcopy(tickets)
    owner, q, _, amount, deadline, _ = tickets[0]
    settled = (opened and c.settler == 1 and c.time <= deadline and c.deny != 2
               and transfer(paid, 1 - c.same, 1, owner, amount) and c.deny != 3
               and transfer(paid, 0, 0, 1, q))
    if settled:
        done[0][5] = 2
        total -= q
        after = show(paid, done)
        total += q
    else:
        after = before
    cancelled = opened and c.canceller == owner and c.deny != 4 and transfer(cash, 0, 0, owner, q)
    if cancelled:
        tickets[0][5] = 3
    return [outcomes, opening, before, [int(settled), *after], [int(cancelled), *show(cash, tickets)]]


PROGRAM = """
import SoraSwap.Redemption
open SoraSwap SoraSwap.Redemption SoraSwap.Redemption.Projection

def fields (s : State 3 3) :=
  let l := s.ledger
  let ticket := fun i => match s.ticket i with
    | none => [0,0,0,0,0,0]
    | some r => [r.owner.val, r.shares, r.price, r.payout, r.deadline, r.status]
  [s.price, s.total, s.reserved, s.status, s.window,
   l.supply 7, l.balance 7 0, l.balance 7 1, l.balance 7 2,
   l.supply 8, l.balance 8 0, l.balance 8 1, l.balance 8 2] ++ ticket 0 ++ ticket 1 ++ ticket 2

def evaluate (tick price q : Nat) (owner admin settler canceller : Fin 3)
    (slots report total status time deny same floor : Nat) : List (List Nat) :=
  let unit := 10^28
  let c : Config 3 := ⟨1, 0, 7, if same == 1 then 7 else 8, tick⟩
  let l : Ledger.State 3 := ⟨fun _ => .closed,
    fun x => (if x == 7 then 20 else if x == 8 then 14 else 0) * unit,
    fun x i => (if x == 7 then (if i == 0 then 2 else if i == 1 then 7 else 11)
      else if x == 8 then (if i == 0 then 3 else if i == 1 then 9 else 2) else 0) * unit⟩
  let run := execute (m := 3) c (fun _ _ => true)
  let start := initial l price (9 * unit)
  let first := run start 2 10 (.request 1 unit 0)
  let s := first.getD start
  let updated := run s admin 11 (.window slots)
  let w := updated.getD s
  let opened := execute c (fun _ _ => deny != 1) w owner 12 (.request 0 q floor)
  let t := opened.getD w
  let reported := run t admin 13 (.report report total status)
  let r := reported.getD t
  let u := (run r 1 13 (.window 5)).getD r
  let later := run u 2 13 (.request 2 unit 0)
  let v := later.getD u
  let settleAuth : Ledger.Admit 3 := fun _ op => match op.action with
    | .transfer src _ _ => if src == 1 then deny != 2 else deny != 3
    | _ => false
  let settlement := execute c settleAuth v settler time (.settle 0)
  let cancellation := execute c (fun _ _ => deny != 4) v canceller time (.cancel 0)
  let rollback := match v.ticket 0 with
    | none => true
    | some ticket =>
      let out := Ledger.commit settleAuth v.ledger [
        ⟨c.nav, .transfer settler ticket.owner ticket.payout⟩, ⟨c.share, .transfer 0 settler ticket.shares⟩]
      deny != 3 || fields { v with ledger := out } == fields v
  let result := fun (out : Option (State 3 3)) =>
    let state := out.getD v
    if out.isSome && ((run state owner time (.cancel 0)).isSome ||
        (run state 1 time (.settle 0)).isSome || (run state 2 time (.request 0 unit 0)).isSome)
      then [999] else out.isSome.toNat :: fields state
  if !rollback || (opened.isSome && (run t 2 12 (.request 0 unit 0)).isSome) then [[999]] else
  [[first.isSome.toNat, updated.isSome.toNat, opened.isSome.toNat, reported.isSome.toNat,
    later.isSome.toNat], fields t, fields v, result settlement, result cancellation]
"""


class Redemption(unittest.TestCase):
    def test_market_and_ledger(self):
        build_lean_modules("SoraSwap.Redemption")
        cases = list(examples())
        program = PROGRAM + "#eval [\n" + ",\n".join(
            "evaluate " + " ".join(map(str, c)) for c in cases) + "]\n"
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        for case, actual in zip(cases, json.loads(run.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(actual, reference(case))

    def test_source_guards_and_transfers(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        changes = {
            "": [("DEFAULT_SETTLEMENT_WINDOW_SLOTS = 7200", "DEFAULT_SETTLEMENT_WINDOW_SLOTS = 7201"),
                 ("MAX_SETTLEMENT_WINDOW_SLOTS = 1000000", "MAX_SETTLEMENT_WINDOW_SLOTS = 1000001")],
            "assert_market_exists": [("MarketController.contains", "MarketTotalShares.contains")],
            "market_controller": [("assert_market_exists(market_id: market_id);", "")],
            "assert_controller": [("== context::authority()", "!= context::authority()")],
            "assert_redemption_exists": [("RedemptionOwner.contains", "RedemptionStatus.contains")],
            "redemption_market": [("RedemptionMarket.get", "RedemptionOwner.get")],
            "settlement_window": [("default: DEFAULT_SETTLEMENT_WINDOW_SLOTS", "default: 0")],
            "reserved_shares": [("MarketReservedShares", "MarketTotalShares")],
            "issue_lot": [
                ("!MarketController.contains", "MarketController.contains"),
                ("initial_nav_per_share > 0", "initial_nav_per_share >= 0"),
                ("total_shares > 0", "total_shares >= 0"),
                ("MarketShareAsset[market_id] = share_asset", "MarketShareAsset[market_id] = nav_asset"),
                ("MarketReservedShares[market_id] = 0", "MarketReservedShares[market_id] = total_shares"),
            ],
            "report_nav": [
                ("assert_controller(market_id: market_id);", ""),
                ("nav_per_share > 0", "nav_per_share >= 0"),
                ("status >= 1", "status >= 0"), ("status <= 3", "status < 3"),
                ("total_shares >= reserved_shares", "total_shares > reserved_shares"),
                ("MarketNavPerShare[market_id]", "RedemptionNavPerShare[market_id]"),
                ("MarketStatus[market_id] = status", "MarketStatus[market_id] = 1"),
            ],
            "set_settlement_window": [
                ("assert_controller(market_id: market_id);", ""),
                ("window_slots >= 1", "window_slots > 1"),
                ("window_slots <=", "window_slots <"),
                ("MarketSettlementWindowSlots[market_id]", "RedemptionDeadlineSlot[market_id]"),
            ],
            "request_redemption": [
                ("old(MarketShareAsset.get", "old(MarketNavAsset.get"),
                ("+ (who == context::seiyaku_subject()", "- (who == context::seiyaku_subject()"),
                ("MarketStatus.get", "RedemptionStatus.get"),
                ("!RedemptionOwner.contains", "RedemptionOwner.contains"),
                ("shares > 0", "shares >= 0"),
                ("reserved <= outstanding", "reserved < outstanding"),
                ("shares <= outstanding - reserved", "shares <= outstanding + reserved"),
                ("asset_definition(nav_asset)", "asset_definition(share_asset)"),
                ("divisor: 1", "divisor: 10"),
                ("multiplier: nav_per_share", "multiplier: shares"),
                ("unwrap_or(28)", "unwrap_or(18)"),
                ("Rounding::floor", "Rounding::ceil"),
                ("payout > 0", "payout >= 0"),
                ("payout >= min_payout", "payout > min_payout"),
                ("payout >= min_payout", "payout >= 0"),
                ("payout >= min_payout", "shares >= min_payout"),
                ("source: context::authority()", "source: context::seiyaku_subject()"),
                ("destination: context::seiyaku_subject()", "destination: context::authority()"),
                ("asset_definition: share_asset", "asset_definition: nav_asset"),
                ("amount: shares", "amount: payout"),
                ("reserved + shares", "reserved - shares"),
                ("RedemptionOwner[redemption_id]", "RedemptionOwner[market_id]"),
                ("RedemptionMarket[redemption_id] = market_id", "RedemptionMarket[redemption_id] = redemption_id"),
                ("RedemptionPayout[redemption_id] = payout", "RedemptionPayout[redemption_id] = shares"),
                ("+ settlement_window", "- settlement_window"),
                ("RedemptionStatus[redemption_id] = 1", "RedemptionStatus[redemption_id] = 2"),
            ],
            "settle_redemption": [
                ("result == old(RedemptionPayout.get", "result == old(RedemptionShares.get"),
                ("who == owner && coin == nav_asset", "who == owner && coin == share_asset"),
                ("- (who == context::seiyaku_subject()", "+ (who == context::seiyaku_subject()"),
                ("+ (who == context::authority()", "+ (who == owner"),
                ("assert_controller(market_id: market_id);", ""),
                ("<= RedemptionDeadlineSlot", "< RedemptionDeadlineSlot"),
                ("outstanding >= reserved", "outstanding > reserved"),
                ("reserved >= shares", "reserved > shares"),
                ("let payout = RedemptionPayout", "let payout = RedemptionShares"),
                ("destination: owner", "destination: context::authority()"),
                ("asset_definition: nav_asset", "asset_definition: share_asset"),
                ("amount: payout", "amount: shares"),
                ("source: context::seiyaku_subject()", "source: owner"),
                ("destination: context::authority()", "destination: owner"),
                ("outstanding - shares", "outstanding + shares"),
                ("reserved - shares", "reserved + shares"),
                ("RedemptionStatus[redemption_id] = 2", "RedemptionStatus[redemption_id] = 1"),
                ("return payout", "return shares"),
            ],
            "cancel_redemption": [
                ("old(RedemptionShares.get", "old(RedemptionPayout.get"),
                ("+ (who == context::authority()", "- (who == context::authority()"),
                ("owner == context::authority()", "owner != context::authority()"),
                ("reserved >= shares", "reserved > shares"),
                ("source: context::seiyaku_subject()", "source: context::authority()"),
                ("destination: owner", "destination: context::seiyaku_subject()"),
                ("amount: shares", "amount: reserved"),
                ("reserved - shares", "reserved + shares"),
                ("RedemptionStatus[redemption_id] = 3", "RedemptionStatus[redemption_id] = 1"),
            ],
        }
        for name in ("issue_lot", "report_nav", "set_settlement_window"):
            changes[name].append(("authorize(Admin)", "authorize(anyone)"))
        for name in ("request_redemption", "settle_redemption", "cancel_redemption"):
            changes[name].append(("authorize(AssetOps)", "authorize(anyone)"))
        for name, edits in changes.items():
            start, marker, tail = source.partition("fn " + name + "(" if name else "seiyaku")
            for old, new in edits:
                with self.subTest(function=name, fragment=old):
                    self.assertIn(old, tail.partition("fn ")[0])
                    with self.assertRaises(ValueError):
                        proof.check(start + marker + tail.replace(old, new, 1), model)

    def test_public_queries(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for name, old, replacement in (
            ("main", "return 1", "return 0"),
            ("execution_account", "seiyaku_subject", "authority"),
            ("rwa_market_state", "MarketTotalShares.get", "MarketReservedShares.get"),
            ("settlement_window_slots", "authorize(anyone)", "authorize(Admin)"),
            ("redemption_terms", "RedemptionDeadlineSlot.get", "RedemptionStatus.get"),
            ("redemption_state", "RedemptionOwner.contains", "MarketController.contains"),
            ("redemption_state", "RedemptionShares.get", "RedemptionPayout.get"),
        ):
            with self.subTest(query=name, change=old):
                head, sep, body = source.partition("view fn " + name + "(")
                self.assertIn(old, body)
                with self.assertRaises(ValueError):
                    proof.check(head + sep + body.replace(old, replacement, 1), model)
        with self.assertRaises(ValueError):
            proof.check(source.rstrip()[:-1] + "view fn extra() authorize(anyone) -> int {return 0;} }", model)

    def test_model_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        self.assertIn("slot < r.deadline", proof.project(source.replace("<= RedemptionDeadlineSlot", "< RedemptionDeadlineSlot")))
        for old, new in (
            ("0, 1, 7200", "0, 1, 7201"),
            ("if j = id", "if j ≠ id"),
            ("(10 ^ 28) c.tick", "(10 ^ 28) 1"),
            ("price > 0", "price ≥ 0"),
            ("total ≥ s.reserved", "total > s.reserved"),
            ("slots ≤ 1000000", "slots < 1000000"),
            ("(s.ticket id).isNone", "(s.ticket id).isSome"),
            ("shares ≤ s.total - s.reserved", "shares ≤ s.total"),
            ("payout > 0", "payout ≥ 0"),
            (".transfer actor c.custody", ".transfer c.custody actor"),
            ("slot + s.window", "slot"),
            ("r.status = 1", "r.status = 2"),
            ("slot ≤ r.deadline", "slot < r.deadline"),
            ("actor r.owner r.payout", "actor r.owner r.shares"),
            ("c.custody actor r.shares", "c.custody r.owner r.shares"),
            ("s.total - r.shares", "s.total"),
            ("status := 2", "status := 1"),
            ("r.owner = actor", "r.owner ≠ actor"),
            ("c.custody r.owner r.shares", "c.custody actor r.payout"),
            ("status := 3", "status := 1"),
        ):
            with self.subTest(model=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
