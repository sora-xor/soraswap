"""Compare options oracle and exercise traces with exact rational prices."""
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_options_exercise as proof
from lean_test_support import build_lean_modules

U = 10**28


class Call(NamedTuple):
    kind: str
    now: int
    actor: int
    args: tuple = ()
    slot: int = 0
    stamp: int = 25
    oracle: int = 4
    stale: int = 3
    allowed: bool = True
    denied: bool = False
    key: int = 0


def reference(kind, tick, multiplier, previous, calls):
    # A fresh ticket with two free units, one premium and three units of surplus.
    amount = 11 * U + tick
    lock = int(Fraction(amount, tick) * Fraction(multiplier, 10000)) * tick
    status, floor, last, mark, stamp = 1, 0, -1, 0, 0
    serial, result, tag = previous, None, 0
    closed, paid = False, 0

    def apply(e):
        nonlocal status, floor, last, mark, stamp, serial, result, tag, closed, paid
        if e.kind == "visit":
            if status == 1 and e.now >= 20:
                status = 2
            return True
        if not e.allowed:
            return False
        if e.kind in ("mark", "finalShout", "finalOut"):
            if (e.actor != e.oracle or e.stamp <= 0 or e.slot < 0 or not 0 <= e.now - e.slot <= e.stale):
                return False
            if e.kind == "mark":
                level, = e.args
                if (kind != "shout" or e.key or closed or e.now >= 20 or level < 0 or e.slot <= last):
                    return False
                last, mark, stamp = e.slot, level, e.stamp
                floor = max(floor, level)
            else:
                if e.now < 20 or status not in (1, 2) or e.slot <= serial:
                    return False
                if e.kind == "finalShout":
                    if kind != "shout" or e.args[0] < 0:
                        return False
                else:
                    a, b, base, quote = e.args
                    if kind != "outperformance" or min(a, b) < 0 or max(abs(base), abs(quote)) > 1000000:
                        return False
                status, serial, result, tag = 3, e.slot, e.args, e.stamp
            return True
        if closed or e.key:
            return False
        if e.kind == "shout":
            if (e.actor != 2 or kind != "shout" or e.now >= 20 or not stamp or not 0 <= e.now - last <= e.stale):
                return False
            level = mark
        else:
            if result is None or (e.kind == "outperformance" and (e.actor != 2 or kind != "outperformance")):
                return False
            level = result[0]
        if kind == "shout":
            rate = Fraction(max(floor, level, 10000) - 10000, 10000)
        else:
            rate = Fraction(max(result[2] - result[3], 0), 10000) * Fraction(multiplier, 10000)
        payout = min(lock, int(Fraction(amount, tick) * rate) * tick)
        if payout and e.denied:
            return False
        closed, paid = True, payout
        return True

    for e in calls:
        success = apply(e)
        free = 2 * U + (lock if closed else 0) - paid
        yield [int(success), status, serial, tag, *(result or ()), floor, last, mark, stamp,
               int(closed), paid, 0 if closed else lock, free, 0 if closed else amount,
               lock + 5 * U - paid, 7 * U + paid, 11 * U]


def examples():
    mark = Call("mark", 7, 4, (16123,), 4)
    lower = mark._replace(now=15, slot=14, args=(11234,), stamp=27)
    shout = Call("shout", 17, 2)
    final = Call("finalShout", 20, 4, (11000,), 19)
    out = Call("finalOut", 20, 4, (3 * U, U, 2111, -1234), 19)
    owner = Call("outperformance", 20, 2)
    public = Call("expired", 20, 5)
    visit = Call("visit", 20, 5)

    def series(*calls, kind="shout", prior=-1, tick=U):
        return kind, tick, 15437, prior, calls

    yield series(shout._replace(now=6), mark._replace(key=1), mark._replace(allowed=False),
                 mark._replace(actor=5), mark._replace(stamp=0), mark._replace(slot=-1, stale=20),
                 mark._replace(slot=8), mark._replace(slot=3), mark._replace(args=(-1,)), mark, mark,
                 mark._replace(slot=3, stale=5), lower, shout._replace(actor=3), shout._replace(allowed=False),
                 shout._replace(stale=2), shout._replace(key=1), shout._replace(denied=True),
                 shout._replace(oracle=5), shout, lower._replace(now=17, slot=16))
    yield series(mark, lower, shout._replace(now=18), public._replace(now=19),
                 final._replace(now=19), shout._replace(now=20, stale=100), mark._replace(now=20, slot=20),
                 public, visit, public, out, final, final._replace(slot=20), owner, public._replace(denied=True),
                 public._replace(now=999, stale=0, oracle=5), public._replace(now=999))
    yield series(final._replace(slot=18), final._replace(stamp=0), final._replace(actor=5),
                 final._replace(args=(-1,)), final._replace(slot=21), final._replace(slot=16),
                 final._replace(allowed=False), final, public._replace(allowed=False),
                 public._replace(key=1), public, prior=18)
    yield series(mark, final, owner, out, owner._replace(actor=4), owner._replace(allowed=False),
                 owner._replace(denied=True), owner, public, kind="outperformance")
    yield series(mark, visit, out._replace(args=(-1, 0, 1, 0)), out._replace(args=(0, -1, 1, 0)),
                 *(out._replace(args=(0, 0, *pair)) for pair in
                   ((1000001, 0), (-1000001, 0), (0, 1000001), (0, -1000001))),
                 out._replace(oracle=5), out._replace(oracle=5, actor=5), out._replace(slot=20),
                 public._replace(now=5000, stale=0), kind="outperformance")
    yield series(mark._replace(now=0, slot=0, args=(0,)), shout._replace(now=0, denied=True))
    for unit in (1, 10**22, U):
        for level in (0, 10000, 10001, 13981, 24000, 65000):
            yield series(final._replace(args=(level,)), public, tick=unit)
            yield series(mark, final._replace(args=(level,)), public, tick=unit)
        for base, quote in ((-1000000, 1000000), (-500, -500), (-999, -1000), (1700, -2500),
                            (9999, 0), (10000, 0), (1000000, -1000000)):
            yield series(out._replace(args=(U, 2 * U, base, quote)), public, kind="outperformance", tick=unit)


PROGRAM = """
import SoraSwap.OptionsSettlement
open SoraSwap SoraSwap.OptionsCustody.Projection SoraSwap.OptionsExercise SoraSwap.OptionsExercise.Projection

inductive Action
  | post (msg : Packet)
  | visit
  | close (path : Route)

structure Attempt where
  ctx : Context 6
  denied : Bool
  key : Fin 2
  action : Action

abbrev Cash := Factory 6 1 2
def config : Config 6 := ⟨0, 1, 7⟩
def init (q lock : Nat) : Cash :=
  let balances := fun (a : Nat) (i : Fin 6) =>
    if a == 7 then ([lock + 5 * 10^28, 0, 7 * 10^28, 11 * 10^28, 0, 0][i.val]?).getD 0 else 0
  let ledger : Ledger.State 6 := ⟨fun _ => .closed, fun a => ((List.finRange 6).map (balances a)).sum, balances⟩
  let pos : Ticket 6 1 := ⟨2, 0, q, lock, 10^28, 0, false⟩
  ⟨ledger, ⟨fun _ => ⟨some 3, 2 * 10^28, q⟩, fun k => if k == 0 then some pos else none,
    lock, 2 * 10^28, 10^28, 0⟩⟩

def fields (ok : Bool) (row : Row) (f : Cash) : List Int :=
  let result := match row.result with
    | none => [0]
    | some msg => match msg.data with
      | .final (.shout x) => [msg.hash, x]
      | .final (.outperformance a b base quote) => [msg.hash, a, b, base, quote]
      | _ => []
  let latest := match row.last with
    | none => [-1, 0, 0]
    | some msg => match msg.data with
      | .mark level => [msg.slot, level, msg.hash]
      | _ => []
  let b := f.ledger.balance 7
  let seat := f.book.seats 0
  let closed := ((f.book.positions 0).map Ticket.closed).getD false
  ([ok.toNat, row.status, row.seriesSlot] : List Int) ++ result ++ [Int.ofNat row.floor] ++ latest ++
    [closed.toNat, f.book.settled, f.book.reserved, seat.free, seat.notional, b 0, b 2, b 3].map Int.ofNat

def runTrace (kind : Kind) (tick multiplier : Nat) (prior : Int) (calls : List Attempt) :=
  let t : Terms := ⟨kind, 20, 10000, multiplier, tick⟩
  let q := 11 * 10^28 + tick
  let lock := Reserves.Options.bpsAmount q multiplier tick
  let go := fun (acc : Row × Cash × List (List Int)) (e : Attempt) =>
    let (s, f, log) := acc
    let save := fun (ok : Bool) (row : Row) (next : Cash) => (row, next, fields ok row next :: log)
    match e.action with
    | .post msg =>
      let result := post t e.ctx s (f.book.positions e.key) msg
      save result.isSome (result.getD s) f
    | .visit => save true (visit t e.ctx.now s) f
    | .close path =>
      let auth : Ledger.Admit 6 := fun _ _ => !e.denied
      let result := OptionsSettlement.Projection.settle config auth f e.key t e.ctx s path
      save result.isSome s (result.getD f)
  (calls.foldl go (start prior, init q lock, [])).2.2.reverse
"""


def lean_trace(kind, tick, multiplier, previous, calls):
    def encode(e):
        entry = str(e.allowed == bool(e.args)).lower()
        assets = str(e.allowed != bool(e.args)).lower()
        ctx = f"⟨{e.actor},{e.oracle},{entry},{assets},{e.now},{e.stale}⟩"
        args = " ".join(f"({x})" for x in e.args)
        if e.kind == "visit":
            action = ".visit"
        elif args:
            data = {"mark": f".mark {args}", "finalShout": f".final (.shout {args})",
                    "finalOut": f".final (.outperformance {args})"}[e.kind]
            action = f".post ⟨{e.slot},{e.stamp},{data}⟩"
        else:
            action = f".close .{e.kind}"
        return f"⟨{ctx},{str(e.denied).lower()},{e.key},{action}⟩"

    return f"runTrace .{kind} {tick} {multiplier} ({previous}) [\n" + ",\n".join(map(encode, calls)) + "]"


class OptionsExercise(unittest.TestCase):
    def test_traces(self):
        build_lean_modules("SoraSwap.OptionsSettlement")
        cases = list(examples())
        code = PROGRAM + "#eval [\n" + ",\n".join(lean_trace(*s) for s in cases) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=code, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for i, (case, states) in enumerate(zip(cases, json.loads(result.stdout), strict=True)):
            for call, actual, expected in zip(case[-1], states, reference(*case), strict=True):
                with self.subTest(trace=i, call=call):
                    self.assertEqual(actual, expected)

    def test_checked_payout_boundaries(self):
        build_lean_modules("SoraSwap.OptionsSettlement")
        cases = []
        expressions = []
        expected = []
        cutoff = 100_000_000 * U
        # Each tuple is (notional in 10^-28 units, multiplier in bps, asset tick).
        for q, m, tick in (
            (1, 19999, 1), (U, 19999, U), (U, 2**511 - 1, U), (625 * U, 2**499, U),
            (cutoff - 1, 12345, 1), (cutoff, 12345, U), (cutoff + 1, 12345, 1),
            (cutoff, (2**511 - 1) // 10000, U), (2**500 * U, 10000, U // 10000),
        ):
            lock = (q * m // (10000 * tick)) * tick
            for base, quote in ((-1000000, 1000000), (1, 1), (0, -1), (9999, 0), (10000, 0),
                                (10000, -1), (1000000, -1000000)):
                cases.append((q, m, tick, base, quote))
                exact = Fraction(q * m * max(base - quote, 0), 10000**2 * tick)
                paid = min(lock, int(exact) * tick)
                # Normalize by stripping decimal zeros, independently of Lean's scale search.
                mantissa = paid
                for _ in range(28):
                    if mantissa % 10:
                        break
                    mantissa //= 10
                expected.append(paid if mantissa < 2**511 else -1)
                expressions.append(f"run {q} {m} {tick} {lock} ({base}) ({quote})")
        program = """import SoraSwap.OptionsSettlement
open SoraSwap
def run (q m tick lock : Nat) (base quote : Int) : Int :=
  let t : OptionsExercise.Projection.Terms := ⟨.outperformance, 10, 10000, m, tick⟩
  match Outperformance.Projection.checked t q lock base quote with
  | some paid => Int.ofNat paid
  | none => -1
#eval [
""" + ",\n".join(expressions) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=program, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(-1, expected)
        for case, actual, target in zip(cases, json.loads(result.stdout), expected, strict=True):
            with self.subTest(inputs=case):
                self.assertEqual(actual, target)

    def test_settlement_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        settlement = proof.SETTLEMENT.read_text()
        for old, new in (("pos.notional pos.locked", "pos.locked pos.notional"),
                         ("pos.locked base quote", "pos.locked quote base"),
                         ("pos.locked floor level", "pos.notional floor level"),
                         ("floor level", "0 level"),
                         ("select t ctx s pos route", "select t ctx s pos .expired"),
                         ("close key amount", "close key pos.locked")):
            with self.subTest(fragment=old):
                self.assertIn(old, settlement)
                with self.assertRaisesRegex(ValueError, "OptionsSettlement"):
                    proof.check(source, model, settlement.replace(old, new, 1))

    def test_source_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        changes = {
            "assert_oracle_authority": [("OptFactoryOracleAuthority ==", "OptFactoryGuardian ==")],
            "configure_oracle_authority": [("assert_owner();", ""), ("!= OptFactoryGuardian", "== OptFactoryGuardian")],
            "configure_oracle_stale_slots": [("stale_slots >= 0", "stale_slots > 0"), ("= stale_slots;", "= 0;")],
            "asset_scale": [("unwrap_or(28)", "unwrap_or(0)")],
            "max_int": [("left >= right", "left <= right")],
            "assert_oracle_fresh": [
                ("oracle_slot >= 0", "oracle_slot > 0"), ("current_slot >= oracle_slot", "current_slot > oracle_slot"),
                ("current_slot - oracle_slot", "current_slot + oracle_slot"), ("<= OptFactoryOracle", "< OptFactoryOracle"),
            ],
            "bps_amount": [("10_000", "100"), ("/ scale", "* scale"), ("Rounding::floor", "Rounding::ceil")],
            "outperformance_payout": [
                ("- OptFactorySeriesFinalQuoteReturnBps", "+ OptFactorySeriesFinalQuoteReturnBps"),
                ("right: 0", "right: 1"), ("10_000", "100"), ("OptFactorySeriesCollateralMultiplierBps", "OptFactorySeriesStrikeBps"),
                ("outperformance_bps >=", "outperformance_bps >"),
                ("OptFactoryPositionCollateralLocked", "OptFactoryPositionPremiumPaid"),
                ("threshold = 100_000_000", "threshold = 10_000"),
                ("notional < threshold", "notional >= threshold"),
                ("notional * decimal::from_int", "notional / decimal::from_int"),
                ("value: multiplier_bps)", "value: outperformance_bps)"),
                ("multiplier_bps * outperformance_bps", "multiplier_bps"),
                ("divisor: 100_000_000", "divisor: 10_000"),
                ("scale: scale", "scale: 0"), ("Rounding::floor", "Rounding::ceil"),
            ],
            "shout_payout": [
                ("OptFactoryPositionShoutFloorBps", "OptFactoryPositionLastOracleMarkBps"),
                ("right: mark_price_bps", "right: 0"), ("floor_bps -", "floor_bps +"), ("intrinsic_bps <=", "intrinsic_bps >"),
                ("intrinsic_bps >=", "intrinsic_bps >"),
                ("OptFactorySeriesCollateralMultiplierBps", "OptFactorySeriesStrikeBps"),
                ("OptFactoryPositionCollateralLocked", "OptFactoryPositionNotional"),
                ("get(position_id).unwrap_or(zero_quantity())", "get(0).unwrap_or(zero_quantity())"),
                ("bps: intrinsic_bps", "bps: floor_bps"),
            ],
            "apply_oracle_series_settlement": [
                ("assert_oracle_authority();", ""), ("assert_series_exists(series_id: series_id);", ""),
                ("current_slot >=", "current_slot >"), ("== 2,", "== 3,"), ("final_mark >=", "final_mark >"),
                ("final_quote_mark >=", "final_quote_mark >"), ("final_mark_bps >=", "final_mark_bps >"),
                ("base_return_bps >=", "base_return_bps >"), ("base_return_bps <=", "base_return_bps <"),
                ("quote_return_bps >=", "quote_return_bps >"), ("quote_return_bps <=", "quote_return_bps <"),
                ("attestation_hash > 0", "attestation_hash >= 0"), ("assert_oracle_fresh(oracle_slot: oracle_slot);", ""),
                ("oracle_slot >", "oracle_slot >="), ("== expected_kind", "!= expected_kind"),
                ("= 3;", "= 2;"), ("= oracle_slot;", "= current_slot;"), ("= attestation_hash;", "= 0;"),
                ("= base_return_bps;", "= quote_return_bps;"), ("= quote_return_bps;", "= base_return_bps;"),
                ("= final_mark_bps;", "= base_return_bps;"), ("= 1;", "= 0;"),
            ],
            "apply_oracle_shout_mark": [
                ("assert_oracle_authority();", ""), ("assert_position_exists(position_id: position_id);", ""),
                ("== 1,", "== 2,"), ("< OptFactorySeriesExpirySlot", "<= OptFactorySeriesExpirySlot"),
                ("mark_price_bps >=", "mark_price_bps >"), ("attestation_hash > 0", "attestation_hash >= 0"),
                ("assert_oracle_fresh(oracle_slot: oracle_slot);", ""), ("oracle_slot >", "oracle_slot >="),
                ("right: mark_price_bps", "right: 0"), ("= mark_price_bps;", "= 0;"), ("= oracle_slot;", "= -1;"),
            ],
            "settle_shout_series": [("expected_kind: 1", "expected_kind: 2"), ("final_mark_bps: final_mark_bps", "final_mark_bps: 0")],
            "settle_outperformance_series": [
                ("expected_kind: 2", "expected_kind: 1"), ("base_return_bps: base_return_bps", "base_return_bps: quote_return_bps"),
            ],
            "publish_shout_mark": [("oracle_slot: oracle_slot", "oracle_slot: 0")],
            "native_lifecycle_tick": [("current_slot >= OptFactorySeriesExpirySlot", "current_slot > OptFactorySeriesExpirySlot")],
            "sync_series": [("OptFactorySeriesSettlementReady[series_id] = 0", "OptFactorySeriesSettlementReady[series_id] = 1")],
            "buy_position": [("OptFactoryPositionLastOracleSlot[position_id] = -1", "OptFactoryPositionLastOracleSlot[position_id] = 0")],
            "exercise_shout_position": [
                ("assert_position_owner", "assert_position_exists"), ("< OptFactorySeriesExpirySlot", "<= OptFactorySeriesExpirySlot"),
                ("assert_oracle_fresh", "assert_position_exists"), ("desired_payout: desired_payout", "desired_payout: 0"),
            ],
            "exercise_outperformance_position": [("assert_position_owner", "assert_position_exists"), ("== 2,", "== 1,")],
            "settle_expired_position": [("assert_position_exists", "assert_position_owner")],
            "settle_at_series_result": [("== 1,", "== 2,"), ("OptFactorySeriesFinalMarkBps", "OptFactorySeriesStrikeBps")],
            "close_position": [("right: collateral", "right: desired_payout")],
        }
        # The unrelated automation path may not overwrite the series replay floor.
        heartbeat = "OptFactoryAutomationSafeMode = safe_mode;"
        self.assertIn(heartbeat, source)
        with self.assertRaises(ValueError):
            proof.check(source.replace(heartbeat, "OptFactorySeriesOracleSlot[0] = -1;"), model)
        for name, edits in changes.items():
            start, found, tail = source.partition("fn " + name + "(")
            self.assertTrue(found)
            body = tail.partition("fn ")[0]
            for role in ("AssetOps", "Entry", "Admin"):
                if f"authorize({role})" in body:
                    edits.append((f"authorize({role})", "authorize(anyone)"))
            for old, new in edits:
                with self.subTest(function=name, fragment=old):
                    self.assertIn(old, body)
                    with self.assertRaises(ValueError):
                        proof.check(start + found + tail.replace(old, new, 1), model)

    def test_projection_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        self.assertIn("slot > 0", proof.project(source.replace("oracle_slot >= 0", "oracle_slot > 0")))
        self.assertIn("base + quote", proof.project(source.replace("- OptFactorySeriesFinalQuoteReturnBps",
                                                                   "+ OptFactorySeriesFinalQuoteReturnBps")))
        for old, new in (
            ("1, previous, none", "1, -1, none"), ("now ≥ t.expiry", "now > t.expiry"),
            ("slot ≥ 0", "slot > 0"), ("ctx.now ≥ slot", "ctx.now > slot"), ("≤ ctx.stale", "< ctx.stale"),
            ("mark ≥ 0", "mark > 0"), ("quoteMark ≥ 0", "quoteMark > 0"), ("base ≥ -1000000", "base > -1000000"),
            ("quote ≤ 1000000", "quote ≤ 100000"), ("getD (-1)", "getD 0"),
            ("ctx.entry ∧", "ctx.assetOps ∧"), ("ctx.oracle = ctx.actor", "true"), ("packet.hash > 0", "packet.hash ≥ 0"),
            ("ctx.now < t.expiry", "ctx.now ≤ t.expiry"), ("packet.slot > lastSlot s", "packet.slot ≥ lastSlot s"),
            ("max s.floor", "min s.floor"), ("last := some packet", "last := none"), ("s.status = 2", "s.status = 3"),
            ("packet.slot > s.seriesSlot", "packet.slot ≥ s.seriesSlot"), ("result := some packet", "result := none"),
            ("ticket.closed = false", "true"), ("ctx.assetOps ∧", "ctx.entry ∧"), ("pos.closed = false", "true"),
            ("pos.buyer = ctx.actor", "true"), ("fresh ctx packet.slot then some packet", "true then some packet"),
            ("then s.result else none", "then s.last else none"), ("expired => s.result", "expired => s.last"),
            ("max floor level.toNat", "level.toNat"), ("- t.strike", "+ t.strike"), ("base - quote", "quote - base"),
            ("* t.multiplier", "* 1"), ("10000 * 10000", "10000"), ("f.2 t.tick", "f.2 1"),
            ("pos.notional s.floor", "pos.locked s.floor"), ("getD f", "getD g"),
        ):
            with self.subTest(fragment=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
