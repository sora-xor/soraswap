# SPDX-License-Identifier: Apache-2.0
"""Exercise the TWAMM quiet paths, call exclusion and negative control."""
from pathlib import Path
import sys
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_tick_postconditions as tick
import check_tick_clauses as clauses


class TickPostconditions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        snapshot = tick.Snapshot.read(ROOT)
        cls.original = snapshot.sources[ROOT / tick.HOOK].decode()
        cls.source = tick.annotated(cls.original)
        cls.writers = tick.policy(snapshot)["effects"]

    def test_preservation_and_counter_guards(self):
        tick.check_program(self.original, self.source)
        quiet = ("old(HookManagerInitialized) == 0 || old(HookManagerWithdrawalOnly) == 1"
                 " || old(TwammTriggerEnabled) == 0 || context::block_height() !="
                 " old(TwammLastTickSlot) + old(TwammCadenceSlots) || old(TwammActiveOrderCount) == 0")
        self.assertEqual(tick.QUIET, quiet)
        self.assertEqual(self.source.count("ensures("), self.original.count("ensures(") + 24)
        self.assertEqual(self.source.count("invariant("), self.original.count("invariant(") + 9)
        self.assertEqual(self.source.count("prove("), self.original.count("prove(") + 1)
        self.assertIn(f"ensures(implies(result == 0, {tick.BALANCES}))", self.source)
        self.assertIn(f"invariant(implies(executed == 0, {tick.BALANCES}))", self.source)
        self.assertIn(f"ensures(implies({quiet} || TwammLastTickProcessed == 0, {tick.BALANCES}))", self.source)
        for fn in (tick.SLICE, tick.TICK):
            header = self.source.split(f"fn {fn}(", 1)[1].split("{", 1)[0]
            self.assertIn(f"ensures({tick.SUPPLY})", header)
        self.assertIn(f"invariant({tick.SUPPLY})", self.source)
        for old, new in (
            ("implies(result == 0,", "implies(result == 1,"),
            (f"{tick.PAID} > 0", f"{tick.PAID} >= 0"),
            (tick.change("ExecutedIn"), tick.change("ExecutedOut")),
            (f"{tick.change('RemainingIn')} + amount_in", f"{tick.change('RemainingIn')} - amount_in"),
            (f"amount_in + {tick.PAID}", "amount_in + amount_in"),
            (f"ensures({tick.SUPPLY})", f"ensures(implies(result == 0, {tick.SUPPLY}))"),
            (f"invariant({tick.SUPPLY})", f"invariant(implies(executed == 0, {tick.SUPPLY}))"),
            ("implies(marking, executed == 0)", "implies(marking, executed >= 0)"),
            ("implies(executed == 0,", "implies(executed < 0,"),
            ("TwammLastTickProcessed == old(TwammLastTickProcessed)", "TwammLastTickProcessed == 0"),
            (quiet, "false"),
            ("TwammLastTickProcessed = executed;", "TwammLastTickProcessed = handled;"),
            ("asset_definition: coin) == old(ledger::asset::balance",
             "asset_definition: coin) >= old(ledger::asset::balance"),
        ):
            with self.subTest(clause=old):
                self.assertIn(old, self.source)
                with self.assertRaises(ValueError):
                    tick.check_program(self.original, self.source.replace(old, new, 1))

    def test_per_order_clauses_on_each_return_and_loop_step(self):
        for claim in (tick.TOTALS, tick.TRADING, tick.EACH, tick.FILLED, tick.TERMS):
            self.assertIn(f"invariant({claim})", self.source)
            self.assertIn(f"ensures({claim})", self.source)
        for claim in (tick.RECORD_TOTALS, tick.SLICE_TOTALS, tick.POSITIVE,
                      tick.MINIMUM, tick.frame(tick.IN, tick.OUT), tick.QUIET_TOTALS):
            self.assertIn(f"ensures({claim})", self.source)
        self.assertIn(f"invariant({tick.PROGRESS})", self.source)
        for before, after in (
            ("key == order_id ? amount_in", "key != order_id ? amount_in"),
            (tick.PROGRESS, "true"),
            (tick.MINIMUM, "result == 1"),
            (tick.frame(tick.IN, tick.OUT), tick.frame(tick.IN, tick.IN)),
            (tick.RECORD_TOTALS, "true"),
            (tick.SLICE_TOTALS, "true"),
        ):
            with self.subTest(claim=before), self.assertRaises(ValueError):
                tick.check_program(self.original, self.source.replace(before, after, 1))

    def test_published_clauses_match_lean(self):
        model = clauses.MODEL.read_text()
        clauses.check(self.source, model)
        start = self.source.index("fn native_twamm_tick(")
        header = self.source[start:self.source.index("{", start)]
        for before, after in (
            ("sum(TwammOrderExecutedIn)", "sum(TwammOrderExecutedOut)"),
            ("sum(TwammOrderRemainingIn)", "sum(TwammOrderTotalIn)"),
            (tick.counter("MinTotalOut"), tick.counter("TotalIn")),
            (tick.PRESENT, "true"),
            (tick.OWNER, "context::authority()"),
            (tick.counter("ClaimedOut"), tick.counter("ExecutedOut")),
            (tick.counter("RemainingIn"), tick.counter("ExecutedIn")),
            ("TwammLastTickProcessed == 0", "TwammLastTickProcessed != 0"),
            ("ensures(" + tick.TRADING + ")", ""),
            ("ensures(" + tick.EACH + ")", "ensures(true)"),
        ):
            with self.subTest(claim=before):
                self.assertIn(before, header)
                with self.assertRaises(ValueError):
                    clauses.check(self.source.replace(header, header.replace(before, after, 1)), model)
        with self.assertRaises(ValueError):
            clauses.check(self.source, model.replace("t.minimum key", "s.input key"))

    def test_assertion_dominates_both_nested_calls(self):
        calls = tick.check_exclusion(self.source, self.writers)
        self.assertEqual(calls[tick.TICK][-2:], ["twamm_venue_open", tick.SLICE])
        for change in (
            self.source.replace(tick.GUARD, ""),
            self.source.replace(tick.GUARD, "").replace("if venue == 0 {", "if venue == 0 { " + tick.GUARD),
            self.source.replace("if !routable {", "if !routable { twamm_venue_open();"),
        ):
            with self.assertRaises(ValueError):
                tick.check_exclusion(change, self.writers)

    def test_other_helpers_cannot_queue_even_offsetting_transfers(self):
        # min_quantity is reached through twamm_slice_amount. Neither a
        # transfer helper nor an alternative path to an import is allowed.
        anchor = "fn min_quantity(quantity left, quantity right) -> quantity {"
        self.assertIn(anchor, self.source)
        for call in ("move_asset_if_needed", "twamm_venue_open", "settle_twamm_slice"):
            with self.subTest(helper=call):
                changed = self.source.replace(anchor, anchor + f" {call}();", 1)
                with self.assertRaisesRegex(ValueError, "unguarded tick write or dispatch"):
                    tick.check_exclusion(changed, self.writers)

    def test_negative_control_checks_each_return(self):
        trial = tick.annotated(self.original, unguarded=True)
        with self.assertRaises(ValueError):
            tick.check_program(self.original, trial)
        guarded = f"implies({tick.QUIET} || TwammLastTickProcessed == 0, {tick.BALANCES})"
        self.assertEqual(trial, self.source.replace(guarded, tick.BALANCES, 1))
        # Isolate the status check with just the helper's linked claims
        # and the tick's balance claims on the 22 return paths.
        for unguarded, imported in ((False, False), (True, False), (True, True)):
            helper = []
            for path in range(6):
                for offset, title in ((1, tick.SUPPLY), (3, tick.FILL), (4, tick.BOUND),
                                      (7, tick.POSITIVE), (10, tick.EACH)):
                    lost = not imported and path >= 3 and (path != 4 or offset != 3)
                    helper.append({"id": f"DlmmHookManager::settle_twamm_slice/ensures/{12 * path + offset}",
                                   "kind": "ensures", "title": title,
                                   "status": "unknown" if lost else "proved"})
            balances = [
                {"id": f"DlmmHookManager::native_twamm_tick/ensures/{77 + 12 * path}",
                 "kind": "ensures", "title": tick.BALANCES if unguarded else guarded,
                 "status": "unknown" if unguarded and path >= 3 else "proved"}
                for path in range(22)
            ]
            units = [{"name": tick.SLICE, "kind": "fn", "obligations": helper},
                     {"name": tick.TICK, "kind": "kotoage", "obligations": balances}]
            rule = tick.pool.QUEUED_RULE
            report = {"units": units, "assumptions": [rule]}
            pin = "CONTROL_HASH" if unguarded else "TICK_SPEC"
            linked = Mock(spec=tick.pool.Inputs) if imported else None

            def check(candidate):
                tick.check_control(candidate, unguarded=unguarded, linked=linked)

            with patch.object(tick, pin, tick.specification_hash(units)):
                check(report)
                if imported:
                    linked.check_bindings.assert_called_once_with(report, tick.pool.POOL, tick.pool.ROUTER)
                else:
                    with self.assertRaises(ValueError):
                        check(dict(report, assumptions=[rule, "calls enter DlmmRouter"]))
                for assumptions in ([], [rule, rule]):
                    with self.assertRaises(ValueError):
                        check(dict(report, assumptions=assumptions))
                for claim in helper + balances:
                    old = claim["status"]
                    claim["status"] = "unknown" if old == "proved" else "proved"
                    with self.assertRaises(ValueError):
                        check(report)
                    claim["status"] = old
                balances[-1]["title"] = "TwammLastTickProcessed <= 64"
                with self.assertRaises(ValueError):
                    check(report)
