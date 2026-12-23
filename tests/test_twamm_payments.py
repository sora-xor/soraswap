# SPDX-License-Identifier: Apache-2.0
"""Check staged TWAMM guarantees and their binding to all four payment paths."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_twamm_payments as pay


class TwammPayments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = pay.Snapshot.read(ROOT)
        cls.original = cls.snapshot.sources[ROOT / pay.tick.HOOK].decode()
        cls.source = pay.annotated(cls.original)
        cls.policy = pay.policy(cls.snapshot)

    def test_only_adds_reviewed_postconditions(self):
        pay.check_program(self.original, self.source)
        self.assertEqual(self.source.count("ensures(") - self.original.count("ensures("), 72)
        self.assertEqual({name: self.policy["units"][name] for name in pay.EXITS},
                         {"schedule_twamm": 120, "cancel_twamm": 38,
                          "remove_stale_twamm": 38, "claim_twamm": 34})
        self.assertEqual(sum(self.policy["units"].values()), 419)
        for before, after in (
            ("TwammOrderClaimedOut[order_id] = executed;", "TwammOrderClaimedOut[order_id] = claimed;"),
            ("authorize(anyone) -> quantity", "authorize(AssetOps) -> quantity"),
            ("total_in > 0 &&", "total_in >= 0 &&"),
            ("ensures(result >= 0)", ""),
        ):
            with self.subTest(change=before):
                self.assertIn(before, self.source)
                changed = self.source.replace(before, after, 1)
                # Even a generator that reproduces the change must fail the projection.
                with patch.object(pay, "annotated", return_value=changed), self.assertRaises(ValueError):
                    pay.check_program(self.original, changed)
        changed = self.original.replace("view fn main()", "kotoage fn main()")
        with self.assertRaisesRegex(ValueError, "mutating methods"):
            pay.check_program(changed, pay.annotated(changed))
        for method in pay.EXITS:
            extra = pay.additions()
            del extra[method]
            with patch.object(pay, "additions", return_value=extra), self.assertRaises(ValueError):
                pay.annotated(self.original)

    def test_translation_rejects_payment_changes(self):
        model = pay.clauses.MODEL.read_text()
        pay.clauses.check(self.source, model)
        for method, before, after in (
            ("enter_withdrawal_only", "TwammOrderStatus.get(other)", "TwammOrderTotalIn.get(other)"),
            ("native_twamm_tick", "TwammOrderStatus.get(key)", "TwammOrderRemainingIn.get(key)"),
            ("native_twamm_tick", "old(HookManagerQuoteAsset)", "old(HookManagerBaseAsset)"),
            ("cancel_twamm", "other != order_id", "other == order_id"),
            ("claim_twamm", "TwammOrderOwner.contains(other)", "TwammOrderOwner.contains(order_id)"),
            ("schedule_twamm", "who == context::authority()", "who == HookManagerCustodyAccount"),
            ("cancel_twamm", "result == old(TwammOrderRemainingIn", "result == old(TwammOrderTotalIn"),
            ("remove_stale_twamm", "old(TwammMaxConsecutiveSkips)", "TwammMaxConsecutiveSkips"),
            ("claim_twamm", "TwammOrderStatus.get(order_id).unwrap_or(0) >= 3",
             "TwammOrderStatus.get(order_id).unwrap_or(0) >= 1"),
        ):
            with self.subTest(method=method):
                prefix, tail = self.source.split(f"fn {method}(", 1)
                self.assertIn(before, tail.split("    {", 1)[0])
                changed = prefix + f"fn {method}(" + tail.replace(before, after, 1)
                with self.assertRaises(ValueError):
                    pay.clauses.check(changed, model)
        with self.assertRaises(ValueError):
            pay.clauses.check(self.source, model.replace("s.custody", "t.custody"))

    def test_coverage_requires_every_exit(self):
        # Isolate clause matching from certificate checks with synthetic source locations.
        units = {}
        for (line, col), clause in pay.proof_clauses.annotations(self.source).items():
            unit = units.setdefault(clause.owner, {"name": clause.owner, "kind": "kotoage",
                                                    "obligations": []})
            for kind in (("loop-entry", "loop-step") if clause.kind == "invariant" else (clause.kind,)):
                unit["obligations"].append({
                    "title": " ".join(clause.body), "kind": kind, "status": "proved",
                    "location": {"file": str(pay.tick.HOOK), "line": line, "column": col}})
        for name, count in pay.PUBLIC_EXITS.items():
            units[name]["obligations"] *= count

        def check():
            pay.check_coverage(self.source, list(units.values()), self.policy["effects"])

        check()
        for name, count in pay.PUBLIC_EXITS.items():
            rows = units[name]["obligations"]
            with self.subTest(method=name), self.assertRaises(ValueError):
                units[name]["obligations"] = rows[:-len(rows) // count]
                check()
            units[name]["obligations"] = rows
            with patch.dict(rows[-1], status="unknown"), self.assertRaises(ValueError):
                check()

    def test_direct_proof_rejects_callee_or_wrong_entry_rule(self):
        linked = pay.pool.Inputs(self.snapshot, {pay.pool.POOL: b"source"}, {Path("artifact"): b"code"})
        rule = pay.pool.QUEUED_RULE
        for assumptions in ([], [rule, rule], [rule, "calls enter imported hook"]):
            def run(command, *, cwd, check):
                self.assertTrue(check)
                self.assertNotIn("--callee", command)
                for option in ("--queued-ledger", "--lean", "--emit-lean"):
                    self.assertIn(option, command)
                self.assertEqual((cwd / pay.tick.HOOK).read_text(), self.source)
                for name, data in linked.files().items():
                    self.assertEqual((cwd / name).read_bytes(), data)
                command[command.index("--report") + 1].write_text(json.dumps({"assumptions": assumptions}))

            with self.subTest(assumptions=assumptions), patch.object(pay.subprocess, "run", run):
                with self.assertRaises(ValueError):
                    pay.verify(Path("koto"), ROOT / "formal", linked)


if __name__ == "__main__":
    unittest.main()
