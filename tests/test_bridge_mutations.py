# SPDX-License-Identifier: Apache-2.0
"""Guard the bridge negative controls against unrelated verification failures."""
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import bridge_clauses as g
import check_bridge_mutations as controls


class BridgeMutations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = g.annotated((ROOT / g.BRIDGE).read_text())

    def test_public_claim_inventory_and_unchanged_annotations(self):
        expected = {
            "hajimari": {"owner"}, g.ROTATE: {"authority"}, g.LIFT: {"operator"},
            g.SEND: {"balances", "issuer", "nextNonce", "safe"},
            g.RECEIVE: {"authorized", "balances", "consumed"},
        }
        self.assertCountEqual([(c.method, c.field) for c in controls.CASES],
                              [(method, field) for method, fields in expected.items() for field in fields])
        for change in controls.CASES:
            with self.subTest(field=change.field):
                changed = change.apply(self.source)
                self.assertNotEqual(changed, self.source)
                self.assertEqual(change.target(changed), change.target(self.source))
                _, clause = change.target(changed)
                if change.field == "balances":
                    self.assertTrue(clause.reads("balance"))
        for before in ("not in the bridge", "ensures(", g.INITIAL["owner"]):
            with self.assertRaises(ValueError):
                controls.Change("hajimari", "owner", before, "true").apply(self.source)

    def test_only_the_requested_failure_counts(self):
        # Keep two actual clauses in a small synthetic report. Swapping their
        # statuses preserves the specification digest and aggregate totals.
        changes = {c.field: c for c in controls.CASES if c.method == g.RECEIVE}
        target = changes["consumed"]
        source = target.apply(self.source)
        claims = []
        for field in ("consumed", "authorized"):
            (line, col), clause = changes[field].target(source)
            claims.append({"id": field, "kind": "ensures", "title": " ".join(clause.body),
                           "status": "unknown" if field == target.field else "proved",
                           "location": {"file": str(g.BRIDGE), "line": line, "column": col}})
        units = [{"name": g.RECEIVE, "kind": "kotoage", "obligations": claims}]
        policy = {"units": {g.RECEIVE: 2}, "seiyaku": "SccpBridge",
                  "specification_sha256": controls.proofs.specification_hash(units)}
        report = {
            "schema": "iroha.proof_report.v1", "units": units,
            "assumptions": list(controls.proofs.QUEUED_ASSUMPTIONS),
            "subject": {"name": policy["seiyaku"], "source": str(g.BRIDGE), "kind": "seiyaku",
                        "source_hash": controls.proofs.source_hash(source.encode())},
            "checkers": [{"name": "kotodama-kernel", "status": "checked"}],
        }

        def check():
            report["totals"] = {s: sum(c["status"] == s for c in claims)
                                for s in ("proved", "unknown", "refuted", "unsupported")}
            return controls.check_result(report, policy, source, target)

        self.assertEqual(check(), "unknown")
        with patch.dict(claims[0], status="refuted"):
            self.assertEqual(check(), "refuted")
        for first, second in (("proved", "proved"), ("unknown", "unknown"),
                              ("proved", "unknown"), ("unsupported", "proved")):
            with patch.dict(claims[0], status=first), patch.dict(claims[1], status=second):
                with self.assertRaises(ValueError):
                    check()
        for obj, changes in (
            (report["subject"], {"source_hash": controls.proofs.source_hash(self.source.encode())}),
            (report, {"assumptions": []}),
            (claims[0], {"location": claims[1]["location"]}),
            (claims[0], {"title": claims[1]["title"]}),
            (report["checkers"][0], {"status": "not_run"}),
        ):
            with patch.dict(obj, changes), self.assertRaises(ValueError):
                check()

    def test_compiler_errors_or_missing_reports_cannot_pass(self):
        target = controls.CASES[0]
        for code, write_report in ((1, True), (0, True), (8, False)):
            staged = []

            def run(command, *, cwd, capture_output):
                self.assertNotEqual(cwd, ROOT)
                self.assertEqual(command[command.index("--source-root") + 1], cwd)
                self.assertIn("--queued-ledger", command)
                self.assertNotIn("--callee", command)
                staged.append((cwd / g.BRIDGE).read_text())
                if len(staged) == 1 or write_report:
                    command[command.index("--report") + 1].write_text("{}")
                return SimpleNamespace(returncode=0 if len(staged) == 1 else code)

            with patch.object(controls.subprocess, "run", run), patch.object(controls, "check_result") as validate:
                with self.assertRaisesRegex(ValueError, "expected verification report"):
                    controls.check(Path("koto"))
                self.assertEqual(staged, [self.source, target.apply(self.source)])
                validate.assert_called_once()
                self.assertIsNone(validate.call_args.args[-1])


if __name__ == "__main__":
    unittest.main()
