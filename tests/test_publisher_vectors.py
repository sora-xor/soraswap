# SPDX-License-Identifier: Apache-2.0
"""Exhaustive publisher cleanup comparisons with synthetic zsh observations."""
from collections import Counter
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_publisher_cleanup as proof
from check_publisher_cleanup import Case, Decision


class PublisherVectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (ROOT / "formal/.lake/build/lib/lean/SoraSwap/PublisherConfig.olean").is_file():
            build_lean_modules("SoraSwap.PublisherConfig")
        cls.rows = proof.observations()
        cls.output = proof.lean()

    def test_full_cleanup_and_report(self):
        rows = proof.exit_observations() + proof.config_observations()
        lean = proof.lean("PublisherExitVectors.lean")
        proof.compare_exit(lean, rows)
        self.assertEqual(sum(s.endswith("\t1") for s in rows[:128]), 8)
        self.assertEqual(rows[128:152].count("completed\t1"), 1)
        with self.assertRaisesRegex(ValueError, "report status"):
            proof.compare_exit(lean, rows[:-1])
        with self.assertRaisesRegex(ValueError, "report status"):
            proof.compare_exit(lean, [rows[1], *rows[1:]])

    def test_all_routes_and_lean(self):
        proof.compare(self.output, self.rows)
        self.assertEqual(Counter(c.mode for c in self.rows),
                         {"raw": 24, "submit": 72, "binding": 72, "anonymous": 24})
        self.assertEqual(sum(d.output for d in self.rows.values()), 12)
        self.assertEqual(sum(d.advance for d in self.rows.values()), 4)

    def test_cleanup_attempts_and_suppression(self):
        for case, decision in self.rows.items():
            with self.subTest(case=case):
                self.assertEqual(decision.diagnostics, 1 if case.stderr == 0 else 2)
                credential = case.mode in ("binding", "submit")
                attempts = 1 if case.credential == 0 else 2
                self.assertEqual(decision.credentials, attempts if credential else 0)
                if not case.scan or not case.read or case.stderr:
                    self.assertEqual((decision.output, decision.advance), (0, 0))
                if case.credential or not case.command:
                    self.assertEqual(decision.advance, 0)

    def test_submit_output_precedes_key_cleanup(self):
        for failure in (1, 2):
            self.assertEqual(self.rows[Case("submit", 1, 1, 1, 0, failure)], Decision(1, 2, 1, 0))
            self.assertEqual(self.rows[Case("binding", 1, 1, 1, 0, failure)], Decision(1, 2, 0, 0))

    def test_command_refusal_can_report_clean_diagnostics(self):
        for mode in ("raw", "submit", "binding", "anonymous"):
            row = self.rows[Case(mode, 0, 1, 1, 0, 0)]
            self.assertEqual((row.output, row.advance), (1, 0))

    def test_changed_shell_sections_rejected_before_execution(self):
        source = proof.PUBLISHER.read_text()
        for group, old, new in (
            ("status", '|| "$config_set_status" == "failed"', ""),
            ("exit", 'if [[ "$report_status" != "completed" ]];', 'if false;'),
            ("startup", "unsetopt xtrace allexport", "setopt xtrace allexport"),
            ("cleanup", '&& ! soraswap_cleanup_owned_file "$publisher_private_key_file";', "if false;"),
            ("wrapper", 'if ! stderr_output="$(command cat', 'if stderr_output="$(command cat'),
            ("raw", "  --pin-min-replicas=1", "  --pin-min-replicas=2"),
            ("submit", "(( publisher_submit_status == 0 )) || exit 1", "true"),
            ("binding", "if (( config_set_cleanup_status != 0 ));", "if false;"),
        ):
            with self.subTest(group=group):
                self.assertIn(old, proof.sections(source)[group])
                with self.assertRaisesRegex(ValueError, f"review publisher probe in {group}$"):
                    proof.programs(source.replace(old, new))

    def test_config_wrappers(self):
        from unittest.mock import patch
        common = proof.COMMON.read_text()
        for group in ("helper", "cli", "timeout", "fee", "canary"):
            part = proof.sections(proof.PUBLISHER.read_text())[group]
            old = "soraswap_secure_unlink_owned_file " if group == "helper" else "soraswap_cleanup_owned_file "
            self.assertIn(old, part)
            changed = common.replace(part, part.replace(old, "true "))
            with self.subTest(group=group), patch.object(proof, "COMMON") as fake:
                fake.read_text.return_value = changed
                with self.assertRaisesRegex(ValueError, f"review publisher probe in {group}$"):
                    proof.reviewed(proof.PUBLISHER.read_text())
        rows = proof.config_observations()
        self.assertEqual(rows.count("2\t1"), 24)
        self.assertEqual(rows.count("1\t17"), 4)
        self.assertEqual(rows.count("1\t124"), 4)
        self.assertEqual(rows.count("1\t0"), 4)

    def test_exact_protocol_and_decisions(self):
        first, *rest = self.output.splitlines(keepends=True)
        for broken in (self.output[:-1], self.output + first, b"".join(rest) + first,
                       self.output.replace(b"\t", b" ", 1), self.output.replace(b"\n", b"\r\n")):
            with self.assertRaises(ValueError):
                proof.compare(broken, self.rows)
        changed = self.rows.copy()
        case = Case("binding", 1, 1, 1, 0, 1)
        changed[case] = changed[case]._replace(advance=1)
        with self.assertRaisesRegex(ValueError, "publisher vector"):
            proof.compare(self.output, changed)
        del changed[case]
        with self.assertRaisesRegex(ValueError, "inventory"):
            proof.compare(self.output, changed)


if __name__ == "__main__":
    unittest.main()
