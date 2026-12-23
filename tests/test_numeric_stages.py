# SPDX-License-Identifier: Apache-2.0
"""The staged decoder gate uses only synthetic/public vectors."""
from collections import Counter
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_numeric_stages as stages


class Stages(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = stages.cases()
        cls.by_name = {(r.mode, r.name): r for r in cls.rows}

    def test_inventory(self):
        self.assertEqual(len(self.by_name), len(self.rows))
        self.assertEqual(len({(r.mode, r.kind, r.data) for r in self.rows}), 1986)
        self.assertEqual(Counter(r.mode for r in self.rows), {"frame": 573, "envelope": 690, "record": 750})
        self.assertEqual(Counter(r.mode for r in self.rows if r.value is not None),
                         {"frame": 171, "envelope": 171, "record": 171})

    def test_boundary_shapes(self):
        for n in range(1, 65):
            for sign, value in (("min", -(1 << (8*n-1))), ("max", (1 << (8*n-1))-1)):
                label = f"width-{n}-{sign}"
                frame = self.by_name["frame", label]
                self.assertEqual(frame.value, (value, 0))
                self.assertEqual(frame.data[40:44], n.to_bytes(4, "little"))
                self.assertEqual(int.from_bytes(frame.data[44:], "little", signed=True), value)
                longer = self.by_name["frame", label + "-extended"]
                self.assertIsNone(longer.value)
                self.assertEqual(int.from_bytes(longer.data[44:], "little", signed=True), value)
                self.assertEqual(len(longer.data), 45+n)
                self.assertEqual(int.from_bytes(longer.data[31:39], "little"),
                                 stages.numeric.crc64(longer.data[40:]))
                self.assertEqual(self.by_name["record", label + "-extended"].data[54:], longer.data)

    def test_scaled_probe_and_sign(self):
        for mode in ("frame", "record", "envelope"):
            for kind in (1, 2):
                for m in (0, 1, -1, 2**64 + 4, 2**64 + 3, -(2**64 + 3)):
                    with self.subTest(mode=mode, kind=kind, m=m):
                        checked = self.by_name[mode, f"scaled-{kind}-28-{m}"]
                        self.assertEqual(checked.value is not None,
                                         (kind == 1 or m > 0) and abs(m) % 10 != 0)
                        self.assertIsNone(self.by_name[mode, f"scaled-{kind}-29-{m}"].value)

    def test_rewritten_outer_lengths(self):
        for row in self.rows:
            if row.name.startswith("field-"):
                self.assertIsNone(row.value)
                self.assertEqual(int.from_bytes(row.data[31:39], "little"), stages.numeric.crc64(row.data[40:]))

    def test_process_results(self):
        rows = [self.by_name["frame", "int_one"], self.by_name["record", "size-0"]]
        for source in ("Lean", "Iroha"):
            stages.results(rows, "ok 0 1 0\nno\n", source)
            for bad in ("no\n", "ok 0 1 1\nno\n", "ok 1 1 0\nno\n", "ok 0 -1 0\nno\n",
                        "ok 0 1 0\nok\n", "no\nok\n", "ok\nno\nno\n", "ok\n", "ok\nno\n"):
                with self.subTest(source=source, output=bad), self.assertRaises(ValueError):
                    stages.results(rows, bad, source)

    def test_oracle_is_opt_in(self):
        rows = [self.by_name["frame", "int_one"]]
        with patch.object(stages.subprocess, "check_output", return_value="ok 0 1 0\n") as run:
            stages.compare(rows, stages.private.FORMAL, None)
            self.assertEqual(run.call_count, 1)
        with patch.object(stages.subprocess, "check_output", side_effect=["ok 0 1 0\n", "no\n"]) as run:
            with self.assertRaisesRegex(ValueError, "Iroha disagreed"):
                stages.compare(rows, stages.private.FORMAL, Path(__file__))
            self.assertEqual(run.call_args.args[0], [str(Path(__file__).resolve())])

        failure = stages.subprocess.CalledProcessError(1, ["oracle"])
        with patch.object(stages.subprocess, "check_output", side_effect=["no\n", failure]):
            with self.assertRaises(stages.subprocess.CalledProcessError):
                stages.compare([self.by_name["record", "size-0"]], stages.private.FORMAL, Path(__file__))

    def test_pinned_sources(self):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            self.skipTest("native controls require an Iroha workspace")
        src = stages.numeric.sources(iroha)
        stages.check_sources(src)
        for key, before, after in (("big", "*previous & 0x80", "*previous & 0x40"),
                                   ("num", "remainder << 64", "remainder << 32"),
                                   ("num", "if scale == 0", "if scale == 1"),
                                   ("abi", "used != body.len()", "used > body.len()"),
                                   ("abi", "pub fn decode_frame_observed", "pub fn alternate")):
            with self.subTest(change=before), self.assertRaises(ValueError):
                stages.check_sources({**src, key: src[key].replace(before, after)})

