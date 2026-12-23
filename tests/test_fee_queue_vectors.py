# SPDX-License-Identifier: Apache-2.0
"""Stateful fee-queue commands and correspondence to the reviewed Rust store."""
from collections import Counter
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_fee_queue_vectors as proof
from check_fee_queue_vectors import MAX, UNIT, hold, replay


class FeeQueueVectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (ROOT / "formal/.lake/build/lib/lean/SoraSwap/QueueStore.olean").is_file():
            build_lean_modules("SoraSwap.QueueStore")
        cls.output = proof.lean()

    def test_inventory_and_lean(self):
        proof.compare(self.output, "Lean")
        self.assertEqual(proof.inputs().decode("ascii").splitlines(), list(proof.VECTORS))
        self.assertEqual(len(set(proof.VECTORS)), 231)
        self.assertEqual(Counter(v.split()[0] for v in proof.VECTORS),
                         {"hold": 494, "drop": 172, "reset": 134})
        self.assertEqual(Counter(replay(proof.VECTORS)), {"ok": 646, "no": 154})

    def test_duplicate_ids_empty_and_zero_holds(self):
        sequence = [hold(0), hold(0, (0, 1, 1, 1)), "drop 0", hold(0, (0, 1, 0, 0)),
                    hold(0), "drop 0", "drop 0", hold(0, (0, 1, 1, 1)), "reset", hold(0)]
        self.assertEqual(list(replay(sequence)), "ok no ok ok no ok ok ok ok ok".split())

    def test_fresh_capacity_and_atomicity(self):
        for k in range(4):
            rows = [(j, 1, 5, 5) for j in range(4)]
            sequence = [hold(1, (k, 1, 2, 2)), hold(2, (k, 1, 0, 1)), hold(2, (k, 1, 3, 5)),
                        hold(3, *rows), "drop 2", hold(3, *rows), "drop 1", hold(3, *rows),
                        hold(4, (k, 2, 5, 5)), hold(5, (k, 1, 1, 5)), "drop 3", hold(5, (k, 1, 1, 5))]
            self.assertEqual(list(replay(sequence)), "ok no ok no ok no ok ok ok no ok ok".split())

    def test_namespaces(self):
        separate = [hold(k, (k, 255, 5, 5)) for k in range(4)]
        combined = hold(255, *((k, 255, 1, 5) for k in range(4)))
        self.assertEqual(list(replay([*separate, combined, "drop 0", combined])),
                         "ok ok ok ok no ok no".split())

    def test_original_order_and_decimal_boundaries(self):
        self.assertFalse(proof.fits(MAX + 1))
        self.assertTrue(proof.fits(MAX + 3))
        for k in range(4):
            # A smaller rank for the wide candidate affects the next request.
            self.assertEqual(list(replay(proof.ordered(k, 0))), ["ok"] * 4 + ["no"] + ["ok"] * 6)
            self.assertEqual(list(replay(proof.ordered(k, 255))), ["ok"] * 11)
            for scale in range(29):
                wide = MAX * 10**scale
                first = hold(0, (k, 2, wide, wide))
                second = hold(1, (k, 2, 1, MAX * UNIT))
                self.assertEqual(list(replay([first, second, "drop 0", second])), ["ok", "no", "ok", "ok"])

    def test_fixture_contract(self):
        row = (0, 0, 1, 1)
        for args in ((256,), (-1,), (0, row, row), (0, (4, 0, 1, 1)), (0, (0, 256, 1, 1)),
                     (0, (0, 1, -1, 1)), (0, (1, 0, MAX + 1, 0)), (0, (2, 0, 0, MAX * UNIT + 1))):
            with self.assertRaises(ValueError):
                hold(*args)

    def test_exact_output(self):
        for bad in (self.output[:-1], self.output + b"ok\n", self.output.replace(b"no", b"ok"),
                    self.output.replace(b"\n", b"\r\n"), b""):
            with self.assertRaises(ValueError):
                proof.compare(bad, "altered")

    def test_guarded_store(self):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            self.skipTest("native fee queue checks require an Iroha workspace")
        src = proof.guard.sources(iroha)
        code = proof.probe_source(src)
        store = proof.guard.store_source(src["queue"])
        self.assertEqual(code.count(store), 1)
        self.assertNotIn("// __STORE__", code)
        for anchor in ("impl<K: Ord + Clone> LiveFeeTotals<K> {", "impl LiveFeeHold {",
                       "impl FeeAdmissionReservationStore {"):
            self.assertIn(proof.guard.item(src["queue"], anchor), store)
        for old in ("total.mantissa().bit_len()", "self.ensure_capacity(&reservation)?;",
                    "self.live_by_entrypoint.remove(hash)", "self.leases.release(&reservation.relay_lease_charges);"):
            with self.subTest(original=old):
                self.assertIn(old, store)
                changed = src["queue"].replace(old, "other")
                with self.assertRaisesRegex(ValueError, "review Iroha sponsor fees in queue$"):
                    proof.probe_source({**src, "queue": changed})


if __name__ == "__main__":
    unittest.main()
