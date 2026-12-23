# SPDX-License-Identifier: Apache-2.0
"""Transitive closure, exact word ownership and stable-read exclusion controls."""
from pathlib import Path
import re
from struct import pack_into, unpack_from
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_coverage as proof


def synthetic_code():
    """Reassemble only selected blocks and fallback words for artifact-free checks."""
    code = bytearray(4*proof.loop.LENGTH)
    for module in proof.MODULES:
        model = module.MODEL.read_text()
        for name, (pc, count) in module.BLOCKS.items():
            body, = re.findall(rf"^def {name} : List Nat :=\s*\[([^\]]+)\]$", model, re.M)
            pack_into(f"<{count}I", code, 4*pc, *(int(x, 16) for x in body.split(",")))
    for pc, word in proof.FALLBACK.items():
        pack_into("<I", code, 4*pc, word)
    return code


class AuctionCoverage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.code = synthetic_code()

    def test_both_roots(self):
        proof.check_code(self.code)
        graph = proof.control(self.code)
        self.assertEqual(len(graph), 2091)
        self.assertEqual(len(proof.CALLS), 27)
        self.assertEqual(len(proof.FUNCTIONS), 20)
        for pc, count in ((866, 2003), (2614, 2073)):
            full = proof.walk(graph, [pc])
            selected = proof.walk(graph, [pc], proof.CUTS)
            self.assertEqual(len(full), count)
            self.assertEqual(full - selected, set(proof.FALLBACK))
            self.assertIn(32, selected)
            self.assertIn(37, selected)
            self.assertNotIn(2614 if pc == 866 else 866, selected)
        self.assertEqual(proof.walk(graph, proof.ROOTS), proof.OWNER.keys())
        self.assertEqual({(pc, dest) for pc, dests in graph.items() for dest in dests
                          if dest in proof.FALLBACK and pc not in proof.FALLBACK}, proof.CUTS)

    def test_calls_aborts_and_control(self):
        for pc, target in proof.CALLS.items():
            # A different valid helper, keeping the instruction a direct JAL.
            changed = 783 if target != 783 else 884
            code = self.code.copy()
            pack_into("<I", code, 4*pc, 0x46010000 | ((changed-pc) & 65535))
            with self.assertRaisesRegex(ValueError, "changed call"):
                proof.control(code)
        for pc in proof.SHARED_ABORT:
            code = self.code.copy()
            pack_into("<I", code, 4*pc, 0x46000000 | ((33-pc) & 65535))
            with self.assertRaisesRegex(ValueError, "cross-function"):
                proof.control(code)
        for pc, word in (
                (875, 0x46020009),      # unreviewed link register
                (875, 0x4601000a),      # interior of impl
                (923, 0x46000001),      # bypass shared rejection
                (37, 0x20000000),       # missing abort
                (6151, 0x4600ff0f),     # wrong counter target
                (865, 0x48001f00),      # indirect return via stack pointer
                (2921, 0x41150001),     # both arms enter excluded code
                (6000, 0x41150010),     # extra entry to fallback
                (1386, 0x70000000)):    # unreviewed opcode
            code = self.code.copy()
            pack_into("<I", code, 4*pc, word)
            with self.assertRaises(ValueError, msg=f"word {pc}"):
                proof.control(code)

    def test_excluded_words_and_lean_binding(self):
        self.assertEqual(len(proof.FALLBACK), 24)
        for pc in proof.FALLBACK:
            code = self.code.copy()
            code[4*pc] ^= 1
            with self.assertRaises(ValueError, msg=f"fallback {pc}"):
                proof.check_code(code)
        stable, grid = proof.STABLE.read_text(), proof.GRID.read_text()
        for old, new in (("2922,", "2921,"), ("6001,", ""), ("6169]", "6169,6169]"),
                         ("pc ∈ fallback", "pc ∉ fallback"), ("a = b", "a ≠ b")):
            self.assertIn(old, stable)
            with self.assertRaises(ValueError):
                proof.stable(stable.replace(old, new), grid)
        with self.assertRaisesRegex(ValueError, "grid"):
            proof.stable(stable, grid.replace("i.stop", "i.key"))

    def test_missing_duplicate_and_reassigned_selection(self):
        def selections():
            return {m.MODEL.stem: dict(m.BLOCKS) for m in proof.MODULES}
        for module, block in (("AuctionLoop", "callSweep"), ("AuctionReads", "abortWords"),
                              ("AuctionEntry", "restoreWords"), ("AuctionPersist", "closeWords")):
            current = selections()
            del current[module][block]
            with self.assertRaises(ValueError):
                proof.selections(current)
        for target in (32, 2922, 866, 0):
            current = selections()
            current["AuctionLoop"]["extra"] = target, 1
            with self.assertRaises(ValueError):
                proof.selections(current)
        current = selections()
        current["AuctionSweep"]["unexpected"] = current["AuctionEntry"].pop("lotWords")
        with self.assertRaisesRegex(ValueError, "ownership"):
            proof.selections(current)

    def test_source_closure(self):
        source = proof.loop.RETAINED.read_bytes()
        proof.source_graph(source)
        for old, new in ((b"close_epoch() authorize(Entry)", b"close_epoch() authorize(Admin)"),
                         (b"close_epoch_impl(0);", b"assert_active_epoch();"),
                         (b"persist_current_epoch_state();", b"assert_active_epoch();"),
                         (b"let quantity zero = 0;", b"let quantity zero = 1;"),
                         (b"left <= right", b"left >= right"),
                         (b"tick_price(tick), scale: scale", b"tick_price(1000), scale: scale"),
                         (b"fn close_epoch()", b"fn close_epocX()")):
            self.assertIn(old, source)
            with self.assertRaises(ValueError, msg=old.decode()):
                proof.source_graph(source.replace(old, new))

    @unittest.skipUnless(proof.loop.ARTIFACT.is_file(), "checked after artifact compilation")
    def test_live_image_metadata_offline(self):
        proof.check()
        image = proof.loop.ARTIFACT.read_bytes()
        fallback, = unpack_from("<Q", image, proof.loop.DIRECTORY + 16 + 8*92)
        for offset in (3360, 3417, 3573, 3585, 3657, 4107, proof.loop.DIRECTORY + fallback + 7):
            changed = bytearray(image)
            changed[offset] ^= 1
            with self.assertRaises(ValueError):
                proof.descriptor(changed)
        budget, mapping = proof.sidecars(proof.loop.ARTIFACT, image)
        for rows, pc, field in ((budget, 866, "frame_bytes"), (budget, 5851, "pc_end"),
                                (mapping, 1445, "byte_start"), (mapping, 6160, "byte_end")):
            record, = [r for r in rows if r["pc_start"] == pc*4]
            record[field] += 1
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping)
            record[field] -= 1
        special, = [r for r in mapping if r["pc_start"] == 6160*4]
        with self.assertRaises(ValueError):
            proof.locations(budget, mapping + [special])
        with self.assertRaises(ValueError):
            proof.locations(budget, [r for r in mapping if r is not special])


if __name__ == "__main__":
    unittest.main()
