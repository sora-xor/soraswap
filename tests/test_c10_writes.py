# SPDX-License-Identifier: Apache-2.0
"""C10 direct-write witnesses and kernel checks on independently assembled words."""
from collections import Counter
from dataclasses import replace
import os
from pathlib import Path
from struct import pack
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules
from test_c10_header import artifact, _header
from test_code_binding import BLOB, PATH, SCHEMA, _frame, _pointer
import c10_header
import check_c10 as flow
import check_c10_writes as writes
from check_asset_access import check_bundle, theorem_audit
from verify_contract_proofs import Images, ROOT

EXECUTOR = "launchpad.liquidity_executor"
SITE = writes.Site("move_seed", 0, 501, 44, 6)
RET, HALT, ABORT = 0x48004000, 0x49000000, 0x60000004
PUBLISH, TRANSFER = 0x600000e0, 0x6000002c


def _copy(dst, src):
    return 0x20000000 | dst << 19 | src << 14


SELECT = (_copy(7, 0), _copy(10, 24), _copy(11, 23), _copy(12, 9), _copy(13, 8), _copy(14, 7))
FRAME = (PUBLISH, _copy(15, 10), _copy(10, 11), PUBLISH, _copy(11, 10), _copy(10, 12),
         PUBLISH, _copy(12, 10), _copy(10, 13), PUBLISH, _copy(13, 10), _copy(10, 14),
         PUBLISH, _copy(14, 10), _copy(10, 15))
TRIPLE = (PUBLISH, _copy(13, 10), _copy(10, 11), PUBLISH, _copy(11, 10),
          _copy(10, 12), PUBLISH, _copy(12, 10), _copy(10, 13))
REGISTER = (0x34200045, 0x2018001d, 0x20100001, _copy(10, 9), PUBLISH, _copy(15, 10),
            _copy(10, 23), PUBLISH, _copy(14, 10), _copy(10, 15), _copy(11, 4),
            _copy(12, 3), _copy(13, 2))
PRELUDE = """import SoraSwap.CodeC10Entry
open SoraSwap SoraSwap.CodeC10Image
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
"""


def _code(words):
    return pack(f"<{len(words)}I", *words)


def _seed(words=(*SELECT, *FRAME, TRANSFER, RET)):
    # Preserve the reviewed service PC. A private call from word 1 enters
    # selection at 480. Its only legal continuation is the return at 2.
    return artifact(_code((HALT, 0x46080000 | 479, RET, *([HALT] * 477), *words)),
                    "seed_liquidity", 4)


def _images(raw):
    return Images({EXECUTOR: {"artifact_hex": raw.hex()}}, {EXECUTOR: []})


def _file(owner, words, *, index=0, pointers=()):
    if pointers:
        # Place the first pointer at its reviewed index, after scalar slots.
        head = _header().split(b"LTLB")[0]
        count = index + len(pointers)
        first = 16 + count * 8
        offsets = [(1 << 56) + first + 8 * i for i in range(index)]
        data = bytes(index * 8)
        for pointer in pointers:
            offsets.append(first + len(data))
            data += pointer
        pad = (-len(head) - first - len(data)) % 4
        head += b"LTLB" + pack(f"<III{count}Q", count, pad, len(data), *offsets) + data + bytes(pad)
        raw = head + _code(words)
    else:
        raw = artifact(_code(words))
    _, offset, _ = c10_header.parse(raw)
    return f'⟨"{owner}",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'


def _edges(words):
    return [flow.outgoing(pc, word) for pc, word in enumerate(words)]


class WriteWitnessTest(unittest.TestCase):
    def test_catalog(self):
        book = writes.catalog()
        sites = [(owner, s) for owner, group in book.items() for s in group]
        self.assertEqual(book[EXECUTOR], [SITE])
        self.assertEqual((len(book), len(sites)), (19, 42))
        self.assertEqual(len({(k, s.pc) for k, s in sites}), 42)
        self.assertEqual(len({(k, s.method, s.ordinal) for k, s in sites}), 42)
        self.assertEqual(Counter(s.code for _, s in sites), {44: 34, 34: 4, 35: 3, 32: 1})
        self.assertEqual(sum(s.count for _, s in sites), 449)
        with patch.object(Path, "read_text", return_value='  ⟨"x.y","main",0,42,.other,4,'):
            with self.assertRaisesRegex(ValueError, "unknown direct operation"):
                writes.catalog()
        with self.assertRaisesRegex(ValueError, "missing images"):
            writes.extend("", _images(_seed()))

    def test_physical_inventory(self):
        for sites in ([], [SITE, SITE], [replace(SITE, pc=500)], [replace(SITE, code=34)]):
            with self.subTest(sites=sites), self.assertRaisesRegex(ValueError, "physical instructions"):
                writes.witnesses(EXECUTOR, _seed(), sites, 0)
        # Neither an unknown 24-bit service ending in 0x2c nor an extra
        # write hidden after a return can stand in for the reviewed set.
        for tail in ((0x6001002c, RET), (TRANSFER, RET, TRANSFER, RET)):
            with self.subTest(tail=tail), self.assertRaisesRegex(ValueError, "physical instructions"):
                writes.witnesses(EXECUTOR, _seed((*SELECT, *FRAME, *tail)), [SITE], 0)
        overlap = _seed((*SELECT, *FRAME[:-1], TRANSFER, TRANSFER, RET))
        for raw, sites in ((_seed(), [replace(SITE, count=49)]),
                           (overlap, [replace(SITE, pc=500), SITE]),
                           (artifact(_code((TRANSFER, RET))), [replace(SITE, pc=0)])):
            with self.subTest(sites=sites), self.assertRaisesRegex(ValueError, "selection span"):
                writes.witnesses(EXECUTOR, raw, sites, 0)
        with self.assertRaisesRegex(ValueError, "writer labels"):
            writes.witnesses(EXECUTOR, _seed(), [replace(SITE, method=f"m{i}") for i in range(5)], 0)

    def test_stack_resumes_the_right_caller(self):
        # Two calls reach the same RET with different saved continuations.
        words = (0x46080004, 0x4b000003, TRANSFER, RET, RET)
        self.assertEqual(writes.balanced(_edges(words), words, {2: 2}, 0), {2: [4, 1, 4, 2]})
        for final in (HALT, ABORT):
            blocked = (*words[:-1], final)
            self.assertEqual(flow.witnesses(_edges(blocked), {2: 2}, 0), {2: [1, 2]})
            with self.assertRaisesRegex(ValueError, "no call stack witness"):
                writes.balanced(_edges(blocked), blocked, {2: 2}, 0)
        recursive = (0x46080000, TRANSFER, RET)
        with self.assertRaisesRegex(ValueError, "reviewed limits"):
            writes.balanced(_edges(recursive), recursive, {1: 1}, 0)


class WriteKernelTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Entry")

    def test_catalog_and_balanced_history(self):
        # Nested short and long calls. The same syscall occurs both in
        # the callee and after returning to the outer caller.
        words = (0x46080003, TRANSFER, RET, 0x4b000002, RET, TRANSFER, RET)
        paths = writes.balanced(_edges(words), words, {1: 1, 5: 5}, 0)
        self.assertEqual(paths, {5: [3, 5], 1: [3, 5, 6, 4, 1]})
        book = [f'("{owner}","{s.method}",{s.ordinal},{s.pc},{s.code},{s.count})'
                for owner, group in writes.catalog().items() for s in group]
        lines = [PRELUDE, "open CodeC10Catalog",
                 "example : book.map CodeCatalog.Card.source = CodeCatalog.book.map CodeCatalog.Card.source := sources",
                 "example : (book.map CodeCatalog.Card.address).Nodup := physical",
                 "example : (book.map CodeCatalog.Card.key).Nodup := logical",
                 "example : (book.map fun c => (c.owner,c.method,c.ordinal,c.pc,CodePolicy.number c.op,c.count)) =",
                 f"  [{','.join(book)}] := by decide +kernel",
                 f"def calls : CodeFlow.Text := ⟨{len(words)},0x{_code(words)[::-1].hex()}⟩"]
        for goal, path, expected in ((1, paths[1], "true"), (5, paths[5], "true"),
                                     (1, [1], "false"), (1, [3, 5, 6, 1], "false"),
                                     (1, paths[5], "false")):
            lines.append(f"example : CodeC10Steps.walk calls {goal} 0 [] {path} = {expected} := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_generated_entry_and_wrong_coverage(self):
        raw = _seed()
        source = flow.PRELUDE + flow.image(0, EXECUTOR, raw).source + """
def compiled : List SoraSwap.CodeC10Policy.Loaded := [⟨raw0,roots0,certified0⟩]
"""
        with patch.object(writes, "catalog", return_value={EXECUTOR: [SITE]}):
            proof, report = writes.extend(source, _images(raw))
        self.assertIn("1 direct C10", report)
        self.assertIn("`directWrites", proof)
        self.assertIn("`verifiedWrites", proof)
        self.assertIn("(501,[480, 481", proof)
        # This one-image proof checks the generated direct-write result.
        # The global coverage test must still report missing owners.
        direct, marker, _ = proof.partition("theorem verifiedWrites")
        self.assertTrue(marker)
        # Keep the file and the service reachable. Check that the kernel
        # rejects a skipped instruction, an unrelated root, and wrong PC/ID.
        check_bundle(direct + theorem_audit(("source0", "directWrites")) + """
open CodeC10Entry
example : CodeC10Entry.complete compiled = false := by decide +kernel
example : sites image0 = [(501,44)] := by decide +kernel
example : rows image0 selection0 roots0 [[(501,[501])]] = false := by decide +kernel
example : rows image0 selection0 roots0 [[]] = false := by decide +kernel
example : rows image0 selection0 [⟨"other",4,1⟩] writes0 = false := by decide +kernel
example : CodeC10WriteFlow.checkAt (text raw0) {selection0 with sites := [(500,44)]} 501 = false :=
  by decide +kernel
example : CodeC10WriteFlow.checkAt (text raw0) {selection0 with sites := [(501,34)]} 501 = false :=
  by decide +kernel
example : (cards image0).all (checkCard image0 {selection0 with distances := 0}) = false :=
  by decide +kernel
example : CodeC10WriteFlow.enters selection0 1 481 (.jump 481) = false := by decide +kernel
example : CodeC10WriteFlow.enters selection0 480 481 (.call 481) = false := by decide +kernel
""", ROOT / "formal")

    def test_mutated_transfer_words(self):
        # A valid publication cannot compensate for a bad scope or
        # reversed sources. Conversely, selection stops before publication.
        lines = [PRELUDE, "def seed : CodeCatalog.Card := {CodeC10Catalog.book[14] with pc := 21}"]
        for i, (selection, publication, service, operands, packet) in enumerate([
            (SELECT, FRAME, TRANSFER, "true", "true"),
            ((_copy(7, 9), *SELECT[1:]), FRAME, TRANSFER, "false", "true"),
            ((SELECT[0], _copy(10, 23), _copy(11, 24), *SELECT[3:]), FRAME, TRANSFER, "false", "true"),
            ((*SELECT[:-1], SELECT[-1] | 1), FRAME, TRANSFER, "false", "true"),
            (SELECT, (*FRAME[:2], _copy(10, 12), *FRAME[3:]), TRANSFER, "true", "false"),
            (SELECT, (*FRAME[:12], HALT, *FRAME[13:]), TRANSFER, "true", "false"),
            (SELECT, FRAME, 0x60000022, "true", "false"),
        ]):
            raw = _file(EXECUTOR, (*selection, *publication, service, RET))
            lines.extend([
                f"def f{i} : File := {raw}",
                f"example : CodeC10Origin.verify f{i} seed = {operands} := by decide +kernel",
                f"example : CodeC10Publish.check f{i} 21 44 = {packet} := by decide +kernel",
            ])
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_literals_and_supply_operations(self):
        # C10 moved N3xAsset to slots 17/18. Rebuild all checksums on
        # altered literals to keep failures specific to the reviewed schema.
        lines = [PRELUDE, "def burn : CodeCatalog.Card := {CodeC10Catalog.book[19] with pc := 19}"]
        selection = (0x34500011, 0x60000050, _copy(11, 10), 0x34500012, 0x60010036,
                     0x30c28008, _copy(10, 23), _copy(11, 24), 0x30dfc018, _copy(12, 27))
        for i, (key, code, valid) in enumerate([(b"N3xAsset", 8, "true"), (b"NotAsset", 8, "false"),
                                               (b"N3xAsset", 7, "false")]):
            pointers = (_pointer(_frame(PATH, bytes([len(key)]) + key)),
                        _pointer(_frame(SCHEMA, BLOB[:-1] + bytes([code]), 0)))
            raw = _file("n3x.n3x_hub", (*selection, *TRIPLE, 0x60000023, RET), index=17, pointers=pointers)
            lines.extend([
                f"def hub{i} : File := {raw}",
                f"example : CodeC10Origin.verify hub{i} burn = {valid} := by decide +kernel",
                f"example : CodeC10Publish.check hub{i} 19 35 = true := by decide +kernel",
            ])
        for i, (tag, value, words, valid) in enumerate([
            (6, b"SALE", REGISTER, "true"), (6, b"FAKE", REGISTER, "false"),
            (9, b"SALE", REGISTER, "false"), (6, b"SALE", (0x34200044, *REGISTER[1:]), "false"),
            (6, b"SALE", (REGISTER[0], 0x2018001c, *REGISTER[2:]), "false"),
        ]):
            raw = _file("launchpad.sale_factory", (*words, 0x60000020, RET), index=69,
                        pointers=(_pointer(value, tag),))
            lines.append(f"example : CodeC10Publish.check {raw} 13 32 = {valid} := by decide +kernel")
        mint = _file("bridge.sccp_bridge", (*TRIPLE, 0x60000022, RET))
        lines.extend([
            f"def mint : File := {mint}",
            "example : CodeC10Publish.check mint 9 34 = true := by decide +kernel",
            "example : CodeC10Publish.check mint 9 35 = false := by decide +kernel",
        ])
        check_bundle("\n".join(lines), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "no selected C10 artifacts")
    def test_compiled_seed(self):
        folder = Path(os.environ["SORASWAP_C10_ARTIFACTS"])
        raw = (folder / "launchpad/liquidity_executor.to").read_bytes()
        source, count = writes.witnesses(EXECUTOR, raw, writes.catalog()[EXECUTOR], 0)
        self.assertEqual(count, 1)
        check_bundle("\n".join([PRELUDE, flow.image(0, EXECUTOR, raw).source,
                                source]), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
