# SPDX-License-Identifier: Apache-2.0
"""Independent word, state-read, join and typed literal examples for the Lean checker."""
from pathlib import Path
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import _frame, _file, _pointer
from test_code_header import artifact
from check_asset_access import check_bundle
import check_code_values as values

ROOT = Path(__file__).resolve().parents[1]
ALLOC, RET = 0x201F1FC0, 0x48000100
READ, SKIP = 0x60000050, 0x400A0003
# Branch on unknown r7. Each arm assigns the second ABI argument to r4.
JOIN = [ALLOC, 0x40070003, 0x30040A08, 0x46000002, 0x30040A08, RET]
# A missing record takes the branch to RET, skipping the selection at 5.
GUARD = [ALLOC, 0x340A0001, READ, SKIP, 0x20040001, 0x20050400, RET]
# Pass one argument from stack offset 0 and select the second of two result words.
CALL = [ALLOC, 0x30040A08, 0x311F0400, 0x200A1F00, 0x200B0001,
        0x200C1F10, 0x200D0002, 0x46010003, 0x30051F18, RET, RET]
PRELUDE = """import SoraSwap.CodeVisible
open SoraSwap
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
"""


def _check(*lines):
    check_bundle(PRELUDE + "\n".join(lines), ROOT / "formal")


def _raw(words):
    code = pack(f"<{len(words)}I", *words)
    raw = artifact(code)
    return f'⟨"sample",{len(raw)},0x{raw[::-1].hex()},{len(raw)-len(code)}⟩'


def _proof(words, name, ok, marks="[]"):
    return (f"example : CodeValues.check {_raw(words)} {marks} 1 {name} = "
            f"{str(ok).lower()} := by decide +kernel")


def _change(words, i, w):
    return words[:i] + [w] + words[i+1:]


class CodeValuesTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeVisible")

    def test_profiles_and_witnesses(self):
        jobs = [a for group in values.ACTIVATIONS.values() for a in group]
        self.assertEqual(len(jobs), 13)
        self.assertEqual(sum(len(a.goals) for a in jobs), 23)
        rejected = [flag for a in jobs for flag, _ in values.modes(a)]
        self.assertEqual((rejected.count(False), rejected.count(True)), (20, 13))
        words, _ = values.image(artifact(pack("<6I", *JOIN)))
        self.assertEqual(words, JOIN)
        self.assertEqual(values.witness(GUARD, {}, 1, {2: True}, 5), [2, 3, 4, 5])
        with self.assertRaisesRegex(ValueError, "missing symbolic path"):
            values.witness(GUARD, {}, 1, {2: False}, 5)
        with self.assertRaisesRegex(ValueError, "cyclic activation"):
            values.witness([ALLOC, 0x46000000], {}, 1, {}, 2)
        with self.assertRaisesRegex(ValueError, "mandatory read failure"):
            values.infer(GUARD, {}, values.Activation(0, (2,), {5: (4,)}), {}, rejected=True)
        with self.assertRaisesRegex(ValueError, "no symbolic value"):
            values.infer(_change(JOIN, 4, 0x30040A00), {}, values.Activation(0, (), {5: (4,)}), {})
        with self.assertRaisesRegex(ValueError, "leaves the image"):
            values.infer([ALLOC, 0x4600FFFE], {}, values.Activation(0, (), {}), {})
        with self.assertRaises(KeyError):
            values.address(("frame", 0), 248)
        self.assertEqual(values.address(("frame", 32), 248), ("stack", 24))

    def test_unrelated_unknown_store_address(self):
        # r7 is unavailable at the store, but a later r4 assignment is independent.
        words = [ALLOC, 0x31070600, 0x20040001, RET]
        rows = values.infer(words, {}, values.Activation(0, (), {3: (4,)}), {})
        self.assertEqual(rows[3], [(("reg", 4), ("num", 1))])
        _check(values.tree("unrelated", rows), _proof(words, "unrelated", True))

    def test_branch_join_and_paths(self):
        rows = values.infer(JOIN, {}, values.Activation(0, (), {5: (4,)}), {})
        self.assertEqual(rows[5], [(("reg", 4), ("param", 1))])
        _check(values.tree("both", rows), values.tree("partialRows", {i: v for i, v in rows.items() if i != 4}),
               _proof(JOIN, "both", True), _proof(JOIN, "partialRows", False), _proof(JOIN, ".empty", False),
               _proof(_change(JOIN, 2, 0x30040A00), "both", False),
               _proof(_change(JOIN, 4, 0x30040A00), "both", False),
               _proof(_change(JOIN, 4, 0x30040A09), "both", False),
               'def goal (i : Nat) : CodeRecipes.Goal := ⟨5,[("amount",.reg 4,.param i)]⟩',
               'example : CodeTrack.claim both false (goal 1) = true := by decide +kernel',
               'example : CodeTrack.claim both false (goal 0) = false := by decide +kernel',
               f'def file : CodeImage.File := {_raw(JOIN)}',
               'example : CodeWalk.walk file [] 5 1 CodeValues.initial [2,3,5] = true := by decide +kernel',
               'example : CodeWalk.walk file [] 5 1 CodeValues.initial [4,5] = true := by decide +kernel',
               'example : CodeWalk.walk file [] 5 1 CodeValues.initial [5] = false := by decide +kernel')

    def test_read_guard(self):
        act = values.Activation(0, (2,), {5: (4,)})
        good = values.infer(GUARD, {}, act, {2: True})
        miss = values.infer(GUARD, {}, act, {2: False}, rejected=True)
        self.assertNotIn(5, miss)
        _check(values.tree("present", good), values.tree("absent", miss),
               _proof(GUARD, "present", True, "[(2,true)]"),
               _proof(GUARD, "absent", True, "[(2,false)]"),
               _proof(GUARD, "absent", False, "[(2,true)]"),
               _proof(GUARD, "absent", False, "[]"),
               _proof(_change(GUARD, 3, 0x410A0003), "absent", False, "[(2,false)]"),
               'def goal : CodeRecipes.Goal := ⟨5,[("word",.reg 4,.num 1)]⟩',
               'example : CodeTrack.claim absent true goal = true := by decide +kernel',
               'example : CodeTrack.claim present true goal = false := by decide +kernel')

    def test_private_result(self):
        rows = values.infer(CALL, {}, values.Activation(0, (), {9: (5,)}), {})
        self.assertEqual(rows[9], [(("reg", 5), ("result", 10, 2, 1, ("pair", ("param", 1), ("num", 0))))])
        _check(values.tree("privateCall", rows), _proof(CALL, "privateCall", True),
               *[_proof(_change(CALL, i, word), "privateCall", False) for i, word in
                 [(1, 0x30040A00), (2, 0x311F0401), (4, 0x200B0000), (5, 0x200C1F18),
                  (6, 0x200D0001), (7, 0x46010002), (8, 0x30051F10)]])

    def test_typed_literals(self):
        name_schema = (0xB9A55EDCD76073BC675B9ED2F46B3AB7).to_bytes(16, "little")
        zero_schema = (0xE34E2706EBF278B6E8E01CC8849976E4).to_bytes(16, "little")
        name = _pointer(_frame(name_schema, b"\x05Field"), tag=3)
        zero = _pointer(_frame(zero_schema, bytes(5), flags=0), tag=16)
        one = _pointer(_frame(zero_schema, bytes(4) + b"\x01", flags=0), tag=16)
        _check(f"def file : CodeImage.File := {_file(name, zero, one)}",
               'example : CodeData.mapName file 0 "Field" := by decide +kernel',
               'example : ¬ CodeData.mapName file 0 "Other" := by decide +kernel',
               'example : CodeData.zeroPayload file 1 := by decide +kernel',
               'example : ¬ CodeData.zeroPayload file 2 := by decide +kernel',
               'example : ¬ CodeData.zeroPayload file 0 := by decide +kernel')


if __name__ == "__main__":
    unittest.main()
