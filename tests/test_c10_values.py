# SPDX-License-Identifier: Apache-2.0
"""Regression checks for C10 activation certificates and their Lean verifier."""
from collections import Counter
import os
from pathlib import Path
from struct import pack
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules
from test_c10_header import _header, _pointer
from test_c10_writes import _file
from check_asset_access import check_bundle
import check_c10_values as values
from verify_contract_proofs import Images, ROOT


def _i(op, dst, src, imm=0):
    return op << 24 | dst << 19 | src << 14 | (imm & 0x3fff)


ALLOC, RET = _i(0x20, 31, 31, -192), 0x48004000
PARAM = _i(0x30, 4, 10, 8)
JOIN = [ALLOC, _i(0x40, 7, 0, 3), PARAM, 0x46000002, PARAM, RET]
GUARD = [ALLOC, _i(0x30, 10, 10), 0x60000050, _i(0x40, 10, 0, 3),
         _i(0x20, 4, 0, 1), _i(0x20, 5, 4), RET]
# Save argument 1 at frame +128 and select result slot 1, at frame +152.
CALL = [ALLOC, PARAM, _i(0x31, 4, 31, 128), _i(0x20, 10, 31, 128),
        _i(0x20, 11, 0, 1), _i(0x20, 12, 31, 144), _i(0x20, 13, 0, 2),
        0x46080003, _i(0x30, 5, 31, 152), RET, RET]
# Exercise key packing and unpacking with a pointer index. Its application
# schema is outside the symbolic activation model.
KEY = [ALLOC, PARAM, _i(0x31, 4, 31), _i(0x34, 10, 0), _i(0x20, 11, 31),
       _i(0x20, 12, 0, 1), 0x60010035, _i(0x20, 11, 10), _i(0x34, 10, 0),
       0x60000056, 0x60000050, _i(0x20, 11, 10), _i(0x34, 10, 0),
       0x60010036, _i(0x30, 7, 10, 8), RET]
PRELUDE = """import SoraSwap.CodeC10Walk
open SoraSwap
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
"""


def _change(words, pc, replacement):
    return words[:pc] + [replacement] + words[pc+1:]


def _proof(words, tree, ok, marks="[]", pointers=()):
    raw = _file("test.activation", words, pointers=pointers)
    return (f"example : CodeC10Values.check {raw} {marks} 1 {tree} = "
            f"{str(ok).lower()} := by decide +kernel")


def _check(*lines):
    check_bundle(PRELUDE + "\n".join(lines), ROOT / "formal")


class ActivationTest(unittest.TestCase):
    def test_current_image_and_literal_kinds(self):
        code = pack("<III", ALLOC, _i(0x35, 7, 0), RET)
        raw = _header(literal=pack("<Q", 1 << 40)) + code
        words, scalars = values.image(raw)
        self.assertEqual(scalars, {0: 1 << 40})
        act = values.Activation(0, (), {2: (7,)})
        self.assertEqual(values.infer(words, scalars, act, {})[2],
                         [(("reg", 7), ("num", 1 << 40))])
        _, pointers = values.image(_header(kind=0, literal=_pointer()) + code)
        self.assertEqual(pointers, {0: None})
        with self.assertRaisesRegex(ValueError, "no symbolic value"):
            values.infer(words, pointers, act, {})
        with self.assertRaisesRegex(ValueError, "no symbolic value"):
            values.infer(_change(words, 1, _i(0x34, 7, 0)), scalars, act, {})
        with self.assertRaises(ValueError):
            values.image(raw[:7] + b"\0" + raw[7:])
        with self.assertRaisesRegex(ValueError, "ADDI"):
            values.infer(_change(words, 0, 0x201f1fc0), scalars, act, {})
        with self.assertRaisesRegex(ValueError, "invalid C10"):
            values.infer(_change(words, 2, 0x48000100), scalars, act, {})

    def test_catalog_and_modes(self):
        jobs = [act for group in values.ACTIVATIONS.values() for act in group]
        self.assertEqual(len(jobs), 13)
        self.assertEqual(Counter(miss for a in jobs for miss, _ in values.modes(a)),
                         {False: 20, True: 13})
        goals = [g for a in jobs for g in a.goals.values() if g != ("out",)]
        self.assertEqual((len(goals), sum(map(len, goals))), (21, 48))
        self.assertEqual([pc for a in jobs for pc, g in a.goals.items() if g == ("out",)],
                         [740, 3938])
        with self.assertRaisesRegex(ValueError, "missing reviewed state read"):
            values.infer(GUARD, {}, values.Activation(0, (3,), {5: (4,)}), {})

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_current_certificates(self):
        base = Path(os.environ["SORASWAP_C10_ARTIFACTS"])
        files = {name: {"artifact_hex": (base / Path(*name.split(".")).with_suffix(".to")).read_bytes().hex()}
                 for name in values.ACTIVATIONS}
        # Inspect each generated tree before it is serialized. The full
        # image proofs are checked by the combined verification target.
        observed = {}
        infer = values.infer

        def capture(words, literals, act, marks, *, rejected=False):
            rows = infer(words, literals, act, marks, rejected=rejected)
            if rejected:
                self.assertTrue(act.goals.keys().isdisjoint(rows))
                return rows
            for pc, goals in act.goals.items():
                facts = dict(rows[pc])
                observed[pc, tuple(marks.values())] = tuple(
                    facts[values.required(facts, goal)[-1]] for goal in goals)
            return rows

        with patch.object(values, "infer", capture):
            source, names = values.certificates(Images(files, {}))
        self.assertEqual(len(observed), 31)
        for pc in [291, 315, 353, 391, 934, 972, 1010, 1044]:
            self.assertEqual(observed[pc, ()][0], ("authority",))
        self.assertEqual(observed[740, (False,)], (("param", 0),))
        self.assertEqual(observed[3938, (False,)], (("value", 23, ("lit", 34)),))
        self.assertEqual(observed[740, (True,)],
                         (("value", 1, ("path", 24, ("encode", 1, ("param", 0)))),))
        self.assertEqual(observed[3938, (True,)],
                         (("value", 23, ("path", 45, ("encode", 1, ("param", 0)))),))
        self.assertEqual(names[-2:], ("earlierValues", "reachableValues"))
        self.assertIn("CodeC10Track.All compiled", source)
        self.assertIn("CodeC10Walk.All compiled", source)


class ActivationKernelTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Walk")

    def test_join_and_walk(self):
        act = values.Activation(0, (), {5: (4,)})
        rows = values.infer(JOIN, {}, act, {})
        self.assertEqual(rows[5], [(("reg", 4), ("param", 1))])
        changed = _change(JOIN, 4, _i(0x30, 4, 10))
        with self.assertRaisesRegex(ValueError, "no symbolic value"):
            values.infer(changed, {}, act, {})
        path = values.witness(JOIN, {}, 1, {}, 5)
        _check(values.tree("joined", rows), values.tree("oneArm", {i: r for i, r in rows.items() if i != 4}),
               _proof(JOIN, "joined", True), _proof(JOIN, "oneArm", False),
               _proof(changed, "joined", False), _proof(_change(JOIN, 2, _i(0x30, 4, 10)), "joined", False),
               f'def file : CodeC10Image.File := {_file("test.activation", JOIN)}',
               f'example : CodeC10Walk.walk file [] 5 1 CodeC10Values.initial {path} = true := by decide +kernel',
               'example : CodeC10Walk.walk file [] 5 1 CodeC10Values.initial [5] = false := by decide +kernel',
               'def goal (p : Nat) : CodeRecipes.Goal := ⟨5,[("amount",.reg 4,.param p)]⟩',
               'example : CodeC10Track.claim joined false (goal 1) = true := by decide +kernel',
               'example : CodeC10Track.claim joined false (goal 0) = false := by decide +kernel')

    def test_mandatory_read(self):
        act = values.Activation(0, (2,), {5: (4,)})
        good = values.infer(GUARD, {}, act, {2: True})
        miss = values.infer(GUARD, {}, act, {2: False}, rejected=True)
        self.assertNotIn(5, miss)
        inverted = _change(GUARD, 3, _i(0x41, 10, 0, 3))
        with self.assertRaisesRegex(ValueError, "mandatory read failure"):
            values.infer(inverted, {}, act, {2: False}, rejected=True)
        _check(values.tree("present", good), values.tree("absent", miss),
               _proof(GUARD, "present", True, "[(2,true)]"),
               _proof(GUARD, "absent", True, "[(2,false)]"),
               _proof(GUARD, "absent", False, "[(2,true)]"),
               _proof(GUARD, "absent", False),
               _proof(inverted, "absent", False, "[(2,false)]"))

    def test_signed_offsets_and_private_call(self):
        act = values.Activation(0, (), {9: (5,)})
        rows = values.infer(CALL, {}, act, {})
        self.assertEqual(rows[9], [(("reg", 5), ("result", 10, 2, 1, ("pair", ("param", 1), ("num", 0))))])
        long = _change(CALL, 7, 0x4b000003)
        self.assertEqual(values.infer(long, {}, act, {}), rows)
        nested = _change(CALL, 7, 0x600000a9)
        with self.assertRaisesRegex(ValueError, "output buffer"):
            values.infer(nested, {}, act, {})
        negative = [ALLOC, PARAM, _i(0x20, 7, 31, 176), _i(0x31, 4, 7, -40),
                    _i(0x30, 5, 31, 136), RET]
        saved = values.infer(negative, {}, values.Activation(0, (), {5: (5,)}), {})
        self.assertEqual(saved[5], [(("reg", 5), ("param", 1))])
        _check(values.tree("privateResult", rows), values.tree("saved", saved),
               _proof(CALL, "privateResult", True), _proof(long, "privateResult", True),
               _proof(nested, "privateResult", False),
               _proof(negative, "saved", True),
               _proof(_change(negative, 3, _i(0x31, 4, 7, 40)), "saved", False),
               *[_proof(_change(CALL, i, w), "privateResult", False) for i, w in [
                   (1, _i(0x30, 4, 10)), (2, _i(0x31, 31, 4, 128)), (2, _i(0x31, 4, 31, 129)),
                   (4, _i(0x20, 11, 0, 0)), (6, _i(0x20, 13, 0, 1)), (7, 0x46080002),
                   (8, _i(0x30, 5, 31, 144))]])

    def test_key_and_unpack(self):
        act = values.Activation(0, (10,), {15: (7,)})
        rows = values.infer(KEY, {0: None}, act, {10: True})
        self.assertEqual(rows[15], [(("reg", 7), ("value", 0, ("path", 0, ("encode", 0, ("param", 1)))))])
        pointers = (_pointer(),)
        _check(values.tree("indexed", rows), _proof(KEY, "indexed", True, "[(10,true)]", pointers),
               _proof(KEY, "indexed", False, "[(10,true)]"),
               *[_proof(_change(KEY, i, w), "indexed", False, "[(10,true)]", pointers)
                 for i, w in [(6, 0x62010035), (13, 0x62010036), (14, _i(0x30, 7, 10, 0))]])


if __name__ == "__main__":
    unittest.main()
