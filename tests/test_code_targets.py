# SPDX-License-Identifier: Apache-2.0
"""Exercise dispatch, binding and the child interface together, with no local build artifacts."""
from pathlib import Path
from struct import pack
from types import SimpleNamespace
from unittest.mock import patch
import unittest

from lean_test_support import build_lean_modules
from test_code_header import _header, _body, _fields
from test_code_signature import _method
from test_code_binding import _pointer, _frame, BINDING, PATH, SCHEMA, BLOB
from test_code_flow import POOL, ROUTER, CALL, RET

import check_code_targets as targets
import check_code_flow as flow
from check_asset_access import Function, check_bundle
from verify_contract_proofs import Images

ROOT = Path(__file__).resolve().parents[1]
# Load the receiver from a state key, then pass an empty argument vector
# and a one-word return slot. There is one ordinary instruction before setup.
WORDS = (0x20100100, 0x340A0000, 0x60000050, 0x200B0A00, 0x340A0001,
         0x62010036, 0x30080A08, 0x20060000, 0x200A0800, 0x340B0002,
         0x200C0600, 0x350D0003, 0x200E1F50, 0x350F0004, CALL, RET)


def sample(ordinal=0, *, wrong_hash=False, words=WORDS, methods=("execution_account", "other"),
           args=(), child_code=(RET, RET, RET)):
    last = 4 * (len(child_code) - 1)
    child = _header(_body(_fields(_method(methods[0], args, kind=0, pc=0),
                                  _method(methods[1], args, kind=0, pc=last)), count=2))
    child += pack(f"<{len(child_code)}I", *child_code)
    digest = targets.artifact_hash(child) ^ int(wrong_hash)
    payload = b"\x20" + digest.to_bytes(32, "little") + b"\x04" + pack("<I", ordinal)
    literals = [_pointer(_frame(PATH, b"\x0cPoolContract")), _pointer(_frame(SCHEMA, BLOB, 0)),
                _pointer(_frame(BINDING, payload)), pack("<Q", len(args)), pack("<Q", 1)]
    head = _header(_body(_fields(_method("main", (), kind=0, pc=0)), count=1)).split(b"LTLB")[0]
    first = 16 + 8 * len(literals)
    data = b"".join(literals)
    pad = (49 - len(head) - first - len(data)) % 4
    parent = head + b"LTLB" + pack("<III", len(literals), pad, len(data))
    for i in range(len(literals)):
        parent += pack("<Q", (int(i >= 3) << 56) + first + sum(map(len, literals[:i])))
    parent += data + bytes(pad) + pack(f"<{len(words)}I", *words)
    images = Images({k: {"artifact_hex": raw.hex()} for k, raw in ((ROUTER, parent), (POOL, child))},
                    {POOL: [], ROUTER: [POOL]})
    nodes = {POOL + "." + name: Function("kotoage", "assetOps", [], []) for name in methods}
    nodes[ROUTER + ".main"] = Function("kotoage", "assetOps", [], [POOL + "." + methods[0]])
    return images, nodes


def _flow(images, nodes):
    origins = {"burn": [], "mint": [], "register": [],
               "transfer": []}
    snap = SimpleNamespace(origins=lambda: origins)
    return flow.projection(images, snap, nodes, sorted(nodes))[0]


def projection(*args, **kwargs):
    images, nodes = sample(*args, **kwargs)
    with patch.object(targets, "DELEGATIONS", {ROUTER: targets.DELEGATIONS[ROUTER]}):
        return targets.extend(_flow(images, nodes), images, nodes)[0]


class CodeTargetsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodePrincipal", "SoraSwap.CodeDigest")

    def test_word_sources_and_opening_table(self):
        # Isolate the symbolic word check from the separate layout and
        # operand tests. The two swaps may send exactly r24 then r9.
        lines = ["import SoraSwap.CodeDisclosure", "open SoraSwap CodeTables"]
        for words, expected in [
            ((0x31041800, 0x31040908), "true"),
            ((0x31040900, 0x31041808), "false"),
            ((0x31041700, 0x31040908), "false"),
            ((0x31041800, 0x31040908, 0x31040710), "false"),
        ]:
            raw = pack(f"<{len(words)}I", *words)
            lines.append(
                f'example : CodeDisclosure.check ⟨"{ROUTER}",{len(raw)},0x{raw[::-1].hex()},0⟩ '
                f'"PoolContract" "{POOL}.swap_exact_in_base" {len(words)} {len(words)} '
                f'= {expected} := by decide +kernel')
        lines.extend([
            "def after := replay (fun (_ _ : Nat) => 7) [⟨3,0,99⟩,⟨3,8,31⟩,⟨3,0,41⟩]",
            "example : [after 3 0, after 3 8, after 3 16, after 4 0] = [41,31,7,7] := by decide +kernel",
        ])
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_physical_scan_and_setup_boundary(self):
        lines = ["import SoraSwap.CodePhysical", "open SoraSwap"]
        # The halt is the first word. Include unreachable nested calls in
        # both host encodings, and a call just beyond the file's end.
        raw = pack("<5I", 0x49000000, 0x620000A9, 0x60AABB2C, CALL, 0x60000023)
        lines.append(
            f"example : CodePhysical.collect ⟨4,0x{raw[::-1].hex()}⟩ 3 0 = "
            "[(1,169),(2,44),(3,169)] := by decide +kernel")
        for words, expected in [
            (WORDS[1:14], "true"),
            (WORDS[:14], "false"),
            ((*WORDS[1:6], 0x60000050, *WORDS[6:14]), "false"),
            ((*WORDS[1:6], 0x62010036, *WORDS[6:14]), "false"),
        ]:
            raw = pack(f"<{len(words)}I", *words)
            lines.append(
                f'example : decide (CodeDisclosure.Opening ⟨"{ROUTER}",{len(raw)},0x{raw[::-1].hex()},0⟩ '
                f'{len(words)} {len(words)} ⟨0,1,2,0,80,1⟩) = {expected} := by decide +kernel')
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_joint_proof(self):
        src = projection()
        self.assertIn("CodeExecution.verified instructionTrace callTargets", src)
        self.assertIn("CodePhysical.verified callsVerified allOperations", src)
        check_bundle(src, ROOT / "formal")

    def test_generation_rejects(self):
        for bad, reason in [({"ordinal": 2}, "directory"), ({"wrong_hash": True}, "child artifact"),
                            ({"words": (CALL, RET)}, "cannot reconstruct")]:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, reason):
                projection(**bad)

    def test_declared_import_is_insufficient(self):
        # The first fixture points to another real method in the same file.
        # The second retains the call and path, but can skip the key load.
        for args in [{"ordinal": 1}, {"words": (0x40000102, *WORDS[1:])}]:
            with self.subTest(change=args):
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    check_bundle(projection(**args), ROOT / "formal")

    def test_transfer_in_child(self):
        # Keep the child digest, ordinals, source plans and host inventory
        # consistent even for the two malformed publication sequences.
        transfer = [0x600000E0, 0x200F0A00, 0x200A0B00, 0x600000E0,
                    0x200B0A00, 0x200A0C00, 0x600000E0, 0x200C0A00,
                    0x200A0D00, 0x600000E0, 0x200D0A00, 0x200A0E00,
                    0x600000E0, 0x200E0A00, 0x200A0F00]
        parent = (*WORDS[:7], 0x200A0010, 0x600000F0, 0x20060A00,
                  0x31061800, 0x31060908, *WORDS[8:])
        methods = ("swap_exact_in_base", "swap_exact_in_quote")
        name = POOL + "." + methods[0]
        for change in ("none", "skip first word", "wrong register"):
            with self.subTest(change=change):
                code = [0x20100100, *transfer, 0x6000002C, RET, RET]
                if change == "skip first word":
                    code[0] = 0x40000102
                if change == "wrong register":
                    code[3] = 0x200A0C00
                images, nodes = sample(words=parent, methods=methods, child_code=code,
                                       args=(("amount", 2), ("minimum", 2)))
                nodes[name] = Function("kotoage", "assetOps", ["transfer"], [])
                origins = {"burn": [], "register": [], "mint": [], "transfer": sorted([name, ROUTER + ".main"])}
                snapshot = SimpleNamespace(origins=lambda: origins)
                with patch.object(targets, "DELEGATIONS", {ROUTER: targets.DELEGATIONS[ROUTER]}):
                    base, _ = flow.projection(images, snapshot, nodes, sorted(nodes))
                    source, summary = targets.extend(base, images, nodes)
                    if change == "none":
                        check_bundle(source, ROOT / "formal")
                        self.assertIn("every principal instruction", summary)
                    else:
                        with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                            check_bundle(source, ROOT / "formal")

    def test_same_signature_different_import(self):
        # Both allowed swaps take r24 then r9 and return one word. The
        # source plan names only the base swap. Change just the ordinal.
        words = (*WORDS[:7], 0x200A0010, 0x600000F0, 0x20060A00,
                 0x31061800, 0x31060908, *WORDS[8:])
        for ordinal, expected in [(0, "true"), (1, "false")]:
            with self.subTest(ordinal=ordinal):
                images, nodes = sample(ordinal, words=words, args=(("amount", 2), ("minimum", 2)),
                                       methods=("swap_exact_in_base", "swap_exact_in_quote"))
                p = targets.parent(images, nodes, ROUTER)
                checks = [
                    "import SoraSwap.CodeExecution", _flow(images, nodes), "open SoraSwap",
                    f"def g : CodeLink.Group := {p.group}",
                    f"def rows : List CodeRows.Row := {p.rows}",
                    f"example : CodePassage.check (CodeImage.text raw0) g.marks {p.depth} = true "
                    ":= by decide +kernel",
                    f"example : g.calls.all (CodeLink.accept raw0 raw1 bundle {p.digest:#x} g) = true "
                    ":= by decide +kernel",
                    f"example : CodeRows.check raw0 g bundle roots0 rows = {expected} := by decide +kernel",
                ]
                check_bundle("\n".join(checks), ROOT / "formal")

    def test_register_and_path_controls(self):
        # The following changes leave the generic local effect inventory intact.
        checks = ["import SoraSwap.CodeExecution", "open SoraSwap", "set_option Elab.async false"]
        for i, (at, word) in enumerate([(3, 0x200B0900), (6, 0x30080A10), (9, 0x340B0000),
                                        (11, 0x350D0004), (12, 0x200E1F51), (13, 0x350F0003)]):
            raw = bytes.fromhex(sample(words=(*WORDS[:at], word, *WORDS[at+1:]))[0].files[ROUTER]["artifact_hex"])
            offset = len(raw) - 4 * len(WORDS)
            checks += [
                f'def f{i} : CodeImage.File := ⟨"{ROUTER}",{len(raw)},0x{raw[::-1].hex()},{offset}⟩',
                f"example : CodeOperands.check f{i} 14 13 ⟨0,1,2,0,80,1⟩ = false := by decide +kernel",
            ]
        checks.extend([
            "example : CodePassage.enters ⟨32,0,[]⟩ 0 1 (.call 1) = false := by decide +kernel",
            "example : CodePassage.enters ⟨32,0,[]⟩ 0 1 .next = true := by decide +kernel",
            "example : CodeRows.walk ⟨2,0x4900000020010203⟩ 0 0 [1] = false := by decide +kernel",
            "example : CodeRows.walk ⟨2,0x4900000020010203⟩ 1 0 [1] = true := by decide +kernel",
        ])
        check_bundle("\n".join(checks), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
