# SPDX-License-Identifier: Apache-2.0
"""Check C10 nested destinations, single-entry setups and import witnesses."""
import os
from pathlib import Path
from struct import pack
from types import SimpleNamespace
from unittest.mock import patch
import unittest

from lean_test_support import build_lean_modules
from test_c10_header import _body, _fields, _header, _row
from test_code_binding import _pointer, _frame, BINDING
import check_asset_access as access
import check_c10 as flow
import check_c10_targets as targets
from verify_contract_proofs import Images, ROOT, Snapshot

POOL, ROUTER = "dlmm.dlmm_pool", "dlmm.dlmm_router"
RET = 0x48004000
WORDS = (0x20000000, 0x34580000, 0x20610000, 0x35680001, 0x2077c050, 0x35780002, 0x600000a9, RET)


def sample(ordinal=0, *, wrong_hash=False, words=WORDS, schema=BINDING):
    child = _header(_body(_fields(_row(b"execution_account", 0), _row(b"other", 4)))) + pack("<II", RET, RET)
    digest = targets.artifact_hash(child) ^ int(wrong_hash)
    payload = b"\x20" + digest.to_bytes(32, "little") + b"\x04" + pack("<I", ordinal)
    binding = _pointer(_frame(schema, payload))
    head = _header(_body(_fields(_row(b"main", 0)), count=1)).split(b"LTLB")[0]
    pad = (-len(head) - len(binding)) % 4
    scalar = (1 << 56) + 40 + len(binding)
    directory = b"LTLB" + pack("<IIIQQQ", 3, pad, len(binding) + 16, 40, scalar, scalar + 8)
    parent = head + directory + binding + pack("<QQ", 0, 1) + bytes(pad) + pack(f"<{len(words)}I", *words)
    images = Images({k: {"artifact_hex": v.hex()} for k, v in ((POOL, child), (ROUTER, parent))},
                    {POOL: [], ROUTER: [POOL]})
    nodes = {POOL + "." + m: access.Function("view", "anyone", [], []) for m in ("execution_account", "other")}
    nodes[ROUTER + ".main"] = access.Function("view", "anyone", [], [POOL + ".execution_account"])
    return images, nodes


def projection(**changes):
    images, nodes = sample(**changes)
    snap = SimpleNamespace(origins=lambda: {op: [] for op in ("transfer", "burn", "mint", "register")})
    source, _ = flow.instruction_projection(images, snap, nodes, sorted(nodes))
    with patch.object(targets, "DELEGATIONS", {ROUTER: targets.DELEGATIONS[ROUTER]}):
        return targets.extend(source, images, nodes)[0]


class C10TargetsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Chain", "SoraSwap.CodeC10Registry")

    def test_verified_bundle(self):
        source = projection()
        self.assertIn("theorem nestedTargets", source)
        self.assertIn("`linkedDispatch", source)
        self.assertIn("`linkedChain", source)
        access.check_bundle(source, ROOT / "formal")

    def test_registry_inventory(self):
        images, _ = sample()
        with self.assertRaisesRegex(ValueError, "inventory"):
            targets.registry(images, {len(images.files)})
        images.files[ROUTER] = images.files[POOL]
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            targets.registry(images, {0})

    def test_registry_substitution(self):
        source = projection()
        marker = "def registryCodes : List Nat := ["
        header, rest = source.split(marker)
        fields, tail = rest.split("]", 1)
        child, parent = fields.split(",")
        self.assertIn("theorem digest1 :", header)
        self.assertIn("`registryCheck", tail)
        for change in (parent + "," + child, child, child + ",0"):
            with self.subTest(change=change), self.assertRaisesRegex(
                    ValueError, "Lean asset access check failed"):
                access.check_bundle(header + marker + change + "]" + tail, ROOT / "formal")

    def test_generator_rejects(self):
        for edits, why in ((dict(ordinal=2), "directory"), (dict(wrong_hash=True), "child artifact"),
                           (dict(words=WORDS[:1] + (0x34500000,) + WORDS[2:]), "setup"),
                           (dict(words=WORDS[:2] + (0x20590000,) + WORDS[3:]), "setup")):
            images, nodes = sample(**edits)
            with self.subTest(edits=edits), self.assertRaisesRegex(ValueError, why):
                targets.parent(images, nodes, ROUTER)

    def test_recomputed_bad_binding_or_path(self):
        # All outer frame checksums and all ordinary effect labels remain valid.
        # The last branch lands after the load of r11.
        for edits in (dict(ordinal=1), dict(schema=bytes(16)), dict(words=(0x40000002, *WORDS[1:]))):
            src = projection(**edits)
            with self.subTest(edits=edits), self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                access.check_bundle(src, ROOT / "formal")

    def test_witness_substitution(self):
        src = projection()
        marker = '⟨⟨6,1,"dlmm.dlmm_pool.execution_account"⟩,0,4,1,80,2,0,"execution_account",0⟩'
        self.assertIn(marker, src)
        for changed in ("", marker.replace("⟨6,", "⟨5,"), marker.replace(",0,4,1,", ",1,4,1,"),
                        marker.replace(",80,2,", ",88,2,"), marker.replace('account",0', 'account",4')):
            with self.subTest(change=changed), self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                access.check_bundle(src.replace(marker, changed), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "no selected C10 artifacts")
    def test_compiled_targets(self):
        folder = Path(os.environ["SORASWAP_C10_ARTIFACTS"]).resolve()
        snapshot = Snapshot.read(ROOT)
        images = flow.read_build(snapshot, folder.parents[1])
        nodes = access.graph(snapshot)
        parents = {key: targets.parent(images, nodes, key) for key in targets.DELEGATIONS}
        self.assertEqual((sum(p.sites for p in parents.values()), sum(p.pairs for p in parents.values()),
                          sum(p.methods for p in parents.values()), len({p.child for p in parents.values()})),
                         (14, 22, 14, 3))
        # The focused proof uses the same raw files and root tables. The complete
        # proof also validates the surrounding control-flow certificates.
        lines = ["import SoraSwap.CodeC10Targets", flow.PRELUDE, *access.bundle_declarations(nodes, snapshot.origins())]
        for i, (owner, file) in enumerate(images.files.items()):
            source = flow.image(i, owner, bytes.fromhex(file["artifact_hex"])).source
            lines.append(source.split(f"def routes{i} :", 1)[0])
        proof, names = targets.evidence(images, parents)
        access.check_bundle("\n".join([*lines, proof, access.theorem_audit(names)]), ROOT / "formal")
        snapshot.verify_current(ROOT)
        self.assertEqual(images, flow.read_build(snapshot, folder.parents[1]))


if __name__ == "__main__":
    unittest.main()
