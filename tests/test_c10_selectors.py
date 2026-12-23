# SPDX-License-Identifier: Apache-2.0
"""C10 selector extraction and kernel-checked source and authorization matching."""
import json
import os
from pathlib import Path
from struct import pack
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules
from test_c10_header import _fields, _header
import c10_header
import check_asset_access as access
import check_c10 as flow
import check_c10_selectors as sel
from verify_contract_proofs import Images, ROOT, Snapshot

OWNER = "sample.exchange"
SOURCE = """seiyaku Exchange {
    permission AssetOps;
    permission Admin;
    view fn quote() authorize(anyone) {}
    kotoage fn move() authorize(AssetOps) { ledger::asset::transfer(); }
    kotoage fn poke() authorize(anyone) {}
    hajimari() {}
}"""
PUBLIC = b"\0" * 4
LIFECYCLE = pack("<I", 2)


def named(name):
    return pack("<I", 1) + _fields(_fields(name))


def vector(*rows):
    return pack("<Q", len(rows)) + _fields(*rows)


def row(name, pc, kind, auth):
    k = pack("<I", kind) if isinstance(kind, int) else kind
    return _fields(_fields(name), k, *[b"X"] * 4, auth, *[b"Y"] * 5, pack("<Q", pc))


def sample(*, kind=0, permission=named(b"AssetOps"), scope=bytes(4), method=b"move",
           init=LIFECYCLE, source=SOURCE, drop=False, owner=OWNER):
    declarations = vector(_fields(_fields(b"Admin"), bytes(4)), _fields(_fields(b"AssetOps"), scope))
    methods = [row(b"quote", 0, 1, PUBLIC), row(method, 4, kind, permission),
               row(b"poke", 12, 0, PUBLIC), row(b"hajimari", 16, 2, init)]
    body = _fields(_fields(b"Exchange"), b"B", c10_header.ABI, bytes(8), b"X", declarations,
                   b"Y", b"Z", vector(*(methods[:-1] if drop else methods)), *[b"Y"] * 5)
    ret = 0x48004000
    raw = _header(body) + pack("<5I", ret, 0x6000002C, ret, ret, ret)
    path = f"artifacts/compiled/{owner.replace('.', '/')}.to"
    images = Images({owner: {"path": path, "artifact_hex": raw.hex()}}, {owner: []})
    nodes = access.extract(owner, source, {"move": ["transfer()"]})
    origins = {"burn": [], "mint": [], "register": [], "transfer": [owner + ".move"]}
    manifest = f'[[contracts]]\nname="{owner}"\nsource="local.ko"\nartifact="{path}"'
    snap = SimpleNamespace(manifest=manifest.encode(), sources={ROOT / "local.ko": source.encode()},
                           origins=lambda: origins)
    return images, snap, nodes


def entry(name, kind, auth, value=None):
    return {"name": name, "kind": {"kind": kind, "value": None},
            "authorization": {"kind": auth, "value": value}}


def sidecar(raw):
    entries = [entry("quote", "View", "Anyone"), entry("move", "Kotoage", "Permission", "AssetOps"),
               entry("poke", "Kotoage", "Anyone"), entry("hajimari", "Hajimari", "RuntimeLifecycle")]
    permissions = [{"name": n, "scope": {"kind": "Instance", "value": None}}
                   for n in ("Admin", "AssetOps")]
    return {"seiyaku_name": "Exchange", "code_hash": sel._hash(sel.artifact_hash(raw).to_bytes(32, "little")),
            "abi_hash": sel._hash(c10_header.ABI), "features_bitmap": raw[6],
            "permissions": permissions, "entrypoints": entries}


def projection():
    images, snap, nodes = sample()
    source, _ = flow.projection(images, snap, nodes, sorted(nodes))
    return sel.extend(source, images, snap, nodes)[0]


class C10SelectorsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Trace", "SoraSwap.CodeC10Selectors")

    def test_named_resolution(self):
        proof = projection()
        self.assertIn("theorem selectorCheck", proof)
        self.assertIn("`selectorCheck", proof)
        access.check_bundle(proof + """
open SoraSwap.CodeC10Selectors
example : resolve selectors "sample.exchange" "quote" false = none ∧
    resolve selectors "sample.exchange" "quote" true = some .anyone ∧
    resolve selectors "sample.exchange" "move" false = some (.permission "AssetOps") ∧
    resolve selectors "sample.exchange" "poke" false = some .anyone ∧
    resolve selectors "sample.exchange" "hajimari" false = none ∧
    resolve selectors "sample.exchange" "hajimari" true = none ∧
    deployed selectors "sample.exchange" "hajimari" = some .runtimeLifecycle ∧
    deployed selectors "sample.exchange" "quote" = none ∧
    resolve selectors "sample.exchange" "Move" true = none ∧
    resolve selectors "other.exchange" "move" false = none := by decide +kernel

theorem namedScope :
    ∃ x ∈ compiled, InstanceScope (SoraSwap.CodeC10Image.header x.file) "AssetOps" := by
  let r : Row := ⟨"sample.exchange","move",4,.kotoage,.permission "AssetOps"⟩
  have hit : lookup selectors "sample.exchange" "move" = some r := by decide +kernel
  obtain ⟨_,_,x,mem,_,_,_,_,linked⟩ := selectorCheck.forLookup hit
  exact ⟨x,mem,linked.instanceBytes (by rfl)⟩
""" + access.theorem_audit(("namedScope",)), ROOT / "formal")

    def test_changed_descriptors(self):
        for changes in (dict(kind=1), dict(kind=4), dict(kind=bytes(1)), dict(method=b"MOVE"),
                        dict(init=PUBLIC), dict(permission=LIFECYCLE), dict(permission=PUBLIC),
                        dict(permission=named(b"Admin")), dict(permission=named(b"Oracle")),
                        dict(permission=PUBLIC + b"X"), dict(permission=b"X"), dict(drop=True),
                        dict(scope=pack("<I", 1)), dict(scope=bytes(3)),
                        dict(source=SOURCE.replace("Exchange", "Altered")),
                        dict(source=SOURCE.replace("permission Admin;", "")),
                        dict(source=SOURCE.replace("Admin;", "Admin; permission Admin;"))):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                sel.extract(*sample(**changes))

    def test_kernel_rechecks_descriptor_bytes_and_witnesses(self):
        lines = [projection(), "open SoraSwap.CodeC10Selectors"]
        malformed = [dict(kind=4), dict(kind=b"\0"), dict(permission=b"X"),
                     dict(permission=PUBLIC + b"X"), dict(scope=pack("<I", 1))]
        different = [dict(permission=named(b"Admin")), dict(method=b"moved")]
        for changes in malformed + different:
            images, _, _ = sample(**changes)
            raw = bytes.fromhex(images.files[OWNER]["artifact_hex"])
            # Outer lengths, checksum and literal layout remain valid in each mutation.
            head, _, _ = c10_header.parse(raw)
            relation = "= none" if changes in malformed else "≠ selectorTables[0]?"
            lines.append(f'example : decode "{OWNER}" {head} {relation} := by decide +kernel')
        lines.append("""
example : agrees selectors bundle [3, 1, 2, 0] = true ∧
    agrees selectors bundle [3, 2, 1, 0] = false := by decide +kernel
example : agrees (selectors.map (fun r => if r.selector == "move" then
      {r with authorization := .permission "Admin"} else r)) bundle [3, 1, 2, 0] = false :=
  by decide +kernel
""")
        access.check_bundle("\n".join(lines), ROOT / "formal")

    def test_kernel_rejects_changed_pc_at_the_same_selector(self):
        proof = projection()
        marker = '"move",4,.kotoage'
        self.assertIn(marker, proof)
        with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
            access.check_bundle(proof.replace(marker, '"move",8,.kotoage'), ROOT / "formal")

    def test_manifest_identity_and_explicit_authorization(self):
        images, _, _ = sample()
        raw = bytes.fromhex(images.files[OWNER]["artifact_hex"])
        doc = sidecar(raw)
        entries, permissions = doc["entrypoints"], doc["permissions"]
        valid = json.dumps(doc).encode()
        sel.check_manifest(OWNER, raw, valid)
        invalid = [dict(code_hash=doc["abi_hash"]), dict(seiyaku_name="Altered"),
                   dict(features_bitmap=1), dict(features_bitmap=False), dict(features_bitmap=None),
                   dict(permissions=permissions[::-1]), dict(entrypoints=entries[:-1]),
                   dict(entrypoints=entries[::-1])]
        for edited in ({"name": "quote", "kind": entries[0]["kind"]}, dict(entries[0], authorization=None),
                       entry("quote", "View", "Permission", "Admin"), entry("quote", "Kotoage", "Anyone")):
            invalid.append(dict(entrypoints=[edited, *entries[1:]]))
        for change in invalid:
            with self.subTest(change=change), self.assertRaises(ValueError):
                sel.check_manifest(OWNER, raw, json.dumps(doc | change).encode())
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            sel.check_manifest(OWNER, raw, b'{"permissions":[],' + valid[1:])

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires a retained C10 build")
    def test_local_method_inventory(self):
        root = Path(os.environ["SORASWAP_C10_ARTIFACTS"]).resolve().parents[1]
        snap = Snapshot.read(ROOT)
        images = flow.read_build(snap, root)
        tables = sel.extract(images, snap, access.graph(snap))
        self.assertEqual(len(sel.manifests(images, snap, root)), 20)
        rows = [r for table in tables for r in table.rows]
        self.assertEqual(len(rows), 370)
        self.assertEqual(sum(r.kind == "view" for r in rows), 161)
        self.assertEqual(sum(r.role == "initializer" for r in rows), 16)
        self.assertEqual(sum(r.role == "anyone" and r.kind == "kotoage" for r in rows), 2)


class C10SelectorReplayTest(unittest.TestCase):
    """Run the real selector projection and both disk reads around a simulated kernel."""

    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory())).resolve()
        self.images, self.snap, self.nodes = sample(owner=flow.EPOCH)
        # The full driver requires both specialized owners before it
        # reaches selector replay. Give each a separate source and sidecar.
        pool, snap, nodes = sample(owner=flow.POOL)
        self.images.files.update(pool.files)
        self.images.dependencies.update(pool.dependencies)
        self.nodes.update(nodes)
        self.snap.manifest += b"\n" + snap.manifest.replace(b"local.ko", b"pool.ko")
        self.snap.sources[ROOT / "pool.ko"] = snap.sources[ROOT / "local.ko"]
        self.snap.origins()["transfer"].extend(snap.origins()["transfer"])
        child = pool.files[flow.POOL]
        self.pool_path = (self.root / child["path"]).with_suffix(".manifest.json")
        self.pool_path.parent.mkdir(parents=True)
        self.pool_path.write_bytes(json.dumps(sidecar(bytes.fromhex(child["artifact_hex"]))).encode())
        artifact = self.images.files[flow.EPOCH]
        self.path = (self.root / artifact["path"]).with_suffix(".manifest.json")
        self.path.parent.mkdir(parents=True)
        self.doc = sidecar(bytes.fromhex(artifact["artifact_hex"]))
        self.path.write_bytes(json.dumps(self.doc).encode())
        # The synthetic image exercises one named grant. Other contract
        # inventories and proofs need the full production bundle.
        self.enterContext(patch.object(flow.asset_bindings, "check"))
        self.enterContext(patch("check_code_sources.source_aliases"))
        self.enterContext(patch("check_c10_targets.extend", side_effect=lambda src, *_: (src, "")))
        self.enterContext(patch("check_c10_writes.extend", side_effect=lambda src, *_: (src, "")))
        self.enterContext(patch.object(flow, "activations", side_effect=lambda src, _: src))
        self.kernel = self.enterContext(patch.object(access, "check_bundle"))

    def verify(self):
        return flow.verify(self.images, self.snap, self.nodes, sorted(self.nodes), root=self.root)

    def change_grant(self):
        self.doc["entrypoints"][1]["authorization"]["value"] = "Admin"
        self.path.write_bytes(json.dumps(self.doc).encode())

    def test_verify_unchanged_sidecar(self):
        self.assertIn("8 C10 named selectors", self.verify())
        self.kernel.assert_called_once()
        source, project = self.kernel.call_args.args
        self.assertEqual(project, ROOT / "formal")
        self.assertIn("theorem selectorCheck", source)
        self.assertIn('"move",4,.kotoage,.permission "AssetOps"', source)

    def test_verify_rejects_initial_mismatch_before_kernel(self):
        self.change_grant()
        with self.assertRaisesRegex(ValueError, r"move: inconsistent C10 manifest selector"):
            self.verify()
        self.kernel.assert_not_called()

    def test_verify_revalidates_pool_after_kernel(self):
        self.kernel.side_effect = lambda *_: self.pool_path.write_bytes(b"{}")
        with self.assertRaises(ValueError):
            self.verify()
        self.kernel.assert_called_once()

    def test_verify_revalidates_grant_after_kernel(self):
        self.kernel.side_effect = lambda *_: self.change_grant()
        with self.assertRaisesRegex(ValueError, r"move: inconsistent C10 manifest selector"):
            self.verify()
        self.kernel.assert_called_once()

    def test_verify_rejects_even_equivalent_sidecar_rewritten_during_kernel(self):
        def reformat(*_):
            self.path.write_bytes(json.dumps(self.doc, indent=2).encode())

        self.kernel.side_effect = reformat
        with self.assertRaisesRegex(ValueError, "C10 selector manifests changed during replay"):
            self.verify()
        self.kernel.assert_called_once()
        self.assertEqual(json.loads(self.path.read_bytes()), self.doc)


if __name__ == "__main__":
    unittest.main()
