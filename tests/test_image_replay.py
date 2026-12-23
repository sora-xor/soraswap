# SPDX-License-Identifier: Apache-2.0
"""Exercise both sides of the generated, offline image proofs."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_test_support import build_lean_modules
import check_image_evidence as replay
from test_c10_header import artifact as c10_artifact, _body as c10_body, _header as c10_header
from test_image_evidence import NETWORK, POOL, ROUTER, address, literal, reply
from verify_contract_proofs import Images

ABI = replay.c10_header.ABI.hex()
PREFIX = "49564d00010100000000000000000001"


class ImageReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.ImageHeader", "SoraSwap.ImageExpansion", "SoraSwap.ImageProtection",
                           "SoraSwap.ImagePrivate",
                           "SoraSwap.PathOutcomes", "SoraSwap.SiteRecovery",
                           "SoraSwap.PathPayments", "SoraSwap.AssetRoutes", "SoraSwap.AssetPathLive", "SoraSwap.AmountBindingCoverage")

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "synthetic.json"
        self.files = {}
        rows, replies = [], []
        deps = {POOL: [], ROUTER: [POOL]}
        for key, body in ((POOL, "000000a1"), (ROUTER, "0000ffb2")):
            code = c10_artifact(bytes.fromhex(body)).hex()
            self.files[key] = dict(path="artifacts/compiled/" + key.replace(".", "/") + ".to",
                                   artifact_hex=code)
            artifact = reply(bytes.fromhex(code))
            rows.append(dict(contract=key, contract_address=address(key.encode()),
                             **artifact["artifact_id"], abi_hash=literal(ABI.upper()),
                             imports={name: address(name.encode()) for name in deps[key]}))
            replies.append(artifact)
        self.images = Images(self.files, deps)
        # The order of replies is independent of the order of files.
        self.doc = dict(network_id=NETWORK, instances=rows, artifacts=replies[::-1])
        self.path.write_text(json.dumps(self.doc))
        self.obs = replay.Observation.read(self.path, self.images, NETWORK)

    def test_capture_checked_by_kernel(self):
        src = replay.preflight(self.images, self.obs)
        self.assertNotIn("namedImages", src)
        replay.access.check_bundle(src, ROOT / "formal")
        before, observation = src.split("def observation :")
        # Corrupt one side after Python has validated the fixture. Mutating
        # the ABI header on every side must also fail against the Lean profile.
        altered = [
            before + "def observation :" + observation.replace('000000a1"', '000000a2"', 1),
            before + "def observation :" + observation.replace(ABI, "cd" * 32, 1),
            before + "def observation :" + observation.replace("171,", "173,", 1),
            src.replace(ABI, "cd" * 32),
            src.replace(PREFIX, PREFIX[:12] + "01" + PREFIX[14:]),
            src.replace(PREFIX, PREFIX[:14] + "01" + PREFIX[16:]),
            src.replace(PREFIX, PREFIX[:-2] + "02"),
            src.replace(PREFIX, PREFIX[:14] + "00" + PREFIX[14:]),
            src.replace('"434e5452"', '"434e5453"'),
            src.replace('dlmm_pool.to", ""', 'dlmm_pool.to", "x"'),
            src.replace('("dlmm.dlmm_pool", "' + address(POOL.encode()) + '")',
                        '("dlmm.dlmm_pool", "' + address(ROUTER.encode()) + '")'),
        ]
        for index, changed in enumerate(altered):
            with self.subTest(index=index):
                self.assertNotEqual(src, changed)
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    replay.access.check_bundle(changed, ROOT / "formal")

    def test_inputs_and_drift(self):
        self.obs.verify_current()
        self.path.write_bytes(self.obs.raw + b"\n")
        with self.assertRaisesRegex(ValueError, "changed during replay"):
            self.obs.verify_current()
        with self.assertRaisesRegex(ValueError, "network_id mismatch"):
            replay.Observation.read(self.path, self.images, literal("CD" * 32))
        self.files[POOL]["artifact_hex"] = "ab"
        with self.assertRaisesRegex(ValueError, "incomplete"):
            replay.headers(self.images)

    def test_c10_header_projection(self):
        code = self.files[POOL]["artifact_hex"]
        self.assertEqual(Images.lean_hex(code), f'("{PREFIX}" ++ "{ABI}" ++ "434e5452" ++ "{code[104:]}")')
        for i in (0, 5, 6, 7, 14, 15, 16, 47, 48, 52, 87, 95, 97):
            corrupt = bytearray.fromhex(code)
            corrupt[i] ^= 1
            self.files[POOL]["artifact_hex"] = corrupt.hex()
            with self.subTest(offset=i), self.assertRaises(ValueError):
                replay.headers(self.images)
        for malformed in (code[:14] + "00" + code[14:], code[:104], code[:-1], code.upper()):
            self.files[POOL]["artifact_hex"] = malformed
            with self.subTest(header=malformed[:104]), self.assertRaises(ValueError):
                replay.headers(self.images)
        zk = c10_header(c10_body(mode=1), mode=1, cycles=10) + bytes(12)
        self.files[POOL]["artifact_hex"] = zk.hex()
        with self.assertRaisesRegex(ValueError, "ordinary C10"):
            replay.headers(self.images)

    def observe(self, images):
        # Offline bindings and replies only. No live chain is consulted.
        rows, replies = [], []
        for key, image in images.files.items():
            artifact = reply(bytes.fromhex(image["artifact_hex"]))
            replies.append(artifact)
            rows.append(dict(contract=key, contract_address=address(key.encode()),
                             **artifact["artifact_id"], abi_hash=literal(ABI.upper()),
                             imports={name: address(name.encode()) for name in images.dependencies[key]}))
        self.path.write_text(json.dumps(dict(network_id=NETWORK, instances=rows, artifacts=replies)))
        return replay.Observation.read(self.path, images, NETWORK)

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "no selected C10 artifacts")
    def test_compiled_headers(self):
        root = Path(os.environ["SORASWAP_C10_ARTIFACTS"])
        files, deps = {}, {}
        for row in tomllib.loads(replay.Snapshot.read(ROOT).manifest.decode())["contracts"]:
            path = root / Path(row["artifact"]).relative_to("artifacts/compiled")
            if path.is_file():
                files[row["name"]] = dict(path=row["artifact"], artifact_hex=path.read_bytes().hex())
                deps[row["name"]] = row.get("depends_on", [])
        self.assertTrue(files, f"no production images under {root}")
        self.assertEqual(len(files), len(list(root.rglob("*.to"))))
        images = Images(files, deps)
        replay.access.check_bundle(replay.preflight(images, self.observe(images)), ROOT / "formal")

    def test_full_journal_projection(self):
        # The graph and selector tables are the repository's current ones.
        # These short payloads and unit names exercise the join only. Real
        # comparison coverage requires the separate koto verifier.
        snapshot = replay.Snapshot.read(ROOT)
        nodes = replay.access.graph(snapshot)
        compared = [name for name, node in nodes.items() if node.kind != "private"]
        contracts = tomllib.loads(snapshot.manifest.decode())["contracts"]
        deps = {row["name"]: row.get("depends_on", []) for row in contracts}
        files, subjects = {}, {}
        for index, (key, targets) in enumerate(deps.items()):
            code = c10_artifact(index.to_bytes(4, "little")).hex()
            files[key] = dict(path="artifacts/compiled/" + key.replace(".", "/") + ".to",
                              artifact_hex=code)
            subjects[key] = dict(artifact_hex=code, imports=[files[t] for t in targets])
        images = Images(files, deps)
        observed = self.observe(images)
        src = replay.projection(images, subjects, snapshot, nodes, compared, observed)
        self.assertIn("SoraSwap.ImageProtection.observed protectedJournal captureChecked.evidence", src)
        self.assertIn("SoraSwap.ImageMethods.verified namedImages checked", src)
        self.assertIn("SoraSwap.ImageJournal.verified namedImages publicMethods pinnedPrediction", src)
        self.assertIn("SoraSwap.ImagePrivate.verified namedImages pinnedPrediction", src)
        self.assertIn("`privateJournal", src)
        self.assertIn("`observedJournal", src)
        replay.access.check_bundle(src, ROOT / "formal")
        native = replay.projection(images, subjects, snapshot, nodes, compared, observed, native=True)
        self.assertEqual(native.count("def bundle :"), 1)
        self.assertIn("nativeImageReplay observedJournal", native)
        self.assertIn("`observedNative", native)
        self.assertIn("import NativeBranchOrigin", native)
        self.assertIn("NativeBranchOrigin.verified nativeBranchReplay (nativeImages x accepted)", native)
        self.assertIn("NativeBranchOrigin.verified nativeBranchReplay observedNative", native)
        self.assertIn("`branchImages", native)
        self.assertIn("`observedBranches", native)
        self.assertIn("`nativeImages", native)
        self.assertIn("SoraSwap.NativeImageRelease.verified namedImages", native)
        self.assertIn("(nativeImages x accepted) nativeWalletStatement", native)
        self.assertIn("nativeStateCatalog (signedImages x accepted)", native)
        self.assertIn("SoraSwap.NativeImageWallet.verified auditedImages", native)
        self.assertIn("SoraSwap.NativeControlAudit.verified auditedImages walletImages", native)
        self.assertIn("SoraSwap.NativeStatementReader.verified controlledImages", native)
        self.assertIn("SoraSwap.NativeStatementIdle.verified readerImages", native)
        self.assertIn("import NativeStatementRecovery", native)
        self.assertIn("SoraSwap.NativeStatementRecovery.verified readerImages", native)
        self.assertIn("SoraSwap.NativeStatementRecovery.exampleChecked", native)
        self.assertIn("import NativePathPayment", native)
        self.assertIn("SoraSwap.NativePathPayment.verified countedPaths siteRecovery readerImages", native)
        generic = replay.projection(images, subjects, snapshot, nodes, compared, native=True)
        self.assertNotIn("def observation :", generic)
        self.assertTrue(generic.startswith(native.split("def observation :", 1)[0]))
        for proof in (src, generic, native):
            self.assertIn("SoraSwap.PathPayments.verified countedPaths validPrediction", proof)
            self.assertIn("`countedPaths", proof)
            self.assertIn("`countedPredictions", proof)
            self.assertIn("import SoraSwap.PathOutcomes", proof)
            self.assertIn("`batchOutcomes", proof)
            self.assertIn("import SoraSwap.SiteRecovery", proof)
            self.assertIn("SiteRecovery.verified bindingsChecked uniqueRules siteCensus", proof)
            self.assertIn("`siteCensus", proof)
            self.assertIn("`siteRecovery", proof)
        for name in ("nativeCountedPaths", "signedImages", "stateImages", "auditedImages", "walletImages",
                     "controlledImages", "readerImages", "paymentRows", "idleReader", "retryReader", "retryIdle"):
            self.assertNotIn(f"theorem {name} ", src)
            for proof in (generic, native):
                self.assertIn(f"theorem {name} ", proof)
                self.assertIn(f"`{name}", proof)
        for name in ("observedSigned", "observedState"):
            self.assertNotIn(name, generic)
            self.assertIn(f"theorem {name} ", native)
            self.assertIn(f"`{name}", native)
        for name in ("signedImages", "stateImages"):
            self.assertIn(f"{name} _ (SoraSwap.ImageEvidence.check_iff.mpr "
                          "captureChecked.evidence.accepted)", native)
        with self.assertRaisesRegex(ValueError, "public methods"):
            replay.projection(images, subjects, snapshot, nodes, compared[1:], observed)
        snapshot.verify_current(ROOT)

    def test_public_method_multiplicity_and_views(self):
        quote, swap, helper = POOL + ".quote", ROUTER + ".swap", ROUTER + ".helper"
        nodes = {name: replay.access.Function(kind, "anyone", [], [])
                 for name, kind in ((swap, "kotoage"), (helper, "private"), (quote, "view"))}
        ports = replay.public_ports(nodes, [swap, quote])
        self.assertIn('⟨"dlmm.dlmm_pool", "quote"⟩', ports)
        self.assertNotIn("helper", ports)
        for changed in ([swap], [quote, swap, quote], [quote, swap, helper], [quote, helper]):
            with self.assertRaisesRegex(ValueError, "public methods"):
                replay.public_ports(nodes, changed)

    def test_bytecode_options_are_paired(self):
        tool = str(ROOT / "scripts/verify_contract_proofs.py")
        capture = ["--image-evidence", str(self.path)]
        expected = ["--network-id", NETWORK]
        for args in (capture + expected, ["--bytecode", *capture], ["--bytecode", *expected]):
            result = subprocess.run([sys.executable, tool, "koto", "lean", *args],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 2)
            self.assertIn("require each other and --bytecode", result.stderr)
