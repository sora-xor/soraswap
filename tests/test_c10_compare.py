# SPDX-License-Identifier: Apache-2.0
"""Exercise staged comparison routing without compiling a contract bundle."""
import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_asset_access as access
import check_c10
import check_code_flow as legacy
import check_image_evidence as evidence
import verify_contract_proofs as proofs


class Compare(unittest.TestCase):
    source = Path("contracts/example/payment.ko")
    artifact = Path("artifacts/compiled/example/payment.to")
    name = "example.payment"
    public = "example.payment.pay"
    code = """seiyaku Payment {
    kotoage fn pay() authorize(AssetOps)
    ensures(ledger::asset::balance(a,b) >= 0)
    { ledger::asset::transfer(a,b,c,d); }
}
"""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.stage = self.root / "artifacts" / "lean-c10.test"
        self.checker = self.root / "iroha/formal/lean"
        self.checker.mkdir(parents=True)
        (self.checker / "lean-toolchain").write_text("leanprover/lean4:vtest")
        for module in (proofs, access, check_c10):
            self.enterContext(patch.object(module, "ROOT", self.root))
        for root, data in [(self.root, b"ordinary"), (self.stage, b"staged")]:
            (root / self.source).parent.mkdir(parents=True)
            (root / self.source).write_text(self.code)
            (root / self.artifact).parent.mkdir(parents=True)
            (root / self.artifact).write_bytes(data)
            (root / proofs.MANIFEST).write_text(f"""
[profiles.local]
chain_discriminant = 369
[[contracts]]
name = "{self.name}"
source = "{self.source}"
artifact = "{self.artifact}"
""")
        self.unit = dict(kind="kotoage", name="pay", obligations=[
            dict(self.claim("ensures", "ledger::asset::balance(a,b) >= 0"),
                 location=dict(file=str(self.source), line=3, column=13))
        ])
        (self.root / "formal").mkdir()
        (self.root / proofs.ASSET_ROOTS).write_text(f'["{self.name}"]\ntransfer = ["pay"]')
        (self.root / proofs.POLICY).write_text(f"""
["{self.name}"]
seiyaku = "Payment"
units = {{pay = 1}}
effects = {{pay = ["transfer(a,b,c,d)"]}}
specification_sha256 = "{proofs.specification_hash([self.unit])}"
source_obligations_sha256 = "source"
queued_obligations_sha256 = "queued"
bytecode_obligations_sha256 = "bytecode"
""")
        self.bad = None
        self.calls = []
        self.enterContext(patch.object(subprocess, "run", self.command))
        self.enterContext(patch.object(proofs, "check_exports", side_effect=self.exports))
        self.review = self.enterContext(patch.object(legacy, "review"))
        self.access = self.enterContext(patch.object(access, "verify"))
        self.c10 = self.enterContext(patch.object(check_c10, "verify"))
        self.legacy = self.enterContext(patch.object(legacy, "verify"))
        self.native = self.enterContext(patch.object(evidence, "verify_images"))

    @staticmethod
    def claim(kind, title):
        return dict(id=title, kind=kind, title=title, status="proved",
                    certificate=dict(nodes=1, digest="1" * 64))

    def command(self, cmd, *, cwd, check):
        if cmd[0] == "lake":
            self.assertIn("theorem namedImages", Path(cmd[-1]).read_text())
            self.calls.append(("images", cwd))
            return subprocess.CompletedProcess(cmd, 0)
        queued = "--queued-ledger" in cmd
        self.calls.append(("queued" if queued else "comparison", cwd))
        self.assertEqual(cmd[1:5], ["verify", str(self.source), "--source-root", str(cwd)])
        self.assertEqual(check, queued)
        self.assertEqual("--bytecode" in cmd and "--include-artifacts" in cmd, not queued)
        subject = dict(kind="seiyaku", name="Payment", source=str(self.source),
                       source_hash=proofs.source_hash((cwd / self.source).read_bytes()))
        report = dict(schema="iroha.proof_report.v1", subject=subject, units=[self.unit],
                      checkers=[dict(name="kotodama-kernel", status="checked"),
                                dict(name="lean", status="checked", version="test")],
                      totals=dict(proved=1, unsupported=0, unknown=0, refuted=0))
        if queued:
            report["assumptions"] = list(proofs.QUEUED_ASSUMPTIONS)
        else:
            data = b"wrong" if self.bad == "image" else (cwd / self.artifact).read_bytes()
            subject.update(artifact_hex=data.hex(), imports=[])
            claims = [self.claim("bytecode", title)
                      for title in proofs.comparison_inventory(self.code.encode())[0]]
            partial = self.bad == "incomplete"
            if partial:
                claims[-1].update(status="unknown", certificate=None)
            report["units"].append(dict(kind="bytecode", name="pay", obligations=claims))
            report["totals"].update(proved=1 + len(claims) - partial, unknown=int(partial))
            report["checkers"].append(dict(name="ivm-bytecode", status="partial" if partial else "checked",
                                           functions=dict(total=1, validated=int(not partial))))
        Path(cmd[cmd.index("--report") + 1]).write_text(json.dumps(report))
        return subprocess.CompletedProcess(cmd, int(not queued and self.bad == "incomplete"))

    def exports(self, report, directory):
        if directory.name.endswith(".queued"):
            return {"source": "wrong" if self.bad == "queued" else "queued"}
        return {"source": "source", "bytecode": "wrong" if self.bad == "pin" else "bytecode"}

    def invoke(self, *args):
        argv = ["verify", "koto", str(self.checker), *(args or ("--c10-compare", str(self.stage)))]
        with patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()):
            proofs.main()

    def test_staged_comparison_and_replay_use_the_same_copy(self):
        self.invoke()
        self.assertEqual(self.calls, [("comparison", self.stage), ("queued", self.stage),
                                      ("images", self.root / "formal")])
        self.assertEqual(self.review.call_count, 2)
        self.access.assert_called_once()
        self.assertEqual(self.access.call_args.kwargs["compared"], [self.public])
        self.assertEqual(self.access.call_args.kwargs["counts"], {self.public: 1})
        self.assertTrue(self.access.call_args.kwargs["posts"][self.public].balance)
        self.c10.assert_called_once()
        self.assertEqual(self.c10.call_args.args[0].files[self.name]["artifact_hex"], b"staged".hex())
        self.assertEqual(self.c10.call_args.args[3:], ([self.public], self.stage.resolve()))
        self.legacy.assert_not_called()
        self.native.assert_not_called()

    def test_failures_cannot_be_promoted_to_comparisons(self):
        for self.bad, message in [("image", "differs from local artifact"),
                                  ("pin", "bytecode_obligations_sha256"),
                                  ("queued", "queued_obligations_sha256")]:
            with self.subTest(fault=self.bad), self.assertRaisesRegex(ValueError, message):
                self.invoke()
        self.bad = "incomplete"
        with self.assertRaisesRegex(SystemExit, "incomplete for 1 of 1"):
            self.invoke()
        self.c10.assert_not_called()

    def test_source_and_build_are_rechecked(self):
        (self.stage / self.source).write_text(self.code + "\n")
        with self.assertRaisesRegex(ValueError, "sources differ"):
            self.invoke()
        self.assertFalse(self.calls)
        (self.stage / self.source).write_text(self.code)
        self.c10.side_effect = lambda *_: (self.stage / self.artifact).write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "artifacts changed"):
            self.invoke()

    def test_full_gate_still_requires_legacy_and_native_checks(self):
        self.invoke("--bytecode")
        self.assertEqual(self.calls[0], ("comparison", self.root))
        self.c10.assert_called_once()
        self.assertEqual(self.c10.call_args.args[4:], (self.root,))
        self.legacy.assert_called_once_with(*self.c10.call_args.args[:4])
        self.native.assert_called_once()

    def test_gate_modes_cannot_be_combined(self):
        for extra in [("--bytecode",), ("--network-id", "id", "--image-evidence", "file")]:
            with self.subTest(extra=extra), contextlib.redirect_stderr(io.StringIO()), \
                    self.assertRaises(SystemExit) as refused:
                self.invoke("--c10-compare", str(self.stage), *extra)
            self.assertEqual(refused.exception.code, 2)
        self.assertFalse(self.calls)
