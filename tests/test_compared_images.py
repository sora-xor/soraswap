"""Check full-file equality and the Lean import witness on a two-hop graph."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from verify_contract_proofs import Images


class ComparedImages(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.items, self.subjects = [], {}
        previous = None
        for i, name in enumerate(("dlmm.dlmm_pool", "dlmm.dlmm_router", "dlmm_hooks.hook_manager")):
            logical = "artifacts/compiled/" + name.replace(".", "/") + ".to"
            path = self.root / logical
            path.parent.mkdir(parents=True, exist_ok=True)
            data = bytes([0, 128, 255, i])
            path.write_bytes(data)
            self.items.append(dict(name=name, artifact=path, depends_on=[] if i == 0 else [self.items[-1]["name"]]))
            self.subjects[name] = dict(artifact_hex=data.hex(), imports=[] if i == 0 else [previous])
            previous = dict(path=logical, artifact_hex=data.hex())
        self.images = Images.read(self.items, self.root)

    def test_reject_changed_files_and_dependencies(self):
        name = "dlmm.dlmm_router"
        report = self.subjects[name]
        edge, = report["imports"]
        for deps in (None, [], [edge, edge], [dict(edge, path="other.to")],
                     [dict(edge, artifact_hex="0080ff01")], [dict(edge, extra="")]):
            with self.subTest(deps=deps), self.assertRaisesRegex(ValueError, "linker inputs"):
                self.images.check(name, dict(report, imports=deps))
        for image in (None, "", "0080ff00", "0080FF01", "0080ff0100"):
            with self.assertRaisesRegex(ValueError, "compared bytecode"):
                self.images.check(name, dict(report, artifact_hex=image))
        with self.assertRaisesRegex(ValueError, "inventory"):
            self.images.projection({name: report})
        self.items[0]["artifact"].write_bytes(b"changed")
        self.assertNotEqual(self.images, Images.read(self.items, self.root))
        self.items[-1]["depends_on"] = ["dlmm.dlmm_pool"]
        with self.assertRaisesRegex(ValueError, "manifest imports"):
            Images.read(self.items, self.root)

    def test_reject_invalid_named_catalog(self):
        with self.assertRaisesRegex(ValueError, "duplicate contract image"):
            Images.read([*self.items, self.items[0]], self.root)
        with self.assertRaisesRegex(ValueError, "artifact path does not match"):
            Images.read([dict(self.items[0], name="dlmm.other")], self.root)
        self.images.verify(self.subjects, self.root)
        path = self.root / "Images.lean"
        original = path.read_text()
        for old, new in (('⟨"dlmm", "dlmm_pool"⟩', '⟨"dlmm", "other"⟩'),
                         ('[⟨"dlmm", "dlmm_router"⟩]', '[⟨"dlmm", "dlmm_pool"⟩]')):
            self.assertIn(old, original)
            path.write_text(original.replace(old, new, 1))
            result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT / "formal",
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("error:", result.stdout)

    def test_kernel_checks_bytes_in_both_directions(self):
        self.images.verify(self.subjects, self.root)
        text = (self.root / "Images.lean").read_text()
        manifest, reports = text.split("def compared")
        for changed in (text.replace("0080ff02", "0080ff03", 1),
                        manifest + "def compared" + reports.replace("0080ff00", "0080ff01", 2),
                        text.replace("closed [0, 1]", "closed [1, 1]"),
                        text.replace("closed [0, 1]", "closed [0, 2]"),
                        text.replace("closed [0, 1]", "closed [0]")):
            self.assertNotEqual(changed, text)
            path = self.root / "Changed.lean"
            path.write_text(changed)
            result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT / "formal",
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("rfl", result.stdout)
