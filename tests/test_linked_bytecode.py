# SPDX-License-Identifier: Apache-2.0
"""Test the extra linked comparison without requiring a compiled checkout."""
import json
from pathlib import Path
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_linked_bytecode as gate
import check_c10
from verify_contract_proofs import Snapshot

pool = gate.pool
checks = gate.checks


class LinkedBytecode(unittest.TestCase):
    def setUp(self):
        snapshot = Snapshot.read(ROOT)
        sources = {
            pool.POOL: pool.proof_source(snapshot),
            pool.EXECUTOR: pool.executor_source(snapshot.sources[ROOT / pool.EXECUTOR].decode()).encode(),
            pool.ROUTER: pool.router_source(snapshot.sources[ROOT / pool.ROUTER].decode()).encode(),
        }
        self.chains = {
            pool.POOL: (),
            pool.ROUTER: (pool.POOL,),
            pool.EXECUTOR: (pool.POOL,),
            checks.factory.FACTORY: (pool.POOL, pool.EXECUTOR),
            checks.tick.HOOK: (pool.POOL, pool.ROUTER),
        }
        files, compiled = {}, {}
        for item in tomllib.loads(snapshot.manifest.decode())["contracts"]:
            if Path(item["source"]) not in self.chains:
                continue
            binary = Path(item["artifact"])
            value = item["name"].encode()
            files[item["name"]] = {"path": str(binary), "artifact_hex": value.hex()}
            if Path(item["source"]) in pool.CALLEES:
                compiled[binary] = value
        self.images = gate.Images(files, {})
        self.linked = pool.Inputs(snapshot, sources, compiled)

    def copied_build(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        snapshot = self.linked.snapshot
        (root / "iroha.contracts.toml").write_bytes(snapshot.manifest)
        for path, source in snapshot.sources.items():
            copy = root / path.relative_to(ROOT)
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(source)
        for item in tomllib.loads(snapshot.manifest.decode())["contracts"]:
            binary = root / item["artifact"]
            binary.parent.mkdir(parents=True, exist_ok=True)
            data = ("copied-" + item["name"]).encode()
            binary.write_bytes(data)
            if name := pool.CALLEES.get(Path(item["source"])):
                code = pool.source_hash(b"iroha:ivm:contract-artifact:v1\0" + data)
                binary.with_suffix(".manifest.json").write_text(json.dumps(
                    {"seiyaku_name": name, "code_hash": f"hash:{code.upper()}#1234"}))
        return root

    def test_copied_build_supplies_both_proof_roots(self):
        root = self.copied_build()

        def result(linked, images, target, expected, directory, version):
            self.assertEqual(images.files[target.name]["artifact_hex"],
                             (root / pool.artifact(target.source)).read_bytes().hex())
            self.assertEqual((directory / target.source).read_bytes(), expected)
            for name, data in linked.compiled.items():
                self.assertEqual((directory / name).read_bytes(), data)
                self.assertEqual(data, (root / name).read_bytes())
            return images.files[target.name]

        with (patch.object(check_c10, "read_build", wraps=check_c10.read_build) as read,
              patch.object(gate.subprocess, "run") as runner,
              patch.object(gate, "check_result", result),
              patch.object(gate.Images, "verify") as verify):
            gate.verify(Path("koto"), ROOT / "formal", build_root=root)
        self.assertEqual([call.args[1] for call in read.call_args_list], [root, root])
        self.assertEqual(runner.call_count, 6)
        self.assertEqual(verify.call_count, 2)
        self.assertEqual(verify.call_args_list[0].args[0], verify.call_args_list[1].args[0])
        self.assertEqual(verify.call_args.args[0].keys(), self.images.files.keys())

    def test_copied_build_drift(self):
        root = self.copied_build()
        linked = pool.Inputs.read(root)
        gate.prepare(linked)
        for path in (root / "iroha.contracts.toml", root / checks.tick.HOOK):
            before = path.read_bytes()
            path.write_bytes(before + b"\n")
            with self.assertRaisesRegex(ValueError, "manifest or sources differ"):
                pool.Inputs.read(root)
            with self.assertRaisesRegex(ValueError, "manifest or sources differ"):
                linked.verify_current()
            path.write_bytes(before)
        # Check even an image outside the linked five against the opening snapshot.
        unrelated = next(path for path in root.rglob("*.to")
                         if path.relative_to(root) not in {pool.artifact(src) for src in self.chains})
        manifest = (root / pool.artifact(pool.POOL)).with_suffix(".manifest.json")
        for path in (unrelated, manifest, root / pool.artifact(checks.tick.HOOK)):
            before = path.read_bytes()
            path.write_bytes(before + b"changed")
            with self.assertRaisesRegex(ValueError, "changed during the linked proofs"):
                linked.verify_current()
            if path.suffix == ".to" and path != unrelated:
                with self.assertRaisesRegex(ValueError, "changed before linked"):
                    gate.prepare(linked)
            path.write_bytes(before)
        linked.verify_current()

    def test_uses_linked_source_and_production_bytecode_pins(self):
        with patch.object(gate.Images, "read", return_value=self.images):
            files, targets, _ = gate.prepare(self.linked)
            self.assertEqual({t.source: t.dependencies for t in targets}, self.chains)
            ordinary = tomllib.loads(self.linked.snapshot.policy.decode())
            for t in targets:
                self.assertNotEqual(files[t.source], self.linked.snapshot.sources[ROOT / t.source])
                self.assertNotEqual(t.policy["source_obligations_sha256"],
                                    ordinary[t.name]["source_obligations_sha256"])
                self.assertEqual(t.policy["bytecode_obligations_sha256"],
                                 ordinary[t.name]["bytecode_obligations_sha256"])
            for path in pool.CALLEES:
                data = {**self.linked.compiled, pool.artifact(path): b"wrong"}
                broken = pool.Inputs(self.linked.snapshot, self.linked.sources, data)
                with self.assertRaisesRegex(ValueError, "staged and local artifacts differ"):
                    gate.prepare(broken)

    def test_requires_actual_callee_comparison(self):
        with patch.object(gate.Images, "read", return_value=self.images):
            files, targets, _ = gate.prepare(self.linked)
        target = next(t for t in targets if t.source == pool.ROUTER)
        binary = pool.artifact(pool.POOL)
        code = pool.source_hash(b"iroha:ivm:contract-artifact:v1\0" + self.linked.compiled[binary])
        manifest = {"seiyaku_name": "DlmmPool", "code_hash": f"hash:{code.upper()}#1234"}
        compiled = {**self.linked.compiled, binary.with_suffix(".manifest.json"): json.dumps(manifest).encode()}
        linked = pool.Inputs(self.linked.snapshot, self.linked.sources, compiled)
        statement = (f"calls enter `DlmmPool` only as the artifact {code} that its proved source compiles to; "
                     "its instances were deployed with that code or upgraded by a proved kaizen")
        with tempfile.TemporaryDirectory() as folder:
            directory = Path(folder)
            for bad in (statement + ", and that its compiled bytecode implements its source "
                        "(its bytecode was not compared)", statement.split(";")[0] + ";"):
                report = {"assumptions": [pool.QUEUED_RULE, bad]}
                (directory / f"{target.name}.json").write_text(json.dumps(report))
                with self.assertRaisesRegex(ValueError, "missing callee bytecode comparison"):
                    gate.check_result(linked, self.images, target, files[target.source], directory, "fixture")

    def test_independent_payments_share_the_production_hook(self):
        payment, source = gate.payment_target(self.linked)
        tick = checks.tick
        ordinary = tomllib.loads(self.linked.snapshot.policy.decode())[tick.CONTRACT]
        self.assertEqual(payment.name, tick.CONTRACT)
        self.assertEqual(payment.dependencies, ())
        self.assertEqual(payment.policy["bytecode_obligations_sha256"],
                         ordinary["bytecode_obligations_sha256"])
        self.assertEqual(sum(payment.policy["units"].values()), 419)
        self.assertNotEqual(source, tick.annotated((ROOT / tick.HOOK).read_text()).encode())

        def run(command, *, cwd, check):
            self.assertTrue(check)
            self.assertEqual(command[command.index("--source-root") + 1], cwd)
            for option in ("--queued-ledger", "--bytecode", "--include-artifacts", "--lean"):
                self.assertIn(option, command)
            if command[2] == tick.HOOK:
                actual = (cwd / tick.HOOK).read_bytes()
                deps = [command[i + 1] for i, word in enumerate(command) if word == "--callee"]
                self.assertEqual(deps, [] if actual == source else [pool.POOL, pool.ROUTER])

        def result(linked, images, target, expected, directory, version):
            self.assertEqual((directory / target.source).read_bytes(), expected)
            return expected

        with (patch.object(gate.pool.Inputs, "read", return_value=self.linked),
              patch.object(gate.pool.Inputs, "verify_current"),
              patch.object(gate.Images, "read", return_value=self.images),
              patch.object(gate.subprocess, "run", run),
              patch.object(gate, "check_result", result),
              patch.object(gate.Images, "verify") as verify):
            gate.verify(Path("koto"), ROOT / "formal")
        linked, direct = verify.call_args_list
        self.assertNotEqual(linked.args[1], direct.args[1])
        self.assertNotEqual(linked.args[0][payment.name], source)
        self.assertEqual(direct.args[0], {**linked.args[0], payment.name: source})
