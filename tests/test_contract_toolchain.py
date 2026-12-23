import argparse
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
spec = importlib.util.spec_from_file_location('contract_toolchain', ROOT / 'scripts/contract_toolchain.py')
toolchain = importlib.util.module_from_spec(spec)
spec.loader.exec_module(toolchain)


class ContractToolchainTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        (self.root / 'contracts').mkdir()
        for name in ('pool', 'router'):
            (self.root / f'contracts/{name}.ko').write_text('seiyaku Example {}')
        self.manifest = self.root / 'iroha.contracts.toml'
        self.manifest.write_text('''
[[contracts]]
name = "router"
source = "contracts/router.ko"
artifact = "artifacts/compiled/router.to"
depends_on = ["pool"]
[[contracts]]
name = "pool"
source = "contracts/pool.ko"
artifact = "artifacts/compiled/pool.to"
[profiles.local]
chain_discriminant = 753
''')
        self.calls = []

    def invoke(self, command, runner=None):
        args = argparse.Namespace(command=command, manifest=self.manifest,
                                  profile='local', koto=Path('/current/koto'),
                                  out=Path('docs/generated.md'))
        with mock.patch.object(toolchain.subprocess, 'run', side_effect=runner or self.fake_koto):
            toolchain.run(args)

    def fake_koto(self, argv, **kwargs):
        self.calls.append(argv)
        self.assertEqual(kwargs['cwd'], self.root)
        self.assertTrue(kwargs['check'])
        if argv[1] in {'build', 'test'}:
            self.assertEqual(argv[argv.index('--host-profile') + 1], 'iroha.ivm.c10.v1')
        else:
            self.assertNotIn('--host-profile', argv)
        self.assertIn('--source-root', argv)
        self.assertEqual(argv[-2:], ['--chain-discriminant', '753'])
        if argv[1] == 'build':
            output = Path(argv[argv.index('--out') + 1])
            manifest = Path(argv[argv.index('--manifest-out') + 1])
            if '--verify' in argv:
                if not output.is_file() or output.read_text() != 'current bytecode':
                    raise subprocess.CalledProcessError(8, argv)
            else:
                output.write_text('current bytecode')
                manifest.write_text(json.dumps({'entrypoints': [
                    {'name': 'main', 'kind': {'kind': 'View'}, 'return_type': 'int', 'params': []}],
                    'states': [], 'compiler_fingerprint': 'current'}))
                fingerprint = hashlib.sha256(output.name.encode()).hexdigest()
                record = output.parent / '.fingerprints' / f'{output.name}.record'
                record.parent.mkdir(exist_ok=True)
                record.write_text('schema=kotodama-build-v1\n' + ''.join(
                    f'{key}={fingerprint}\n' for key in
                    ('input', 'artifact_hash', 'artifact', 'manifest', 'source_map', 'budget'))
                    + 'interface=-\n')
                sidecars = output.parent / '.sidecars' / fingerprint / fingerprint
                sidecars.mkdir(parents=True, exist_ok=True)
                for name in ('source-map.json', 'budget.json'):
                    (sidecars / name).write_text('{}')

    def test_build_orders_dependencies_and_deletes_retired_outputs(self):
        old = self.root / 'artifacts/compiled/old/obsolete.to'
        old.parent.mkdir(parents=True)
        old.write_text('stale')
        sidecar = self.root / 'artifacts/compiled/pool.interface.json'
        sidecar.write_text('{}')
        self.invoke('build')
        self.assertEqual([Path(call[2]).stem for call in self.calls], ['pool', 'router'])
        self.assertFalse(old.exists())
        self.assertFalse(sidecar.exists())
        self.assertEqual(len([p for p in (self.root / 'artifacts/compiled').rglob('*') if p.is_file()]), 10)
        for name in ('pool', 'router'):
            self.assertEqual(len(toolchain.compiler_outputs(self.root / f'artifacts/compiled/{name}.to')), 5)

    def test_missing_native_build_metadata_does_not_prune_artifacts(self):
        old = self.root / 'artifacts/compiled/old.to'
        old.parent.mkdir(parents=True)
        old.write_text('retained on failure')
        def incomplete(argv, **kwargs):
            self.fake_koto(argv, **kwargs)
            if argv[1] == 'build':
                output = Path(argv[argv.index('--out') + 1])
                (output.parent / '.fingerprints' / f'{output.name}.record').unlink()
        with self.assertRaises(FileNotFoundError):
            self.invoke('build', runner=incomplete)
        self.assertTrue(old.exists())

    def test_check_materializes_dependency_before_checking_consumer(self):
        self.invoke('check')
        self.assertEqual([(call[1], Path(call[2]).stem) for call in self.calls],
                         [('check', 'pool'), ('build', 'pool'), ('check', 'router')])

    def test_schema_reads_native_manifests_and_requires_verified_artifacts(self):
        self.invoke('build')
        self.invoke('schema')
        schema = (self.root / 'docs/generated.md').read_text()
        self.assertIn('pool.manifest.json', schema)
        self.assertNotIn('.interface.json', schema)
        self.assertIn('### main', schema)
        (self.root / 'artifacts/compiled/pool.to').write_text('stale')
        with self.assertRaises(subprocess.CalledProcessError):
            self.invoke('schema')
        self.assertEqual((self.root / 'docs/generated.md').read_text(), schema)

    def test_rejects_missing_sources_before_invoking_compiler(self):
        (self.root / 'contracts/router.ko').unlink()
        with self.assertRaisesRegex(toolchain.ToolchainError, 'missing contract source'):
            self.invoke('build')
        self.assertEqual(self.calls, [])

    def test_rejects_output_path_outside_compiled_directory(self):
        self.manifest.write_text(self.manifest.read_text().replace('artifacts/compiled/router.to', '../router.to'))
        with self.assertRaisesRegex(toolchain.ToolchainError, 'must be under artifacts/compiled'):
            self.invoke('build')
        self.assertEqual(self.calls, [])

    def test_rejects_missing_test_path_before_building(self):
        with self.manifest.open('a') as stream:
            stream.write('\n[[tests]]\npath = "tests/missing.test.ko"\n')
        with self.assertRaisesRegex(toolchain.ToolchainError, 'missing manifest test path'):
            self.invoke('test')
        self.assertEqual(self.calls, [])

    def test_rejects_dependency_cycles(self):
        self.manifest.write_text(self.manifest.read_text().replace('name = "pool"', 'name = "pool"\ndepends_on = ["router"]'))
        with self.assertRaisesRegex(toolchain.ToolchainError, 'dependency cycle'):
            self.invoke('build')
        self.assertEqual(self.calls, [])

    def test_rejects_unknown_dependency(self):
        self.manifest.write_text(self.manifest.read_text().replace('depends_on = ["pool"]', 'depends_on = ["missing"]'))
        with self.assertRaisesRegex(toolchain.ToolchainError, 'unknown contract dependency'):
            self.invoke('build')

    def test_compiler_failure_does_not_prune_previous_artifacts(self):
        old = self.root / 'artifacts/compiled/old.to'
        old.parent.mkdir(parents=True)
        old.write_text('retained on failure')
        def fail(argv, **kwargs):
            raise subprocess.CalledProcessError(8, argv)
        with self.assertRaises(subprocess.CalledProcessError):
            self.invoke('build', runner=fail)
        self.assertTrue(old.exists())

    def test_selected_deployment_config_cannot_override_profile_identity(self):
        client = self.root / 'selected.client.toml'
        client.write_text('[account]\nchain_discriminant = 369\n')
        args = argparse.Namespace(command='build', manifest=self.manifest, profile='local',
                                  koto=Path('/current/koto'), client_config=client)
        with mock.patch.object(toolchain.subprocess, 'run', side_effect=self.fake_koto):
            with self.assertRaisesRegex(toolchain.ToolchainError, 'does not match profile'):
                toolchain.run(args)
        self.assertEqual(self.calls, [])

    def test_native_account_profile_selects_its_network(self):
        client = self.root / 'profile.toml'
        for profile, expected in [('taira', 369), ('minamoto', 753)]:
            client.write_text(f'[account]\nprofile = "{profile}"\n')
            self.assertEqual(toolchain.client_discriminant(client), expected)
        client.write_text('[account]\nprofile = "taira"\nchain_discriminant = 753\n')
        with self.assertRaisesRegex(toolchain.ToolchainError, 'disagree'):
            toolchain.client_discriminant(client)

    def test_selected_config_cannot_fall_back_to_profile_discriminant(self):
        client = self.root / 'selected.client.toml'
        args = argparse.Namespace(command='build', manifest=self.manifest, profile='local',
                                  koto=Path('/current/koto'), client_config=client)
        for value in ('', 'chain_discriminant = true', 'chain_discriminant = 0'):
            client.write_text('[account]\n' + value + '\n')
            with self.assertRaisesRegex(toolchain.ToolchainError, 'selected client config requires'):
                toolchain.run(args)
        self.assertEqual(self.calls, [])


if __name__ == '__main__':
    unittest.main()
