"""Local oracle derivation uses Kagami's fresh private custody directory."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
FAKE_KAGAMI = '''#!/usr/bin/env python3
import json
import os
from pathlib import Path
import re
import sys

assert sys.argv[1:4] == ['keys', '--algorithm', 'ed25519']
assert sys.argv[4] == '--seed-hex' and re.fullmatch('[0-9a-f]{64}', sys.argv[5])
assert sys.argv[6] == '--out-dir' and len(sys.argv) == 8
custody = Path(sys.argv[7])
assert not custody.exists()
assert custody.parent.stat().st_mode & 0o777 == 0o700
Path(os.environ['INVOCATION']).write_text(json.dumps(sys.argv[1:]))
custody.mkdir(mode=0o700)
mode = os.environ['FIXTURE_MODE']
if mode == 'failure':
    print('untrusted generator output', file=sys.stderr)
    raise SystemExit(1)
for name, prefix, byte in [('public.key', 'ed0120', '11'), ('private.key', '802620', '22')]:
    key = custody / name
    if mode == 'missing' and name == 'private.key':
        continue
    key.write_text(prefix + byte * 32 + '\\n')
    key.chmod(0o600)
private = custody / 'private.key'
if mode == 'bad_mode':
    private.chmod(0o644)
elif mode == 'fifo':
    private.unlink()
    os.mkfifo(private, 0o600)
elif mode in ['symlink', 'hardlink']:
    target = custody / 'other.key'
    private.rename(target)
    if mode == 'symlink':
        private.symlink_to(target)
    else:
        os.link(target, private)
elif mode == 'malformed':
    private.write_text('malformed private value')
print('untrusted generator output')
'''


class LocalOracleCustodyTests(unittest.TestCase):
    def invoke(self, mode='valid', *, public=False, native=None):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            custody_parent = root / 'custody'
            custody_parent.mkdir(mode=0o700)
            kagami = root / 'kagami'
            kagami.write_text(FAKE_KAGAMI)
            kagami.chmod(0o700)
            invocation = root / 'invocation.json'
            result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
public_env_for_config() { [[ "$PUBLIC_CONFIG" == 1 ]]; }
config_chain_id_from_config() { print fixture-local-chain; }
torii_base_from_config() { print http://127.0.0.1:18080; }
ensure_kagami_bin() { :; }
soraswap_local_oracle_keypair_json_for_config selected.toml
'''], cwd=ROOT, text=True, capture_output=True, env={**os.environ,
                'SORASWAP_ROOT': str(ROOT), 'KAGAMI_BIN': str(native or kagami),
                'TMPDIR': str(custody_parent), 'INVOCATION': str(invocation),
                'FIXTURE_MODE': mode, 'PUBLIC_CONFIG': str(int(public))})
            self.assertEqual(list(custody_parent.iterdir()), [], 'owned custody must always be removed')
            arguments = json.loads(invocation.read_text()) if invocation.exists() else None
            return result, arguments

    def test_reads_private_custody_and_discards_generator_output(self):
        result, arguments = self.invoke()
        self.assertEqual(result.returncode, 0, result.stderr)
        pair = json.loads(result.stdout)
        self.assertEqual(set(pair), {'public_key', 'private_key'})
        self.assertEqual(arguments[:3], ['keys', '--algorithm', 'ed25519'])
        self.assertEqual(arguments[4], hashlib.sha256(
            b'soraswap:oracle:v1:fixture-local-chain:http://127.0.0.1:18080').hexdigest())
        self.assertEqual(arguments[5], '--out-dir')
        self.assertNotIn('untrusted generator output', result.stdout + result.stderr)

    def test_failed_or_unsafe_custody_never_returns_partial_keys(self):
        for mode in ['failure', 'missing', 'bad_mode', 'fifo', 'symlink', 'hardlink', 'malformed']:
            with self.subTest(mode=mode):
                result, _ = self.invoke(mode)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, '')
                self.assertNotIn('untrusted generator output', result.stderr)

    def test_public_configuration_never_generates_local_keys(self):
        result, arguments = self.invoke(public=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIsNone(arguments)
        self.assertEqual(result.stdout, '')

    @unittest.skipUnless(os.environ.get('SORASWAP_TEST_KAGAMI'), 'native Kagami explicitly selected')
    def test_current_native_kagami_preserves_deterministic_local_identity(self):
        first, _ = self.invoke(native=os.environ['SORASWAP_TEST_KAGAMI'])
        second, _ = self.invoke(native=os.environ['SORASWAP_TEST_KAGAMI'])
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertEqual(second.returncode, 0, second.stderr)
        # Do not include private values in assertion diagnostics.
        self.assertTrue(json.loads(first.stdout) == json.loads(second.stdout))


if __name__ == '__main__':
    unittest.main()
