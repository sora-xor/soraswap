"""Local bootstrap passes current native generation options before starting peers."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class LocalnetCliTests(unittest.TestCase):
    def test_explicit_cli_and_no_build_settings_select_only_requested_binaries(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            debug = root / 'target' / 'debug'
            debug.mkdir(parents=True)
            (debug / 'iroha').symlink_to('/usr/bin/true')
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith(('SORASWAP_', 'IROHA_', 'IROHA3D_', 'KAGAMI_'))}
            env.update(SORASWAP_ROOT=str(ROOT), SORASWAP_IROHA_ROOT=str(root))
            script = """
source "$SORASWAP_ROOT/scripts/common.sh"
cargo() { touch "$SORASWAP_IROHA_ROOT/cargo-invoked"; return 1; }
SORASWAP_IROHA_CLI_BIN="$SORASWAP_IROHA_ROOT/missing"
if iroha_cli --version; then exit 11; fi
SORASWAP_IROHA_CLI_BIN=/usr/bin/true
ensure_iroha_cli_bin || exit 12
[[ "$SORASWAP_ACTIVE_IROHA_CLI_BIN" == "$SORASWAP_IROHA_CLI_BIN" ]] || exit 13
SORASWAP_SKIP_LOCALNET_TOOL_BUILD=1
if ensure_localnet_tool_bins; then exit 14; fi
[[ ! -e "$SORASWAP_IROHA_ROOT/cargo-invoked" ]]
"""
            result = subprocess.run(['zsh', '-c', script], env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('explicit SORASWAP_IROHA_CLI_BIN', result.stderr)
            self.assertIn('SORASWAP_SKIP_LOCALNET_TOOL_BUILD=1', result.stderr)

    def test_current_cadence_is_forwarded_without_retired_overrides(self):
        with tempfile.TemporaryDirectory(dir=ROOT / 'tmp') as temporary:
            root = Path(temporary)
            scripts = root / 'iroha' / 'scripts'
            scripts.mkdir(parents=True)
            wrapper = scripts / 'deploy_localnet.sh'
            wrapper.write_text("""#!/usr/bin/env bash
set -eu
cadence=
while (( $# > 0 )); do
    case "$1" in
        --block-cadence-ms) cadence="$2"; shift ;;
        --block-time-ms|--commit-time-ms) exit 1 ;;
    esac
    shift
done
[[ "$cadence" == 5000 ]]
if compgen -e | grep -q '^IROHA_LOCALNET_'; then exit 1; fi
exit 92
""")
            wrapper.chmod(0o600)
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith(('SORASWAP_', 'IROHA_LOCALNET_'))}
            env.update({'SORASWAP_ROOT': str(ROOT), 'SORASWAP_IROHA_ROOT': str(root / 'iroha'),
                        'SORASWAP_LOCALNET_DIR': str(root / 'network'),
                        'SORASWAP_LOCALNET_BLOCK_CADENCE_MS': '5000',
                        'IROHA3D_BIN': '/usr/bin/true', 'IROHA_BIN': '/usr/bin/true',
                        'KAGAMI_BIN': '/usr/bin/true'})
            result = subprocess.run(['zsh', str(ROOT / 'scripts/local_up.sh')],
                                    env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 92, result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
