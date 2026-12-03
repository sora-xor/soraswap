#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

tool_root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
repo_root="$(cd "$tool_root/../.." && pwd -P)"
iroha_root="${1:?usage: build.sh IROHA_ROOT [build|test]}"
mode="${2:-build}"
case "$mode" in build|test) ;; *) echo "expected build or test" >&2; exit 2 ;; esac
iroha_root="$(cd "$iroha_root" && pwd -P)"
build_root="$repo_root/tmp/native-tools/contract_deploy"
mkdir -p "$build_root"

# Use the selected workspace's exact dependency versions and native patches.
# The generated manifest and lock stay under tmp; no sibling source is modified.
"${SORASWAP_PYTHON:-python3}" - "$tool_root" "$iroha_root" "$build_root" <<'PY'
import json
from pathlib import Path
import shutil
import sys
import tomllib

tool, iroha, build = map(Path, sys.argv[1:])
workspace = tomllib.loads((iroha / 'Cargo.toml').read_text())
quote = json.dumps
lines = [
    '[package]', 'name = "soraswap-contract-deploy"', 'version = "0.1.0"',
    'edition = "2024"', 'license = "Apache-2.0"', '[workspace]',
    '[[bin]]', 'name = "soraswap-contract-deploy"',
    'path = ' + quote(str(tool / 'src/main.rs')), '[dependencies]',
    'hex = ' + quote(workspace['workspace']['dependencies']['hex']['version']),
    'blake3 = ' + quote(workspace['workspace']['dependencies']['blake3']),
    'eyre = ' + quote(workspace['workspace']['dependencies']['eyre']),
]
for crate in ['iroha', 'iroha_contract_deploy', 'iroha_fs', 'iroha_model_base']:
    lines.append(crate + ' = { path = ' + quote(str(iroha / 'crates' / crate)) + ' }')
lines.append('norito = { path = ' + quote(str(iroha / 'crates/norito')) + ', default-features = false, features = ["json"] }')
lines.append('[patch.crates-io]')
for name, spec in workspace.get('patch', {}).get('crates-io', {}).items():
    if set(spec) != {'path'}:
        raise SystemExit('unsupported non-path native dependency patch: ' + name)
    lines.append(quote(name) + ' = { path = ' + quote(str(iroha / spec['path'])) + ' }')
def emit_table(path, table):
    lines.append('[' + '.'.join(quote(part) for part in path) + ']')
    for key, value in table.items():
        if not isinstance(value, dict):
            lines.append(quote(key) + ' = ' + json.dumps(value))
    for key, value in table.items():
        if isinstance(value, dict):
            emit_table(path + [key], value)
for name, profile in workspace.get('profile', {}).items():
    emit_table(['profile', name], profile)
(build / 'Cargo.toml').write_text('\n'.join(lines) + '\n')
# Each sequential invocation starts from the selected workspace's current pins.
# Cargo then records this standalone command package in the generated lock.
shutil.copyfile(iroha / 'Cargo.lock', build / 'Cargo.lock')
PY

# Reuse native compiled dependencies. Cargo holds its own build-directory lock.
(
  cd "$iroha_root"
  NORITO_SKIP_BINDINGS_SYNC=1 CARGO_INCREMENTAL=0 \
    cargo "$mode" --manifest-path "$build_root/Cargo.toml" --target-dir "$iroha_root/target" >&2
)
if [[ "$mode" == build ]]; then
  printf '%s\n' "$iroha_root/target/debug/soraswap-contract-deploy"
fi
