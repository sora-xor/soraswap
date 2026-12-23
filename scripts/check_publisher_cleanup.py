#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exhaust the four local publisher cleanup paths against Lean.

Only reviewed zsh regions run. All staging, command, cleanup, scanner and
visibility calls use in-memory fixtures. Local jq formats the real binding
report. No network tool, signing executable, configuration or key is used.
"""
from __future__ import annotations

from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
from typing import NamedTuple

from check_manifest_signing import span


ROOT = Path(__file__).resolve().parents[1]
COMMON = ROOT / "scripts/common.sh"
PUBLISHER = ROOT / "scripts/publish_trader_api_bundle.sh"
REVIEWED = {
    "canary": "cc9a11e82d0b5e58ecb00d00a5b58f337b0d566b80ea2dfd40b937d2d02cd3ec",
    "fee": "704371fe3568e3b1cf648d5dd61176942e03509a73f10de10e6f64dee698a7da",
    "timeout": "64cdac2f5a9262d76b0027cdf8b13206b00fed7c16e28d8e4ab9a399916e0269",
    "cli": "68baf59840a5b8efae7d701c907851cf2e49dc561cbbdf4f1248b4b69e4a08d6",
    "helper": "f8ea8214f746f711ba8105b14f5f920469ed906cd85b50713d6cd1ad560d4062",
    "status": "ff05a94a1e8f1f18444493e31f6b72b96ece469a6acd2d66269d155cdb2057bc",
    "exit": "95713c646526fef576ccab9e67e24aaead19df9656dbb9d9d3b2a9c4c7f81e38",
    "startup": "ee12c95e2e13376d0fc526c21f227f2340d05021021958f81169b71997a45c67",
    "cleanup": "545cc80c26badf104b462596dcd3e091b6f044a0a78a7c95a6a384751fc98e7c",
    "wrapper": "9ac4c1234534cdb41b24caffff2d40bb150dad1abb526724b974ead90004ac96",
    "raw": "c3381d424b3c2db3b7822a3f2ed3365b1eae2b1b6aafd02cec9b4009530b9833",
    "submit": "7ff1d85ec54f1091bdc6470028dff4911b8301a44f871875e56ba946f14b85b9",
    "binding": "4a1f6bf37f90ec03d576f8396da09a44f26250f413e49620d96039a467f3717c",
}


class Case(NamedTuple):
    mode: str
    command: int
    read: int
    scan: int
    stderr: int
    credential: int


class Decision(NamedTuple):
    diagnostics: int
    credentials: int
    output: int
    advance: int


CASES = tuple(
    Case(mode, *bits, diagnostic, credential)
    for mode in ("raw", "submit", "binding", "anonymous")
    for bits in product(range(2), repeat=3)
    for diagnostic in range(3)
    for credential in (range(3) if mode in ("submit", "binding") else (0,))
)


def sections(source: str) -> dict[str, str]:
    common = COMMON.read_text()
    return {
        "helper": span(common, "soraswap_cleanup_owned_file() {", "soraswap_secure_unlink_owned_files() {"),
        "cli": span(common, "iroha_cli() {", "# Return the data channel on success"),
        "timeout": span(common, "iroha_cli_json_with_config_timeout() {", "iroha_cli_with_authority_fee() {"),
        "fee": span(common, "iroha_cli_with_authority_fee() {", "iroha_taira_write_canary_with_config_signer() {"),
        "canary": span(common, "iroha_taira_write_canary_with_config_signer() {",
                       '  if ! printf \'%s\' "$output" \\'),
        "status": span(source, 'report_status="completed"', 'trader_api_report_tmp_dir="$(mktemp'),
        "exit": source[source.index('soraswap_write_json_report_pair "$report_json"'):],
        "startup": source[:source.index("\nsource ")],
        "cleanup": span(source, 'trader_api_report_tmp_dir=""\npublisher_private_key_file=',
                        "contracts_snapshot_json="),
        "wrapper": span(source, "run_sorafs_cli_checked() {", "trader_api_redact_artifact_file_in_place() {"),
        "raw": span(source, 'manifest_build_summary_raw="$(run_sorafs_cli_raw_stdout manifest build',
                    'if [[ ! -s "$manifest_path" || ! -s "$manifest_json_path"'),
        "submit": span(source, 'publisher_private_key_file="$(soraswap_config_private_key_temp_file',
                       'if ! registry_visibility_json='),
        "binding": span(source, "config_set_json='null'", "cid_probe_body_path="),
    }


def reviewed(source: str) -> dict[str, str]:
    blocks = sections(source)
    if blocks.keys() != REVIEWED.keys():
        raise ValueError("review publisher probe coverage")
    for name, block in blocks.items():
        if sha256(block.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review publisher probe in {name}")
    return blocks


# FD 3 reaches the observer even in command substitutions and when the caller
# discards stdout. A failed diagnostic read deliberately returns partial data.
SHIMS = r'''
exec 3>&1
PATH=/dev/null
mode="$1"
integer cli_ok=$2 read_ok=$3 scan_ok=$4 diag_outcome=$5 secret_outcome=$6
integer diag_count=0 secret_count=0
config=/offline/client
torii_base=https://offline.invalid
credential=/offline/credential
binding_path=/offline/binding
binding_publish=1
SORASWAP_TRADER_API_SERVICE_NAME=offline
SORASWAP_AUTHORITY=fixture
manifest_path=/offline/manifest
manifest_json_path=/offline/summary
car_summary_path=/offline/car
retention_epoch=1
manifest_digest_hex=0000
manifest_network_id=test
manifest_network_prefix=1
plan_path=/offline/plan
registry_submit_summary_path=/offline/s
registry_submit_response_path=/offline/r
registry_visibility_path=/offline/v
registry_visibility_attempts_path=/offline/a
registry_visibility_body_path=/offline/b
registry_visibility_error_path=/offline/e

event() { builtin print -ru3 -- "@$1" }
jq() { "$JQ" "$@" }
soraswap_config_private_key_temp_file() { builtin print -r -- "$credential" }
soraswap_secret_temp_from_stdin() {
  local value
  IFS= read -r value
  [[ "$value" == synthetic ]] || return 1
  builtin print -r -- "$credential"
}
soraswap_secure_temp_file() { builtin print -r -- /dev/null }
soraswap_secure_unlink_owned_file() {
  local -i outcome attempt
  case "$1" in
    /dev/null) event diagnostic; outcome=$diag_outcome; attempt=$(( ++diag_count )) ;;
    "$credential") event credential; outcome=$secret_outcome; attempt=$(( ++secret_count )) ;;
    *) event unexpected; return 1 ;;
  esac
  (( outcome == 0 || (outcome == 1 && attempt == 2) ))
}
command() {
  [[ "$*" == "cat /dev/null" ]] || { event unexpected; return 1 }
  event read
  builtin print -r -- SyntheticStderr
  (( read_ok ))
}
soraswap_assert_client_output_clean() {
  local payload
  IFS= read -r -d "" payload || :
  if [[ "$mode" == submit || "$mode" == binding ]]; then
    [[ "$2" == "$credential" ]] || event unexpected
  else
    [[ -z "${2:-}" ]] || event unexpected
  fi
  [[ "$payload" == '{"message":"SyntheticStdout"}'$'\nSyntheticStderr' ||
     "$payload" == $'\n' ]] || event unexpected
  event scan
  (( scan_ok ))
}
soraswap_redact_sensitive_text() { builtin print -r -- "$1" }
fixture_reply() {
  event cli
  builtin print -r -- '{"message":"SyntheticStdout"}'
  (( cli_ok )) || return 17
}
sorafs_cli() {
  [[ "$1" == manifest && ( "$2" == "$mode" || ( "$mode" == raw && "$2" == build ) ) ]] ||
    { event unexpected; return 1 }
  fixture_reply
}
iroha_cli_json() {
  [[ "$3 $4 $5" == "soracloud service config-set" ]] || { event unexpected; return 1 }
  if [[ "$mode" == binding ]]; then
    [[ "$argv[-2]" == --api-token-file && "$argv[-1]" == "$credential" ]] || event unexpected
  else
    [[ "$argv[-1]" == "$torii_base" ]] || event unexpected
  fi
  fixture_reply
}
wait_for_trader_api_paid_pin_record() { event wait }
'''


def programs(source: str) -> dict[str, str]:
    blocks = reviewed(source)
    common = blocks["startup"] + SHIMS + blocks["helper"] + blocks["cleanup"]
    sorafs = common + blocks["wrapper"]
    binding = common + blocks["binding"] + r'''
event "$config_set_status"
builtin print -r -- "$config_set_json"
'''
    return {
        "raw": sorafs + blocks["raw"] + '\nbuiltin print -r -- "$manifest_build_summary_raw"\n',
        "submit": sorafs + blocks["submit"],
        "binding": binding,
        "anonymous": binding,
    }


def observe(script: str, case: Case, jq: str) -> Decision:
    env = {"PATH": "/dev/null", "HOME": "/dev/null", "JQ": jq}
    if case.mode == "binding":
        env["SORASWAP_TORII_API_TOKEN"] = "synthetic"
    result = subprocess.run(
        ["/bin/zsh", "-dfc", script, "offline", *map(str, case)],
        env=env, text=True, capture_output=True, timeout=10, stdin=subprocess.DEVNULL,
    )
    lines = result.stdout.splitlines()
    events = [line[1:] for line in lines if line.startswith("@")]
    output = "\n".join(line for line in lines if not line.startswith("@"))
    if (result.returncode not in (0, 1, 17) or events[:2] != ["cli", "read"]
            or "unexpected" in events or events.count("cli") != 1 or events.count("read") != 1
            or events.count("scan") > 1):
        raise ValueError(f"publisher fixture failed for {case} with status {result.returncode} and {events}")
    if case.mode in ("binding", "anonymous"):
        report = json.loads(output)
        if result.returncode or events[-1] not in ("failed", "completed") or not isinstance(report, dict):
            raise ValueError(f"invalid binding report for {case}")
        advance = events[-1] == "completed"
    else:
        output += result.stderr
        advance = result.returncode == 0 if case.mode == "raw" else "wait" in events
    visible = "SyntheticStdout" in output or "SyntheticStderr" in output
    if visible and "scan" not in events:
        raise ValueError(f"publisher output passed without scanning in {case}")
    return Decision(events.count("diagnostic"), events.count("credential"), int(visible), int(advance))


def observations() -> dict[Case, Decision]:
    scripts = programs(PUBLISHER.read_text())
    jq = shutil.which("jq")
    if not jq:
        raise ValueError("publisher fixture requires local jq")
    return {case: observe(scripts[case.mode], case, jq) for case in CASES}


# Avoid every external command, including rm. A nonempty name chooses one
# of three helper outcomes. Each call records the original name and order.
EXIT_SHIMS = r'''
typeset -A outcome visits
publisher_private_key_file=""
api_token_file=""
config_set_stderr_file=""
(( $1 == 0 )) || publisher_private_key_file=key
(( $2 == 0 )) || api_token_file=token
(( $3 == 0 )) || config_set_stderr_file=diagnostic
outcome=(key "$1" token "$2" diagnostic "$3")
visits=(key 0 token 0 diagnostic 0)
trader_api_report_tmp_dir=/offline/report
report_ok=$4
soraswap_secure_unlink_owned_file() {
  builtin print -r -- "$1"
  (( ++visits[$1] ))
  (( outcome[$1] == 1 || (outcome[$1] == 2 && visits[$1] == 2) ))
}
rm() {
  [[ "$*" == "-rf /offline/report" ]] || exit 20
  builtin print -r -- report
  (( report_ok ))
}
if cleanup_trader_api_report_tmp_dir; then
  builtin print -r -- 1
else
  builtin print -r -- 0
fi
[[ -z "$publisher_private_key_file$api_token_file$config_set_stderr_file$api_token_value" ]] || exit 21
# Isolate the repeated trap's treatment of previously visited secret paths.
trader_api_report_tmp_dir=""
'''

REPORT_SHIMS = r'''
deployment_record_check_status="$1"
snapshot_check_status="$2"
cid_probe_status="$3"
config_set_status="$4"
latest_report=/offline/latest
timestamped_report=/offline/past
soraswap_write_json_report_pair() {
  [[ "$*" == "$report_status /offline/latest /offline/past" ]] || exit 22
}
'''


def exit_observations() -> list[str]:
    blocks = reviewed(PUBLISHER.read_text())
    common = blocks["startup"] + blocks["helper"] + blocks["cleanup"]
    cleanup = common + EXIT_SHIMS
    report = common + REPORT_SHIMS + blocks["status"] + 'report_json="$report_status"\n' + blocks["exit"]

    def run(script, *args):
        return subprocess.run(
            ["/bin/zsh", "-dfc", script, "offline", *map(str, args)],
            env={"PATH": "/dev/null", "HOME": "/dev/null", "SORASWAP_TORII_API_TOKEN": "fixture"},
            stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=10,
        )

    rows = []
    for case in product(range(4), range(4), range(4), range(2)):
        result = run(cleanup, *case)
        lines = result.stdout.splitlines()
        kinds = ("key", "token", "diagnostic")
        calls = [name for name in kinds for _ in range(lines.count(name))]
        if (result.returncode or not lines or lines[-1] not in ("0", "1")
                or lines[:-1] != calls + ["report"] or "fixture" in result.stderr):
            raise ValueError(f"publisher cleanup order or return failed for {case}")
        rows.append("\t".join([*(str(lines.count(k)) for k in kinds), lines[-1]]))

    checks = ("degraded", "completed")
    for case in product(checks, checks, ("completed", "degraded", "failed"), ("completed", "failed")):
        result = run(report, *case)
        if result.returncode not in (0, 1) or result.stdout.count("\n") != 1:
            raise ValueError(f"publisher final status unavailable for {case}")
        rows.append(f"{result.stdout.rstrip()}\t{int(result.returncode == 0)}")
    return rows


# A fake local shell function takes the place of iroha. Use only the
# capture/cleanup region of the canary, with an inert command array.
CONFIG_SHIMS = r'''
set -eu
exec 3>&1
SORASWAP_LEDGER_COMMAND_TIMEOUT_SECS=0
integer child_code=$1 outcome=$2 visits=0
SORASWAP_ACTIVE_IROHA_CLI_BIN=fixture_iroha
ensure_iroha_cli_bin() { return 0 }
soraswap_require_nonnegative_integer_setting() { [[ "$2" == 0 ]] }
soraswap_invoke_immediate_submit_gate() { return 0 }
materialize_cli_compatible_config() {
  [[ "$1" == /offline/original ]] || return 1
  builtin print -r -- /offline/staged
}
soraswap_secure_unlink_owned_file() {
  [[ "$1" == /offline/staged ]] || exit 21
  builtin print -ru3 -- visit
  (( ++visits ))
  (( outcome == 0 || (outcome == 1 && visits == 2) ))
}
soraswap_run_external_with_timeout() {
  [[ "$1" == 0 ]] || exit 22
  shift
  "$@"
}
fixture_iroha() {
  [[ " $* " == *" --config /offline/staged "* ]] || exit 23
  builtin print -ru3 -- invoked
  return "$child_code"
}
'''


def config_observations() -> list[str]:
    blocks = reviewed(PUBLISHER.read_text())
    common = CONFIG_SHIMS + blocks["helper"]
    start = blocks["canary"].index('  output=""\n  {\n')
    canary = r'''
fixture_canary() {
  local tmp_config=/offline/staged command_status=1 output
  local -a command=(fixture_iroha --config "$tmp_config")
''' + blocks["canary"][start:] + '  return "$command_status"\n}\n'
    rows = []
    for functions, call in (
        (blocks["cli"], "iroha_cli_json --config /offline/original offline"),
        (blocks["timeout"], "iroha_cli_json_with_config_timeout /offline/original 0 offline"),
        (blocks["fee"], "iroha_cli_with_authority_fee /offline/original offline"),
        (canary, "fixture_canary"),
    ):
        script = common + functions + "\n" + call + "\n"
        for code, outcome in product((0, 17, 124), range(3)):
            result = subprocess.run(
                ["/bin/zsh", "-dfc", script, "offline", str(code), str(outcome)],
                env={"PATH": "/dev/null", "HOME": "/dev/null"},
                stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=10,
            )
            lines = result.stdout.splitlines()
            if lines not in (["invoked", "visit"], ["invoked", "visit", "visit"]):
                raise ValueError(f"unexpected config cleanup sequence for {call}: {lines!r}")
            rows.append(f"{lines.count('visit')}\t{result.returncode}")
    return rows


def compare_exit(output: bytes, observed: list[str]) -> None:
    if len(observed) != 188 or output != ("\n".join(observed) + "\n").encode("ascii"):
        raise ValueError("publisher cleanup or report status differs from Lean")


def lean(runner: str = "PublisherVectors.lean") -> bytes:
    return subprocess.run(
        ["lake", "env", "lean", "--run", runner],
        cwd=ROOT / "formal", stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        check=True, timeout=120,
    ).stdout


def compare(output: bytes, observed: dict[Case, Decision]) -> None:
    lines = output.splitlines(keepends=True)
    if len(lines) != len(CASES) or observed.keys() != set(CASES):
        raise ValueError("wrong publisher vector inventory")
    for i, (case, line) in enumerate(zip(CASES, lines, strict=True)):
        expected = ("\t".join(map(str, (*case, *observed[case]))) + "\n").encode("ascii")
        if line != expected:
            raise ValueError(f"publisher vector {i} zsh {expected!r}, Lean {line!r}")


def main() -> None:
    observed = observations()
    compare(lean(), observed)
    compare_exit(lean("PublisherExitVectors.lean"), exit_observations() + config_observations())
    print("zsh and Lean agree on 128 cleanup sequences, 24 reports and 36 CLI results")
    shown = sum(d.output for d in observed.values())
    passed = sum(d.advance for d in observed.values())
    print(f"zsh and Lean agree on {len(observed)} publisher cleanup decisions "
          f"({shown} permit output, {passed} advance)")


if __name__ == "__main__":
    main()
