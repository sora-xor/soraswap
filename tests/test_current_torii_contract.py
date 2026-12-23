from __future__ import annotations

import contextlib
import errno
from http.client import BadStatusLine, HTTPException
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import traceback
import unittest
from types import SimpleNamespace
from unittest import mock
from urllib.error import URLError

from scripts import current_torii_contract as transport


AUTHORITY = "test-authority"
URL = "https://torii.invalid"
DETAIL = "synthetic upstream detail with private fixture bytes"
TX_HASH = "ab" * 32


def proxy_errors():
    generic = "Torii request failed."
    for kind in (OSError, ValueError, HTTPException, BadStatusLine):
        yield kind(DETAIL), generic
    yield URLError("timed out: " + DETAIL), generic  # text alone cannot signal a retry
    yield OSError(errno.EADDRINUSE, DETAIL), generic
    for wrapped in (False, True):
        for reason, message in (
            (TimeoutError(DETAIL), "Torii request timed out."),
            (ConnectionResetError(DETAIL), "Connection reset by Torii."),
            (ConnectionRefusedError(DETAIL), "Connection refused by Torii."),
            (OSError(errno.EADDRNOTAVAIL, DETAIL), "Torii connection failed (EADDRNOTAVAIL)."),
        ):
            yield URLError(reason) if wrapped else reason, message


class CurrentToriiContractTests(unittest.TestCase):
    def test_execute_once_suppresses_proxy_exception_details(self) -> None:
        for mode, route in (("view", "view"), ("view-batch", "view/batch"),
                            ("call-prepare", "call"), ("call-submit", "call")):
            for failure, marker in proxy_errors():
                expected = "Torii request failed." if mode == "call-submit" else marker
                with self.subTest(mode=mode, kind=type(failure), marker=marker), mock.patch.object(
                    transport, "proxy_torii_request", side_effect=failure
                ) as send:
                    try:
                        transport._execute_once(
                            environment="local", signer=SimpleNamespace(basic_auth=None),
                            torii_url=URL, mode=mode, path="/v1/contracts/" + route,
                            request_payload={"authority": AUTHORITY}, timeout=1,
                        )
                    except ConnectionError as exc:
                        self.assertEqual(exc.args, (expected,))
                        self.assertIs(exc.__context__, failure)
                        self.assertIsNone(exc.__cause__)
                        self.assertTrue(exc.__suppress_context__)
                        rendered = traceback.format_exc()
                        self.assertIn("ConnectionError: " + expected, rendered)
                        self.assertNotIn(DETAIL, rendered)
                        self.assertNotIn(f"{type(failure).__name__}:", rendered)
                    else:
                        self.fail("expected a sanitized proxy exception")
                    send.assert_called_once()

    @contextlib.contextmanager
    def failing_submission(self, failure):
        # The script supports both package and direct execution. Use the same
        # console module for the real detached call and the isolated __main__.
        console = sys.modules[transport.execute_detached_contract_call.__module__]
        signer = console.SignerBinding(
            "local", Path("fixture.toml"), AUTHORITY, URL, "synthetic-network",
            "fixture-private", "fixture-public", None, [],
        )
        request = {
            "authority": AUTHORITY, "contract_address": "contract", "entrypoint": "main",
            "fee_payment": {"payer": "authority", "value": {"charge_limits": [], "gas_limit": 5000}},
        }
        prepared = {"transaction_payload_b64": "prepared-fixture", "signing_message": bytes(32),
                    "stable": {"fee_payment": request["fee_payment"]}}
        argv = ["current_torii_contract.py", "--config", "fixture.toml", "--environment", "local",
                "--authority", AUTHORITY, "--torii-url", URL, "call"]
        send = mock.Mock(side_effect=[(200, "{}", "application/json"), failure])
        load = mock.Mock(return_value=signer)
        sign = mock.Mock(return_value="signature-fixture")
        with io.TextIOWrapper(io.BytesIO(json.dumps(request).encode())) as stdin, \
                mock.patch.object(sys, "argv", argv), mock.patch.object(sys, "stdin", stdin), \
                mock.patch.dict(sys.modules, {"serve_contract_console": console}), \
                mock.patch.object(console.urllib.request, "build_opener", side_effect=AssertionError), \
                mock.patch.object(console.subprocess, "run", side_effect=AssertionError), \
                mock.patch.multiple(transport, load_signer_binding=load, proxy_torii_request=send), \
                mock.patch.multiple(console, load_signer_binding=load, proxy_torii_request=send,
                                    validate_contract_call_response=mock.Mock(return_value=prepared),
                                    verify_local_call_intent=mock.Mock(return_value=TX_HASH),
                                    sign_transaction_message_ed25519=sign,
                                    raw_ed25519_public_key_hex=mock.Mock(return_value="cd" * 32)):
            yield
        sign.assert_called_once()
        self.assertEqual(send.call_count, 2)
        prepare, submit = send.call_args_list
        for call in (prepare, submit):
            self.assertEqual(call.args, (URL, "/v1/contracts/call"))
            self.assertEqual(call.kwargs["method"], "POST")
        self.assertNotIn("signature_b64", prepare.kwargs["payload"])
        self.assertEqual(submit.kwargs["payload"]["signature_b64"], "signature-fixture")
        self.assertEqual(submit.kwargs["payload"]["transaction_payload_b64"], "prepared-fixture")

    def test_detached_failure_preserves_hash_without_retry(self) -> None:
        for failure, marker in proxy_errors():
            with self.subTest(kind=type(failure), marker=marker), self.failing_submission(failure), \
                    mock.patch.object(transport, "_successful_response",
                                      wraps=transport._successful_response) as classify:
                try:
                    transport.main()
                except transport.ContractSubmissionError as exc:
                    self.assertIn(TX_HASH, str(exc))
                    self.assertIn("Torii request failed.", str(exc))
                    self.assertNotIn(DETAIL, traceback.format_exc())
                else:
                    self.fail("a dispatched failure must require reconciliation")
                classify.assert_called_once()
                self.assertEqual(classify.call_args.args[0], {
                    "ok": False, "error_code": "contract_call_submission_failed",
                    "attempted_tx_hash": TX_HASH, "error": "Torii request failed.",
                })

    def test_main_reports_submission_reconciliation_and_exits_75(self) -> None:
        output, errors = io.StringIO(), io.StringIO()
        with self.failing_submission(BadStatusLine(DETAIL)), \
                contextlib.redirect_stdout(output), contextlib.redirect_stderr(errors), \
                self.assertRaises(SystemExit) as stopped:
            runpy.run_path(transport.__file__, run_name="__main__")
        self.assertEqual(stopped.exception.code, 75)
        self.assertEqual(output.getvalue(), "")
        self.assertEqual(len(errors.getvalue().splitlines()), 1)
        self.assertIn("submission requires reconciliation", errors.getvalue())
        self.assertIn(TX_HASH, errors.getvalue())
        self.assertIn("Torii request failed.", errors.getvalue())
        self.assertNotIn("HTTP None", errors.getvalue())
        self.assertNotIn(DETAIL, errors.getvalue())

    def test_shell_never_repeats_an_uncertain_submission(self) -> None:
        # Use the real zsh loop and retry classifier. The local helper emits
        # a retry marker even for exit 75, independently of the Python gate.
        common = Path(transport.__file__).with_name("common.sh").read_text()
        functions = []
        for name in ("submit_contract_call", "soraswap_ledger_submit_error_retryable",
                     "soraswap_public_transport_error_needs_health_gate", "is_contract_address_literal"):
            start = common.index(f"\n{name}() {{")
            functions.append(common[start:common.index("\n}", start) + 2])
        script = "\n".join(functions) + """
set -euo pipefail
SORASWAP_ROOT="$PWD"
SORASWAP_CONTRACT_CALL_RETRY_COUNT=3
SORASWAP_CONTRACT_CALL_RETRY_DELAY_SECS=0
SORASWAP_CONTRACT_CALL_MAX_TIME_SECS=1
soraswap_require_positive_integer_setting() { return 0; }
soraswap_require_nonnegative_number_setting() { return 0; }
soraswap_require_nonnegative_integer_setting() { return 0; }
soraswap_require_canonical_contract_payload_json() { return 0; }
soraswap_contract_call_transaction_ttl_ms_for_config() { echo 100; }
soraswap_invoke_immediate_submit_gate() { return 0; }
soraswap_redact_sensitive_text() { echo "$1"; }
authority_from_config() { echo synthetic; }
torii_base_from_config() { echo https://torii.invalid; }
public_env_for_config() { echo local; }
submit_contract_call fixture.toml irohac1synthetic deposit 5000 null 123
"""
        for code, attempts in ((75, 1), (1, 3)):
            with self.subTest(status=code), tempfile.TemporaryDirectory() as work:
                root = Path(work)
                (root / "scripts").mkdir()
                (root / "scripts/current_torii_contract.py").write_text(f"""
import sys
with open("requests", "a", encoding="utf-8") as log:
    log.write(sys.stdin.read())
print("Torii request timed out.", file=sys.stderr)
raise SystemExit({code})
""")
                result = subprocess.run(["zsh", "-f", "-c", script], cwd=root,
                    env={"PATH": os.environ["PATH"], "TMPDIR": work}, capture_output=True, text=True)
                self.assertEqual(result.returncode, code, result.stderr)
                self.assertEqual(result.stdout, "")
                sent = (root / "requests").read_text().splitlines()
                self.assertEqual(len(sent), attempts)
                self.assertEqual(len(set(sent)), 1)
                self.assertEqual(json.loads(sent[0])["creation_time_ms"], 123)

    def test_call_rejects_retired_private_key_body_field(self) -> None:
        request = {
            "authority": AUTHORITY,
            "contract_address": "contract",
            "entrypoint": "main",
            "fee_payment": {
                "payer": "authority",
                "value": {"charge_limits": [], "gas_limit": 5000},
            },
            "private_key": "retired",
        }
        with self.assertRaisesRegex(
            transport.ContractTransportError, r"^contract call request contains unsupported field\(s\)$"
        ):
            transport._validate_request("call", request, AUTHORITY)

    def test_batch_view_requires_closed_current_item_shape(self) -> None:
        request = {
            "authority": AUTHORITY,
            "items": [
                {
                    "contract_address": "contract",
                    "entrypoint": "main",
                    "legacy_name": "retired",
                }
            ],
        }
        self.assertEqual(
            transport._validate_request("view-batch", request, AUTHORITY),
            "/v1/contracts/view/batch",
        )
        with self.assertRaisesRegex(
            transport.ContractTransportError, r"^contract batch view item 0 request contains unsupported field\(s\)$"
        ):
            transport._validate_shape("view-batch", request)

    def test_rejected_field_names_never_reach_stderr_or_signer(self) -> None:
        console = sys.modules[transport.execute_detached_contract_call.__module__]
        valid = {"entrypoint": "main", "contract_alias": "market"}
        for name in ("fixture-private-material", "synthetic\ncontrol\u001b[0m", "秘密"):
            encoded = json.dumps(name)
            duplicate = f'{{{encoded}:"one",{encoded}:"two"}}'
            bad = {**valid, name: "arbitrary field value"}
            cases = (
                ("call", duplicate, "request JSON contains duplicate field"),
                ("view", '{"payload":[' + duplicate + ']}', "request JSON contains duplicate field"),
                ("view", json.dumps(dict(bad, authority=AUTHORITY, gas_limit=1)),
                 "contract view request contains unsupported field(s)"),
                ("view-batch", json.dumps(dict(authority=AUTHORITY, items=[valid, bad])),
                 "contract batch view item 1 request contains unsupported field(s)"),
                ("call", json.dumps({name: "data", "authority": AUTHORITY}),
                 "contract call request is missing current field(s): entrypoint, fee_payment"),
            )
            for command, body, message in cases:
                argv = ["current_torii_contract.py", "--config", "/tmp/unused.toml",
                        "--environment", "local", "--authority", AUTHORITY, "--torii-url", URL, command]
                output, errors = io.StringIO(), io.StringIO()
                stdin = SimpleNamespace(buffer=io.BytesIO(body.encode()))
                with self.subTest(name=name, command=command, message=message), \
                        mock.patch.dict(sys.modules, {"serve_contract_console": console}), \
                        mock.patch.multiple(sys, argv=argv, stdin=stdin), \
                        mock.patch.multiple(console, load_signer_binding=mock.DEFAULT,
                                            execute_detached_contract_call=mock.DEFAULT,
                                            proxy_torii_request=mock.DEFAULT) as calls, \
                        contextlib.redirect_stdout(output), contextlib.redirect_stderr(errors), \
                        self.assertRaises(SystemExit) as stopped:
                    runpy.run_path(transport.__file__, run_name="__main__")
                self.assertEqual(stopped.exception.code, 1)
                self.assertEqual(output.getvalue(), "")
                self.assertEqual(errors.getvalue(), f"current Torii contract request failed: {message}\n")
                for call in calls.values():
                    call.assert_not_called()

    def test_environment_mismatch_stops_before_transmission(self) -> None:
        signer = SimpleNamespace(can_call=True, authority=AUTHORITY, environment="production")
        request = {"authority": AUTHORITY, "contract_address": "contract", "entrypoint": "main",
                   "gas_limit": 5000}
        argv = ["current_torii_contract.py", "--config", "/tmp/client.toml", "--environment", "local",
                "--authority", AUTHORITY, "--torii-url", "http://127.0.0.1:8080", "view"]
        with mock.patch.object(sys, "argv", argv), mock.patch.object(
            transport, "_read_request", return_value=request
        ), mock.patch.object(transport, "load_signer_binding", return_value=signer), mock.patch.object(
            transport, "_execute_once"
        ) as send:
            with self.assertRaisesRegex(transport.ContractTransportError, "environment"):
                transport.main()
        send.assert_not_called()

    def test_call_emits_only_the_submitted_torii_response(self) -> None:
        request = {
            "authority": AUTHORITY,
            "contract_address": "contract",
            "entrypoint": "main",
            "fee_payment": {
                "payer": "authority",
                "value": {"charge_limits": [], "gas_limit": 5000},
            },
        }
        signer = SimpleNamespace(
            can_call=True,
            environment="local",
            authority=AUTHORITY,
            basic_auth=None,
            torii_url="http://127.0.0.1:8080",
        )
        submitted = {"ok": True, "submitted": True, "tx_hash_hex": "ab" * 32}
        output = io.StringIO()
        argv = [
            "current_torii_contract.py",
            "--config",
            "/tmp/client.toml",
            "--environment",
            "local",
            "--authority",
            AUTHORITY,
            "--torii-url",
            "http://127.0.0.1:8080",
            "call",
        ]
        with mock.patch.object(sys, "argv", argv), mock.patch.object(
            transport, "_read_request", return_value=request
        ), mock.patch.object(
            transport, "load_signer_binding", return_value=signer
        ), mock.patch.object(
            transport,
            "execute_detached_contract_call",
            return_value={"ok": True, "response_json": submitted},
        ) as execute, contextlib.redirect_stdout(output):
            self.assertEqual(transport.main(), 0)

        self.assertEqual(output.getvalue(), f'{transport.json.dumps(submitted, separators=(",", ":"))}\n')
        self.assertEqual(execute.call_args.kwargs["request_payload"], request)
        self.assertIs(execute.call_args.kwargs["preserve_shell_timing"], True)

    def test_batch_view_rejects_http_success_with_failed_item(self) -> None:
        request = {
            "authority": AUTHORITY,
            "items": [{"contract_address": "contract", "entrypoint": "main"}],
        }
        response = {
            "ok": False,
            "items": [
                {
                    "ok": False,
                    "dataspace": "0",
                    "contract_address": "contract",
                    "code_hash_hex": "ab" * 32,
                    "abi_hash_hex": "cd" * 32,
                    "entrypoint": "main",
                    "error": "trap",
                }
            ],
        }
        with self.assertRaisesRegex(
            transport.ContractTransportError, "did not complete successfully"
        ):
            transport._validate_batch_view_response(response, request)

    def test_call_shape_requires_the_current_unquoted_fee_intent(self) -> None:
        request = {
            "authority": AUTHORITY,
            "contract_address": "contract",
            "entrypoint": "main",
            "fee_payment": {
                "payer": "authority",
                "value": {
                    "charge_limits": [
                        {
                            "kind": "nexus",
                            "asset_definition_id": "xor#universal",
                            "max_amount": "1",
                        }
                    ],
                    "gas_limit": 5000,
                },
            },
        }
        with self.assertRaisesRegex(
            transport.ContractTransportError, "leave charge_limits empty"
        ):
            transport._validate_shape("call", request)


if __name__ == "__main__":
    unittest.main()
