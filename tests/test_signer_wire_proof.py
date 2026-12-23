# SPDX-License-Identifier: Apache-2.0
"""Mutate source strings only. No mutated module is imported or executed."""

import ast
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_canonical_request as canonical
import check_privacy as privacy
import check_response_tokens as reply


class SignerWireProofTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = canonical.CONSOLE.read_text()
        cls.auth = canonical.AUTH.read_text()
        cls.request_model = canonical.LEAN.read_text()
        cls.reply_model = reply.MODEL.read_text()

    def request(self, source):
        canonical.check(self.auth, source, self.request_model)

    def response(self, source):
        reply.check(source, self.reply_model)

    def binding(self, source):
        privacy.check_wire_guard(ast.parse(source))

    def mutations(self, check, cases):
        for old, new in cases:
            with self.subTest(changed=old, replacement=new):
                self.assertIn(old, self.source)
                with self.assertRaises(ValueError):
                    check(self.source.replace(old, new, 1))

    def test_current_bindings(self):
        self.binding(self.source)
        self.request(self.source)
        self.response(self.source)

    def test_full_profile_snapshot(self):
        self.mutations(self.binding, [
            ("p for p in profiles.values() if p is not signer", "signer for p in profiles.values()"),
            ("if not others:", "if True:"),
            ("_other_keys=tuple(p.private_key for p in others if p.private_key)", "_other_keys=()"),
            ("_other_logins=tuple(p.basic_auth for p in others if p.basic_auth is not None)", "_other_logins=()"),
            ("selected + signer._other_keys", "selected"),
            ("pairs += signer._other_logins", "pass"),
            ("for key in keys:", "for key in keys[:1]:"),
            ("handler.send_response(code)", "handler.send_response(code, handler.requestline)"),
            ("handler.close_connection = True", "handler.close_connection = False"),
        ])
        self.mutations(self.response, [
            ("for profile in handler.state.signers.values():", "for profile in ():"),
            ("require_json_seed_free(profile, encoded)", "pass"),
            ("require_json_basic_free(login, encoded)", "pass"),
            ('status, encoded = HTTPStatus.BAD_GATEWAY, b""', 'status = HTTPStatus.BAD_GATEWAY'),
            ("logins = protected_logins(signer, basic_auth)", "logins = ()"),
            ("tokens.update(_response_credential_tokens(login, None))", "pass"),
            ("for login in protected_logins(canonical_signer, basic_auth):", "for login in ():"),
        ])

    def test_guard_and_selected_credentials(self):
        self.mutations(self.binding, [
            ("if not keys:", "if True:"),
            ("MAX_UPSTREAM_RESPONSE_BYTES = 10_485_760", "MAX_UPSTREAM_RESPONSE_BYTES = 0"),
            ("if len(raw) > MAX_UPSTREAM_RESPONSE_BYTES:", "if False:"),
            ('{"account": {"private_key": key}}', '{"account": {}}'),
            ("assert_output_has_no_credentials(\n                raw,",
             "assert_output_has_no_credentials(\n                raw[:1],"),
            ("secret_files=[],", 'secret_files=["file"],'),
            ("protect_prefixes=True,", "protect_prefixes=False,"),
            ("except (ConfigError, ValueError):", "except ValueError:"),
            ('raise ValueError("signing key material is not allowed on the Torii wire") from None',
             "return"),
            ('"signing key material is not allowed on the Torii wire"', "raw"),
            ("encoded = json.dumps(payload, ensure_ascii=False, sort_keys=True,",
             "encoded = json.dumps({}, ensure_ascii=False, sort_keys=True,"),
            ("require_json_seed_free(signer, encoded)", "require_seed_free(signer, encoded)"),
            ("require_seed_free(signer, raw)", "pass"),
            ("require_seed_free(signer, _decode_output_escapes(raw))", "pass"),
            ("require_basic_request_free(login, encoded_payload=encoded)", "pass"),
        ])

    def test_no_substituted_or_shadowed_helpers(self):
        self.mutations(self.binding, [
            ("from secure_client_config import (", "from other_config import ("),
            ("    assert_output_has_no_credentials,", "    permit as assert_output_has_no_credentials,"),
            ("def require_seed_free(", "@wrap\ndef require_seed_free("),
        ])
        for extra in (
            "from other_config import *",
            "from other_config import permit as require_seed_free",
            "from other_config import assert_output_has_no_credentials",
            "assert_output_has_no_credentials = permit",
            "del require_seed_free",
            "def f(require_seed_free): pass",
            "def f():\n    def canonical_account_request_headers(): pass",
            "async def reject_upstream_credential_echo(): pass",
            "class proxy_torii_request: pass",
            "try: pass\nexcept ValueError as require_bound_payload_signer: pass",
            "match x:\n    case assert_output_has_no_credentials: pass",
            "urllib.parse.unquote_to_bytes = skip",
            "json.dumps = skip",
        ):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                self.binding(self.source + "\n" + extra + "\n")

    def test_exact_outbound_bytes(self):
        self.mutations(self.request, [
            ("require_json_seed_free(signer, body)", "require_seed_free(signer, body)"),
            ('require_seed_free(canonical_signer, request_url.encode("utf-8"))', "pass"),
            ("require_seed_free(canonical_signer, urllib.parse.unquote_to_bytes(request_url))",
             "require_seed_free(canonical_signer, urllib.parse.unquote_to_bytes(path))"),
            ('require_seed_free(canonical_signer, urllib.parse.unquote_to_bytes(request_url.replace("+", " ")))',
             "pass"),
            ('require_seed_free(canonical_signer, accept.encode("utf-8"))', "pass"),
            ('require_seed_free(canonical_signer, f"{basic_auth[0]}:{basic_auth[1]}".encode("utf-8"))',
             "pass"),
            ("require_json_seed_free(canonical_signer, encoded_payload)",
             "require_seed_free(canonical_signer, encoded_payload)"),
            ("elif encoded_payload is not None:", "elif False:"),
            ("require_basic_request_free(login, request_url, accept, encoded_payload)", "pass"),
        ])

    def test_basic_request_and_echo_guards(self):
        self.mutations(self.response, [
            ('require_basic_free(basic_auth, request_url.encode("utf-8"))', "pass"),
            ("require_basic_free(basic_auth, urllib.parse.unquote_to_bytes(request_url))", "pass"),
            ('require_basic_free(basic_auth, urllib.parse.unquote_to_bytes(request_url.replace("+", " ")))',
             "pass"),
            ('require_basic_free(basic_auth, accept.encode("utf-8"))', "pass"),
            ("require_basic_free(basic_auth, encoded_payload)", "pass"),
            ("require_basic_free(basic_auth, _decode_output_escapes(encoded_payload))", "pass"),
            ("require_json_basic_free(basic_auth, encoded_payload)", "require_basic_free(basic_auth, encoded_payload)"),
            ("require_basic_request_free(login, request_url, accept, encoded_payload)", "pass"),
            ('(environment, mode, torii_url, path, query, result["request"])', "(environment, mode)"),
            ("if protected_keys(signer) or protected_logins(signer):", "if signer.basic_auth is not None:"),
            ("require_json_seed_free(signer, echo)", "pass"),
            ('json.dumps(payload, indent=2, sort_keys=False)', 'json.dumps(payload, ensure_ascii=False)'),
            ('encoded_payload=echo)', 'encoded_payload=None)'),
            ('def require_basic_request_free(',
             'require_basic_request_free = None\ndef require_basic_request_free('),
        ])

    def test_each_detached_check_is_required(self):
        call = "require_bound_payload_signer(signer, environment, request_payload)"
        first, middle, last = self.source.split(call)
        for stage, source in (
            ("before_preparation", first + "pass" + middle + call + last),
            ("after_verification", first + call + middle + "pass" + last),
        ):
            with self.subTest(stage=stage), self.assertRaises(ValueError):
                privacy.detached_checks(ast.parse(source))

    def test_response_and_http_error_have_the_same_signer(self):
        self.mutations(self.response, [
            ('require_json_seed_free(signer, response_text.encode("utf-8"))',
             'require_seed_free(signer, response_text.encode("utf-8"))'),
            ('require_seed_free(signer, (content_type or "").encode("utf-8"))', "pass"),
            ('raise OSError("upstream response could not be scanned") from None', "return"),
            ("body = response.read(max_bytes + 1)", "body = response.read(1)"),
            ("body = read_limited_text(exc)", 'body = ""'),
            ("content_type = response.headers.get", "content_type = request.headers.get"),
        ])
        field = "signer=canonical_signer,"
        first, middle, last = self.source.split(field)
        for which, source in (
            ("success", first + "signer=None," + middle + field + last),
            ("http_error", first + field + middle + "signer=None," + last),
        ):
            with self.subTest(which=which), self.assertRaises(ValueError):
                self.response(source)


if __name__ == "__main__":
    unittest.main()
