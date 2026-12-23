"""Synthetic HTTP framing tests.

The differential test evaluates the imported Lean definitions on byte vectors.
The console handoff test substitutes both the signing function and the opener.
"""

import base64
import binascii
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest import mock
import urllib.parse

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_canonical_request as check
import current_torii_contract as transport
import iroha_canonical_request_auth as auth
import serve_contract_console as console
import serve_trader_ui as trader
from test_contract_console import contract_call_response
from lean_test_support import build_lean_modules


def network_literal(raw):
    literal = "hash:" + raw.hex().upper()
    checksum = binascii.crc_hqx(literal.encode("ascii"), 0xffff)
    return f"{literal}#{checksum:04X}"


NETWORK = bytes(range(32))
LITERAL = network_literal(NETWORK)
URL = "https://one.invalid/v1/contracts/view"
DOMAIN = b"iroha.app.request.network.v1\0"


def lean_case(network, method, url, body, timestamp, nonce):
    # Independent standard-library parsing at the trusted model boundary.
    # Only decimal byte values are embedded into the Lean program.
    parsed = urllib.parse.urlsplit(url)
    pairs = sorted(urllib.parse.parse_qsl(parsed.query, keep_blank_values=True, errors="replace"))
    terms = [f"({list(k.encode())}, {list(v.encode())})" for k, v in pairs]
    return (
        f"#eval render ⟨{list(network)}, {list(method.upper().encode('ascii'))}, "
        f"{list(parsed.path.encode('ascii'))}, [{', '.join(terms)}], "
        f"{list(body)}, {timestamp}, {list(nonce.encode('ascii'))}⟩ "
        f"{list(body)} {list(hashlib.sha256(body).digest())}"
    )


class CanonicalRequestTests(unittest.TestCase):
    def test_lean_matches_signing_preimages(self):
        build_lean_modules("SoraSwap.CanonicalRequest")
        cases = [
            (NETWORK, "post", URL, b"{}", 0, "!"),
            (NETWORK, "GET", URL + "?b=%FF&a=%E2%82%AC&literal=%GG&space=a+b&&empty",
             b"", 2**64 - 1, "~" * 256),
            (NETWORK, "get", URL + "?b&=x&=&a=1&a=1&a=0&%26=%3D&%2B=+&%0A=%00",
             b"\n\x00\x01\xff", 10, "a:b"),
            (NETWORK, "PUT", "http://two.invalid/a%2Fb?raw=naïve&special=~*-._#unsigned",
             '{"name":"東京"}'.encode(), 1_902_345_678_901, "request-XYZ"),
            (bytes(reversed(NETWORK)), "X" * 32, URL + "?" + "&".join(f"k={n}" for n in range(64)),
             b"test", 9999, "x"),
            (NETWORK, "get", URL + "?q=" + "".join(f"%{n:02X}" for n in range(128)), b"x", 9, "Y"),
        ]
        program = """
import SoraSwap.CanonicalRequest
open SoraSwap.CanonicalRequest

def render (r : Request) (expected digest : Bytes) : IO Unit :=
  IO.println ((signed (fun body => if body == expected then digest else []) r).map UInt8.toNat)
""" + "\n".join(lean_case(*case) for case in cases) + "\n"
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT / "formal",
                                input=program, text=True, capture_output=True, timeout=180)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        messages = [bytes(json.loads(line)) for line in result.stdout.splitlines()]
        self.assertEqual(len(messages), len(cases))
        for index, ((network, *args), encoded) in enumerate(zip(cases, messages)):
            with self.subTest(index=index):
                self.assertEqual(encoded, auth.canonical_account_request_message(network_literal(network), *args))
                self.assertTrue(encoded.startswith(DOMAIN + network))

    def test_normalization_equivalences_are_intentional(self):
        def message(url, method="GET"):
            return auth.canonical_account_request_message(LITERAL, method, url, b"body", 0, "n")
        # Origin and fragment are not signed. Case and query ordering normalize.
        original = message(URL + "?x=hello+world&&z")
        self.assertEqual(original, message("https://two.invalid/v1/contracts/view?z=&x=hello%20world#f", "get"))
        self.assertEqual(message(URL + "?a=%FF"), message(URL + "?a=%FE"))
        self.assertNotEqual(original, message(URL + "?z&x=hello+world&z"))
        self.assertNotEqual(message(URL + "/%61"), message(URL + "/a"))

    def test_invalid_input_stops_before_signer(self):
        default = dict(network_id=LITERAL, method="POST", request_url=URL, body=b"{}",
                       private_key="unused", public_key="unused", timestamp_ms=1, nonce="n")
        mutations = [
            ("network_id", LITERAL.lower()), ("network_id", LITERAL[:-4] + "ZZZZ"),
            ("network_id", network_literal(bytes(reversed(NETWORK)))[:-4] + LITERAL[-4:]),
            ("method", ""), ("method", "M" * 33), ("method", "é"),
            ("nonce", ""), ("nonce", "\n"), ("nonce", " "), ("nonce", "n" * 257),
            ("timestamp_ms", True), ("timestamp_ms", -1), ("timestamp_ms", 2**64),
            ("request_url", URL + "?" + "q" * 65537), ("request_url", URL + "?" + "a&" * 65),
            ("request_url", URL + "/" * 65536), ("request_url", "https://one.invalid"),
        ]
        with mock.patch.object(auth, "sign_ed25519_message") as signer:
            for key, value in mutations:
                with self.subTest(field=key, size=len(str(value))), self.assertRaises(ValueError):
                    auth.build_account_request_headers(**{**default, key: value})
            signer.assert_not_called()

    def test_browser_nonce_gate_matches_request_validator(self):
        build_lean_modules("SoraSwap.BrowserSubmission")
        # Every byte as a single character, then both sides of the length limit.
        samples = [bytes([b]) for b in range(256)] + [
            b"", b"!~", b"x" * 255, b"x" * 256, b"x" * 257, b"x y", b"x\ny",
        ]
        expected = []
        for bs in samples:
            try:
                auth.canonical_account_request_message(
                    LITERAL, "POST", URL, b"{}", 123, bs.decode("latin-1"))
            except ValueError:
                expected.append(False)
            else:
                expected.append(True)
        self.assertEqual([i for i, valid in enumerate(expected[:256]) if valid], list(range(33, 127)))
        self.assertEqual(expected[256:], [False, True, True, True, False, False, False])
        program = """import Lean
import SoraSwap.BrowserSubmission
open SoraSwap.BrowserSubmission
def samples : List (List UInt8) := """ + str([list(b) for b in samples]) + """
#eval IO.println (Lean.toJson (samples.map Input.nonceAllowed)).compress
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(json.loads(result.stdout), expected)

    def test_console_signs_exact_body_and_header_values(self):
        signer = console.SignerBinding(environment="fixture", config_path=Path("fixture"), authority="alice",
            torii_url=None, network_id=LITERAL, private_key="unused", public_key="ed0120" + "00" * 32,
            basic_auth=None, warnings=[])
        response = mock.MagicMock(status=200, headers={"Content-Type": "application/json"})
        response.read.return_value = b"{}"
        opener = mock.Mock()
        opener.open.return_value = mock.MagicMock()
        opener.open.return_value.__enter__.return_value = response
        with mock.patch.object(console.urllib.request, "build_opener", return_value=opener), \
                mock.patch.object(auth, "sign_ed25519_message", return_value="stub") as sign, \
                mock.patch.object(auth.time, "time_ns", return_value=123_456_789), \
                mock.patch.object(auth.secrets, "token_urlsafe", return_value="synthetic") as nonce:
            for path in sorted(console.CANONICAL_ACCOUNT_AUTH_PATHS):
                with self.subTest(route=path):
                    sign.reset_mock()
                    nonce.reset_mock()
                    opener.open.reset_mock()
                    console.proxy_torii_request("https://one.invalid", path, method="POST",
                        payload={"z": "東京", "a": 1, "authority": "alice"}, query=None, basic_auth=None, timeout=1,
                        canonical_signer=signer, environment="fixture")
                    nonce.assert_called_once_with(12)
                    opener.open.assert_called_once()
                    request = opener.open.call_args.args[0]
                    self.assertEqual(request.data, '{"a":1,"authority":"alice","z":"東京"}'.encode())
                    headers = {key.lower(): value for key, value in request.header_items()}
                    self.assertEqual(headers["x-iroha-timestamp-ms"], "123")
                    self.assertEqual(headers["x-iroha-nonce"], "synthetic")
                    self.assertEqual(headers["x-iroha-signature"], "stub")
                    signed = auth.canonical_account_request_message(
                        LITERAL, request.get_method(), request.full_url, request.data,
                        int(headers["x-iroha-timestamp-ms"]), headers["x-iroha-nonce"])
                    sign.assert_called_once_with("unused", signer.public_key, signed,
                                                 context="canonical account request signing")
            sign.reset_mock()
            opener.open.reset_mock()
            with self.assertRaises(ValueError):
                console.proxy_torii_request("https://one.invalid", "/v1/contracts/call", method="POST",
                    payload={}, query={"k": "v"}, basic_auth=None, timeout=1, canonical_signer=signer, environment="fixture")
            sign.assert_not_called()
            opener.open.assert_not_called()

    def test_preparation_and_submission_share_a_path_but_bind_different_bodies(self):
        # Both browser handlers run through the real call and proxy logic.
        # Substitute the key operations, native helper, clock and network.
        root = "https://one.invalid"
        signer = console.SignerBinding(environment="fixture", config_path=Path("fixture"), authority="alice",
            torii_url=root, network_id=LITERAL, private_key="unused", public_key="ed0120" + "AB" * 32,
            basic_auth=None, warnings=[])
        state = mock.Mock()
        state.resolve_environment.return_value = {"torii_url": root, "mutation_policy": {"allowed": True}}, signer
        lean = (ROOT / "formal/SoraSwap/Submission.lean").read_text()
        allowed = set(json.loads(lean.split("def preparationKeys := ", 1)[1].split("\n\n", 1)[0]))
        reserved = {"signature_b64": "injected-signature", "transaction_payload_b64": "injected-tx",
                    "public_key_hex": "injected-key"}
        call = {"authority": "alice", "contract_address": "contract", "entrypoint": "run",
                "fee_payment": console.authority_fee_payment_intent(console.DEFAULT_GAS_LIMIT),
                "payload": {**reserved, "fee_payment": "nested", "name": "東京"}}
        with mock.patch.object(transport, "_require_exact_fields", wraps=transport._require_exact_fields) as schema:
            self.assertEqual(transport._validate_request("call", call, "alice"), "/v1/contracts/call")
            fields = schema.call_args.kwargs
            self.assertEqual(fields["required"] | fields["optional"], allowed)
        for field in reserved:
            with self.subTest(injected=field), self.assertRaises(transport.ContractTransportError):
                transport._validate_request("call", {**call, field: reserved[field]}, "alice")

        raw = json.dumps({**call, **reserved, "environment": "fixture"}).encode()
        signature = base64.b64encode(b"S" * 64).decode()
        now = 1_800_000_000_001
        for cls in (console.ContractConsoleHandler, trader.TraderUiHandler):
            handler = object.__new__(cls)
            handler.server = mock.Mock(state=state)
            handler.path = "/api/call"
            handler.headers = {"Content-Type": "application/json", "Content-Length": str(len(raw))}
            handler.rfile = io.BytesIO(raw)
            responses = [contract_call_response(contract_address="contract", entrypoint="run", submitted=submit,
                                                 creation_time_ms=now) for submit in (False, True)]
            response = mock.MagicMock(status=200, headers={"Content-Type": "application/json"})
            response.read.side_effect = [json.dumps(item).encode() for item in responses]
            opener = mock.MagicMock()
            opener.open.return_value.__enter__.return_value = response
            with self.subTest(handler=cls), mock.patch.object(console, "json_response") as reply, \
                    mock.patch.object(console.urllib.request, "build_opener", return_value=opener), \
                    mock.patch.object(console, "verify_local_call_intent", return_value="ab" * 32), \
                    mock.patch.object(console, "browser_call_time_ms", return_value=now), \
                    mock.patch.object(auth.time, "time_ns", return_value=123_456_789), \
                    mock.patch.object(auth.secrets, "token_urlsafe", return_value="synthetic"), \
                    mock.patch.object(auth, "sign_ed25519_message", return_value="http-signature") as http, \
                    mock.patch.object(console, "sign_ed25519_message", return_value=signature) as tx:
                handler.do_POST()
                self.assertTrue(reply.call_args.args[2]["ok"], reply.call_args.args[2])
                self.assertEqual(http.call_count, 2)
                self.assertEqual(opener.open.call_count, 2)
                bodies = []
                for signed, sent in zip(http.call_args_list, opener.open.call_args_list, strict=True):
                    request = sent.args[0]
                    self.assertEqual((request.get_method(), request.full_url), ("POST", root + "/v1/contracts/call"))
                    self.assertEqual(signed.args[2], auth.canonical_account_request_message(
                        LITERAL, "POST", request.full_url, request.data, 123, "synthetic"))
                    bodies.append(json.loads(request.data))
                prepared, submitted = bodies
                self.assertLessEqual(set(prepared), allowed)
                self.assertEqual(prepared["payload"], call["payload"])
                self.assertEqual(submitted, {**prepared, "transaction_payload_b64": responses[0]["transaction_payload_b64"],
                    "fee_payment": responses[0]["operation_receipt"]["fee_payment"],
                    "public_key_hex": "ab" * 32, "signature_b64": signature})
                digest = console.iroha_transaction_signing_message(base64.b64decode(submitted["transaction_payload_b64"]))
                tx.assert_called_once_with("unused", signer.public_key, digest, context="detached transaction signing")
                self.assertNotEqual(http.call_args_list[0].args[2], http.call_args_list[1].args[2])

    def test_ast_check_rejects_unreviewed_fields_and_transport(self):
        auth_src, console_src, lean = [p.read_text() for p in (check.AUTH, check.CONSOLE, check.LEAN)]
        check.check(auth_src, console_src, lean)
        mutations = [
            (0, "not nonce", "False"),
            (0, "ord(char) < 0x21", "ord(char) < 0x20"),
            (0, "sha256(body)", "sha256(b'')"), (0, "pairs.sort()", "pairs.reverse()"),
            (0, 'b"*-._"', 'b"*-._&"'), (0, 'b"\\n"', 'b" "'),
            (0, "canonical_network_id_bytes(network_id) + target", "target"),
            (0, "method.upper()", "method.lower()"), (0, "token_urlsafe(12)", "token_urlsafe(1)"),
            (0, '"X-Iroha-Nonce": nonce', '"X-Iroha-Nonce": "static"'),
            (1, "data=encoded_payload,", "data=None,"),
            (1, "body=encoded_payload,", "body=b'',"),
            (1, "if path in CANONICAL_ACCOUNT_AUTH_PATHS:", "if False:"),
            (2, "line r.method r.path", "line r.path r.method"),
        ]
        for index, old, new in mutations:
            with self.subTest(changed=old):
                inputs = [auth_src, console_src, lean]
                self.assertIn(old, inputs[index])
                inputs[index] = inputs[index].replace(old, new)
                with self.assertRaises(ValueError):
                    check.check(*inputs)


if __name__ == "__main__":
    unittest.main()
