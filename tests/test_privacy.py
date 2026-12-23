"""Synthetic conformance tests for the Lean credential and signer models."""

import ast
import base64
from dataclasses import replace
import io
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock
import urllib.parse

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_client_output
import check_file_identity
import check_privacy
import current_torii_contract as transport
import iroha_canonical_request_auth as auth
import secure_client_config as config
import serve_contract_console as console
import serve_trader_ui as trader


# Exercise all policy names with a mix of case and separators.
KEYS = ("private_Key", "Secret", "mnemonic", "token", "Access-TOKEN", "Refresh.Token",
        "API Token", "ApiKey", "Authorization", "Bearer_token", "client_secret",
        "password", "passphrase")


def sanitized(directory, data):
    """Run the actual display helper without booting a DOM or loading the UI."""
    js = (ROOT / "ui" / directory / "app.js").read_text()
    snippet = js[js.index("const SENSITIVE_JSON_KEYS"):js.index("function confirmationValue(")]
    script = snippet + """
const input = JSON.parse(require("node:fs").readFileSync(0, "utf8"));
process.stdout.write(JSON.stringify(sanitizeJsonForDisplay(input)));
"""
    result = subprocess.run(["node", "-e", script], input=json.dumps(data),
                            check=True, text=True, capture_output=True)
    return json.loads(result.stdout)


def redacted_evidence(data):
    result = subprocess.run(
        ["zsh", "-f", "-c", 'source "$1/scripts/common.sh"; soraswap_redact_sensitive_text',
         "privacy-test", str(ROOT)], input=json.dumps(data),
        check=True, text=True, capture_output=True,
    )
    return json.loads(result.stdout)


def run_storage(js, helpers, scenario):
    """Run the live JS declarations on fresh in-memory local and tab storage."""
    snippets = [re.search(r"const STORAGE_KEYS = \{[^}]+\};", js).group()]
    for helper in helpers.split():
        start = js.index(f"function {helper}(")
        snippets.append(js[start:js.index("\n}", start) + 2])
    script = "\n".join(snippets) + """
const local = {}, tab = {};
function store(target) {
  return {
    setItem(key, value) { target[key] = JSON.parse(value); },
    removeItem(key) { delete target[key]; }
  };
}
const localStorage = store(local), sessionStorage = store(tab), window = { localStorage };
Date.now = () => 123456;
Math.random = () => 0.25;
function noop() {}
""" + scenario
    result = subprocess.run(["node", "-e", script], check=True, text=True, capture_output=True)
    return json.loads(result.stdout)


class PrivacyTests(unittest.TestCase):
    def test_read_projections_reject_removed_checks_and_unbounded_reads(self):
        client = (ROOT / "scripts/secure_client_config.py").read_text()
        console_source = (ROOT / "scripts/serve_contract_console.py").read_text()
        check_file_identity.check(ast.parse(client), ast.parse(console_source))
        for old, new in (
            ("metadata.st_ctime_ns", "metadata.st_mtime_ns"),
            ("identity(before) != identity(opened)", "False"),
            ("identity(opened) != identity(after)", "False"),
            ("handle.read(1_048_577)", "handle.read()"),
            ("_file_identity(opened) != _file_identity(after)", "False"),
        ):
            with self.subTest(old=old), self.assertRaises(ValueError):
                check_file_identity.check(ast.parse(client.replace(old, new)),
                                          ast.parse(console_source.replace(old, new)))

    def test_cli_projections_reject_extra_disclosure_and_relaxed_file_permissions(self):
        source = (ROOT / "scripts/secure_client_config.py").read_text()
        check_client_output.check(source)
        for old, new in (
            ("json.dumps(metadata,", "json.dumps(data,"),
            ("print(rendered_metadata)", "print(data)"),
            ('selected["account_public_key"]', 'selected["account_private_key"]'),
            ('args.command in {"inspect", "private-key-file"}', 'args.command == "inspect"'),
            ("_report_owned_file(create_owned_file(raw, family=args.family))", "print(raw)"),
            ("os.fchmod(fd, 0o600)", "os.fchmod(fd, 0o644)"),
            ("final.st_nlink != 1", "False"),
            ("final.st_size != expected_size", "False"),
            ("_check_owned_output(fd, opened, owned_path, len(content) - len(view))", "pass"),
            ("_check_owned_output(fd, opened, owned_path, len(content))", "pass"),
        ):
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.assertIn(old, source)
                check_client_output.check(source.replace(old, new))

    def test_owned_writer_failure_paths_and_diagnostics_are_pinned(self):
        source = (ROOT / "scripts/secure_client_config.py").read_text()
        start = source.index("def _check_owned_output(")
        end = source.index("def unlink_owned_file(")
        writer = source[start:end]
        first = writer.index("        if initial_path and fd >= 0:")
        second = writer.index("        if owned_path:", first)
        last = writer.index("        raise\n    finally:", second)
        initial, published = writer[first:second], writer[second:last]
        for old, new in (
            ("except (OSError, ConfigError):", "except OSError:"),
            ("current.st_ino", "opened_now.st_ino"),
            ("os.unlink(initial_path)\n            except", "pass\n            except"),
            ("unlink_owned_file(owned_path)", "os.unlink(owned_path)"),
            ("writer, fd = fd, -1", "writer = fd"),
            ("os.close(writer)", "pass"),
            ("_discard_unreported_file(owned_path)", "pass"),
            ("range(2)", "range(1)"),
            ("os.fsencode(owned_path)", "b'other'"),
            ("os.write(1, line) == len(line)", "os.write(1, line) > 0"),
            ("except (OSError, ValueError):", "except OSError:"),
            ("if not complete:", "if False:"),
            ('ConfigError("could not report generated secret file")', "ConfigError(owned_path)"),
            (initial + published, published + initial),
            ("        raise\n    finally:", "        raise ConfigError(repr(content))\n    finally:"),
            ("os.close(fd)", "pass"),
            ("os.close(fd)", "report(content)\n            os.close(fd)"),
            ('ConfigError("generated secret file identity changed")', "ConfigError(owned_path)"),
            ('ConfigError("could not write generated secret file")', "ConfigError(repr(content))"),
            ('ConfigError("could not write generated secret file")', 'ConfigError("write failed") from log(view)'),
            ("directory: str | None = None", "directory: str | None = alternate()"),
        ):
            with self.subTest(change=new), self.assertRaises(ValueError):
                self.assertIn(old, writer)
                check_client_output.check(source[:start] + writer.replace(old, new, 1) + source[end:])
        for old, new in (
            ('ConfigError("secret payload is too large")', "ConfigError(repr(raw))"),
            ("raise SystemExit(1)", "raise SystemExit(exc.__dict__)"),
        ):
            with self.subTest(change=new), self.assertRaises(ValueError):
                self.assertIn(old, source)
                check_client_output.check(source.replace(old, new))

    def test_owned_writer_rejects_shadowed_helpers(self):
        source = (ROOT / "scripts/secure_client_config.py").read_text()
        for stmt in (
            "create_owned_file = other",
            "range = other",
            "ValueError = other",
            "os.fsencode = other",
            "_report_owned_file = other",
            "_discard_unreported_file = other",
            "_check_owned_output = lambda *args: None",
            "import other as unlink_owned_file",
            "class _owned_path_for: pass",
            "identity, another = substitutes",
            "os.close = alternate",
            "tempfile.mkstemp = alternate",
            "def nested():\n    def unlink_owned_file(path): pass",
        ):
            with self.subTest(stmt=stmt), self.assertRaises(ValueError):
                check_client_output.check(source.replace('if __name__ == "__main__":',
                                                         stmt + '\nif __name__ == "__main__":'))

    def test_recursive_redaction_ignores_arbitrary_credential_subtrees(self):
        clean = {"payload": [[], {"position": 17, "owner": "example"}]}
        expected = {"payload": [[], {**clean["payload"][1], **dict.fromkeys(KEYS, "[redacted]")}]}
        for changed in ("synthetic", [{"arbitrary": {"shape": False}}]):
            data = {"payload": [[], {**clean["payload"][1], **dict.fromkeys(KEYS, changed)}]}
            for app in ("contract_console", "trader"):
                with self.subTest(app=app):
                    self.assertEqual(sanitized(app, data), clean)
            self.assertEqual(console.redact_request_payload(data), expected)
            self.assertEqual(redacted_evidence(data), expected)

    def test_request_guard_treats_only_null_and_empty_text_as_absent(self):
        for name in KEYS:
            for value in (0, False, [], {}, [None], " ", "synthetic", {"a": "b"}):
                self.assertIsNotNone(console.explicit_sensitive_key_error({"x": [[{name: value}]]}))
            for value in (None, ""):
                self.assertIsNone(console.explicit_sensitive_key_error({"x": [[{name: value}]]}))

    def test_non_ascii_decorations_are_filtered_only_for_key_classification(self):
        # Letters and numbers outside ASCII previously survived Python's
        # isalnum filter. Lowercase before stripping, including expansions.
        names = [separator.join(key) for key in KEYS for separator in ("界", "３", "é", "•")]
        names += ["PRİVATE_KEY", "private_key", "private界key"]
        public = {"allocation": "私のToken_３", "PrivateKeyId": "public", "token2": "second",
                  "asset_番号": "Token", "公開鍵": "key", "account_public_key": "id"}
        clean = {"payload": [public]}
        data = {"payload": [{**public, **dict.fromkeys(names, {"items": ["synthetic"]})}]}
        expected = {"payload": [{**public, **dict.fromkeys(names, "[redacted]")}]}
        self.assertIsNone(console.explicit_sensitive_key_error(clean))
        self.assertFalse(console.contains_sensitive_diagnostic_value(clean))
        for name in names:
            with self.subTest(name=name):
                self.assertIsNotNone(console.explicit_sensitive_key_error({name: False}))
                self.assertIsNone(console.explicit_sensitive_key_error({name: ""}))
        self.assertTrue(console.contains_sensitive_diagnostic_value(data))
        self.assertEqual(console.redact_request_payload(data), expected)
        self.assertEqual(redacted_evidence(data), expected)
        for directory in ("contract_console", "trader"):
            self.assertEqual(sanitized(directory, data), clean)
        with self.assertRaises(OSError):
            console.reject_upstream_credential_echo("synthetic", basic_auth=None, request_payload=data)
        encoded = urllib.parse.quote("private界key")
        self.assertEqual(console.redact_access_log_message(f"/?{encoded}=synthetic&token2=public"),
                         f"/?{encoded}=[redacted]&token2=public")

    def test_normalization_projection_rejects_drift_in_each_runtime(self):
        source = (ROOT / "scripts/serve_contract_console.py").read_text()
        common = (ROOT / "scripts/common.sh").read_text().split("soraswap_redact_sensitive_text() {", 1)[1]
        evidence = common.split("python3 -c '", 1)[1].split("\n' ", 1)[0]
        check_privacy.check_key_policy(ast.parse(source), ast.parse(evidence))
        for old, new in (
            ('re.sub(r"[^a-z0-9]", "", str(key).lower())', '"".join(c for c in str(key).lower() if c.isalnum())'),
            ("return _normalized_request_key(key) in", "return str(key) in"),
            ("normalized = _normalized_request_key(key)", "normalized = str(key)"),
            ("if sensitive_request_key(key) and entry not in", "if False and entry not in"),
        ):
            self.assertIn(old, source)
            with self.subTest(old=old), self.assertRaises(ValueError):
                check_privacy.check_key_policy(ast.parse(source.replace(old, new)), ast.parse(evidence))
        with self.assertRaises(ValueError):
            check_privacy.check_key_policy(ast.parse(source), ast.parse(evidence.replace("[^a-z0-9]", "[^a-z]")))
        for directory, check in (("contract_console", check_privacy.console_storage),
                                 ("trader", check_privacy.trader_storage)):
            js = (ROOT / "ui" / directory / "app.js").read_text()
            check(js)
            for old, new in (("[^a-z0-9]/g", "[^a-z0-9]/"), ("String(key).toLowerCase()", "String(key)"),
                             ("!isSensitiveJsonKey(key)", "true")):
                with self.subTest(directory=directory, old=old), self.assertRaises(ValueError):
                    check(js.replace(old, new))

    def test_signing_strings_release_length_in_proxy_summary(self):
        for name in ("signature_b64", "native_proof_b64", "destinationProofB64", "transaction_payload_b64",
                     "signature界B64", "native３ProofB64", "destinationéProofB64", "transaction界payloadB64"):
            for value in ("aaaa", "bbbb"):
                self.assertEqual(console.redact_request_payload({name: value}), {name: "[omitted-base64:4]"})
            self.assertEqual(console.redact_request_payload({name: [{"secret": 0}]}),
                             {name: [{"secret": "[redacted]"}]})

    def test_pending_tab_storage_retains_only_scoped_unresolved_receipts(self):
        js = (ROOT / "ui/trader/app.js").read_text()
        helpers = js[js.index("function tradeScope()"):js.index("function renderTradeResult()")]
        script = helpers + """
const state = { currentEnvironment: { name: "dev", chain_fingerprint: { chain: "chain" },
                                     torii_url: "https://example.invalid" }, tradeSessions: new Map() };
function currentAuthority() { return "alice"; }
const PENDING_TRADES_KEY = "test";
let buffer;
const sessionStorage = {
  setItem(_, text) { buffer = JSON.parse(text); },
  removeItem(_) { buffer = null; },
};
const unresolved = { label: "swap", attempted: false, startedAtMs: 123456,
                     request: { private_key: "synthetic" }, note: "not persisted",
                     error: "not persisted", signature_b64: "not persisted" };
state.tradeSessions.set(tradeScope(), { scope: tradeScope(),
    receipts: [unresolved, { hash: "done", label: "swap", outcome: { kind: "Applied" } }] });
persistPendingTrades();
const beforeHash = buffer;
unresolved.hash = "abc";
persistPendingTrades();
const withHash = buffer;
unresolved.outcome = { kind: "Applied" };
persistPendingTrades();
process.stdout.write(JSON.stringify([beforeHash, withHash, buffer]));
"""
        result = subprocess.run(["node", "-e", script], check=True, text=True, capture_output=True)
        scope = '["dev","chain","https://example.invalid","alice"]'
        self.assertEqual(json.loads(result.stdout), [
            [{"scope": scope, "receipt": {"label": "swap", "startedAtMs": 123456}}],
            [{"scope": scope, "receipt": {"hash": "abc", "label": "swap"}}],
            None,
        ])

    def test_console_history_writes_and_clear(self):
        js = (ROOT / "ui/contract_console/app.js").read_text()
        policy = js[js.index("const SENSITIVE_JSON_KEYS"):js.index("function isSensitiveJsonKey(")]
        result = run_storage(js, """
            saveStorage persistLocalState defaultBridgeBookmarks normalizeHexIdentifier
            requestEnvironmentName newCallAttempt recordRecentRequest recordRequestFromResult
            isSensitiveJsonKey truncateText summarizeJsonValue buildRequestMetadataSnapshot
            addUniqueValue extractBridgeBookmarkSnapshot applyBridgeBookmarksSnapshot
            upsertBookmarkForEnvironment rememberProofLookup enqueueTransactionTracking
            updateTrackedStatus clearLocalHistory clearOperatorState
        """, policy + "const names = " + json.dumps(KEYS) + ";" + """
const BRIDGE_CONTRACT_KEY = "bridge", requestStatus = {};
const renderTransactionTracker = noop, renderEntrypointMeta = noop, clearInvocationDraft = noop,
      renderBridgeWorkspace = noop, renderBridgeBookmarks = noop, renderProofLookupHistory = noop,
      renderProofLookupResults = noop, setBanner = noop, stopTransactionPolling = noop,
      transactionPollTimeoutMs = () => 123, pollTransactionStatus = async () => {};
const state = { currentEnvironment: { name: "dev" } };
function run(secret, amount) {
  state.local = { recentRequests: [], transactionStatuses: {}, bridgeBookmarks: defaultBridgeBookmarks(),
                  proofLookups: [] };
  const hidden = Object.fromEntries(names.map(k => [k, secret]));
  const preview = { ...hidden, environment: "dev", authority: "public", gas_limit: 100,
    contract_address: "bridge", entrypoint: "send", payload: { ...hidden, route: "route",
    amount, nested: { private_key: "sensitive" }, array: [hidden, hidden],
    a: 1, b: 2, c: 3, d: 4, excess: "beyond limit" } };
  const record = newCallAttempt("scope", BRIDGE_CONTRACT_KEY, preview);
  recordRecentRequest(record);
  const before = structuredClone(local);
  recordRequestFromResult(record, preview, "ab".repeat(32), true);
  rememberProofLookup("01", ["bundle"]);
  const after = structuredClone(local);
  clearOperatorState();
  return [before, after, structuredClone(local)];
}
process.stdout.write(JSON.stringify([run("sensitive", 5), run([{arbitrary: true}], 5), run("sensitive", 6)]));
""")
        first, changed, public_change = result
        self.assertEqual(first, changed)
        self.assertNotEqual(first, public_change)
        self.assertNotIn("sensitive", json.dumps(result))
        before, after, cleared = first
        prefix = "soraswap.contractConsole."
        empty = {prefix + "recentRequests.v1": [], prefix + "transactionStatuses.v1": {},
                 prefix + "bridgeBookmarks.v1": dict.fromkeys(("assetKeys", "routes", "transfers", "messageIds"), []),
                 prefix + "proofLookups.v1": []}
        self.assertEqual(cleared, empty)
        self.assertEqual(set(before), set(empty))
        self.assertEqual(set(after), set(empty))
        self.assertNotIn("route", json.dumps(before[prefix + "recentRequests.v1"]))
        self.assertTrue(all(after.values()))
        metadata = after[prefix + "recentRequests.v1"][0]["requestMetadata"]
        self.assertEqual(metadata["topLevelKeys"], ["environment", "authority", "gas_limit", "contract_address",
                                                   "entrypoint", "payload"])
        self.assertEqual(metadata["preview"]["payload"], {
            "route": "route", "amount": 5, "nested": "{...}", "array": "[2 item(s)]",
            "a": 1, "b": 2, "c": 3, "d": 4,
        })

    def test_trader_preferences_and_tab_clear(self):
        js = (ROOT / "ui/trader/app.js").read_text()
        key = re.search(r'const PENDING_TRADES_KEY = "[^"]+";', js).group()
        toggle = js[js.index('liveToggle.addEventListener("click"'):js.index('window.addEventListener("beforeunload"')]
        before, after = run_storage(js, """
            saveStorage clearStorage currentAuthority rememberAuthority applyEnvironment
            clearTraderState persistPendingTrades tradeScope
        """, key + """
const authorityInput = {}, environmentSelect = {}, statusBanner = {};
const resolveRouterContract = noop, synchronizeWorkspaceIdentity = noop, renderDeploymentSummary = noop,
      syncTradeControls = noop, stopLiveInfrastructure = noop, cancelTradeStatusChecks = noop,
      renderWorkspace = noop, ensureLiveFollow = noop, renderLiveStatus = noop, setBanner = noop;
const state = { environments: [{ name: "dev", signer: { authority: "public", private_key: "secret" } }],
                local: { authorityByEnvironment: {} }, tradeSessions: new Map(), liveModeEnabled: true };
const liveToggle = { addEventListener(_, fn) { fn(); } };
applyEnvironment("dev");
rememberAuthority();
state.tradeSessions.set(tradeScope(), { scope: tradeScope(),
    receipts: [{ hash: "01", label: "swap", request: { token: "secret" } }] });
persistPendingTrades();
""" + toggle + """
const before = structuredClone([local, tab]);
clearTraderState();
process.stdout.write(JSON.stringify([before, [local, tab]]));
""")
        self.assertEqual(before[0], {"soraswap.trader.authorityByEnvironment.v1": {"dev": "public"},
                                    "soraswap.trader.selectedEnvironment.v1": "dev",
                                    "soraswap.trader.liveModeEnabled.v1": False})
        self.assertEqual(before[1], {"soraswap.trader.pendingTrades.v1": [
            {"scope": '["dev",null,null,"public"]', "receipt": {"hash": "01", "label": "swap"}}]})
        self.assertEqual(after, [{}, {}])

    def test_storage_projection_detects_changed_keys_values_and_filters(self):
        for directory, check, changes in (
            ("contract_console", check_privacy.console_storage, (
                ("soraswap.contractConsole.recentRequests.v1", "changed.key"),
                ("STORAGE_KEYS.recentRequests, state.local.recentRequests", "STORAGE_KEYS.recentRequests, state"),
                ("preview: summarizeJsonValue(requestPayload)", "preview: requestPayload"),
                ("!isSensitiveJsonKey(key)", "true"),
                ("payload.asset_key", "payload.private_key"),
                ("state.local.proofLookups = [];", "state.local.proofLookups = [{}];"),
            )),
            ("trader", check_privacy.trader_storage, (
                ("soraswap.trader.pendingTrades.v1", "changed.key"),
                ("STORAGE_KEYS.liveModeEnabled, state.liveModeEnabled", "STORAGE_KEYS.liveModeEnabled, state.local"),
                ("sessionStorage.removeItem(PENDING_TRADES_KEY)", "sessionStorage.removeItem('other')"),
                ("{ hash, label } :", "{ hash, label, request } :"),
                ("Object.values(STORAGE_KEYS).map(clearStorage)", "[]"),
            )),
        ):
            js = (ROOT / "ui" / directory / "app.js").read_text()
            baseline = check(js)
            for old, new in changes + (("", "localStorage.setItem('extra', raw);"),):
                with self.subTest(directory=directory, old=old):
                    edited = js.replace(old, new) if old else js + new
                    try:
                        actual = check(edited)
                    except ValueError:
                        continue
                    self.assertNotEqual(baseline, actual)

    def test_native_authorization_exemption_is_scoped_to_evidence(self):
        policy = {"kind": "Permission", "value": "CanSwap"}
        data = {"code_hash": "a", "abi_hash": "b", "compiler_fingerprint": "c",
                "permissions": [{"name": "CanSwap"}],
                "entrypoints": [{"name": "swap", "authorization": policy}]}
        self.assertEqual(redacted_evidence(data), data)
        self.assertEqual(redacted_evidence({"authorization": policy}), {"authorization": "[redacted]"})
        self.assertIsNotNone(console.explicit_sensitive_key_error(data))
        self.assertEqual(console.redact_request_payload(data)["entrypoints"][0]["authorization"], "[redacted]")
        self.assertFalse(console.contains_sensitive_diagnostic_value(data))
        data["entrypoints"][0]["authoriz界ation"] = policy
        self.assertTrue(console.contains_sensitive_diagnostic_value(data))
        self.assertEqual(redacted_evidence(data)["entrypoints"][0],
                         {"name": "swap", "authorization": policy, "authoriz界ation": "[redacted]"})

    def test_suppression_of_all_four_exact_token_encodings(self):
        token = 'synthetic?/"credential'
        account = {"account": {"private_key": token}}
        for encoded in (token, urllib.parse.quote(token, safe=""), json.dumps(token)[1:-1],
                        base64.b64encode(token.encode()).decode()):
            text = "prefix-" + encoded + "-suffix"
            with self.assertRaises(config.ConfigError):
                config.assert_output_has_no_credentials(text.encode(), account, secret_files=[])
            with self.assertRaises(OSError):
                console.reject_upstream_credential_echo(text, basic_auth=None,
                    request_payload={"nested": [{"private_key": token}]})
        config.assert_output_has_no_credentials(b"clean", account, secret_files=[])

    def test_bound_signer_for_every_availability_pattern(self):
        for configured, sk, pk, authority, network, matches, same_env in itertools.product([False, True], repeat=7):
            signer = console.SignerBinding(
                environment="local", config_path=Path("fixture") if configured else None,
                authority="alice" if authority else None, torii_url=None,
                network_id="network" if network else None, private_key="key" if sk else None,
                public_key="public" if pk else None, basic_auth=None, warnings=[])
            args = {"authority": "alice" if matches else "bob",
                    "environment": signer.environment if same_env else "production"}
            if all((configured, sk, pk, authority, network, matches, same_env)):
                console.require_bound_request_signer(signer, **args)
            else:
                with self.assertRaises(ValueError):
                    console.require_bound_request_signer(signer, **args)

    def test_signer_representation_omits_credentials(self):
        signer = console.SignerBinding(
            environment="local", config_path=Path("fixture"), authority="alice",
            torii_url=None, network_id="network", private_key="private-fixture",
            public_key="public", basic_auth=("login-fixture", "password-fixture"), warnings=[])
        for formatted in (str(signer), repr(signer), repr({"local": signer})):
            self.assertNotIn("fixture", formatted)

    def test_native_key_and_draft_guards_cannot_be_omitted(self):
        source = (ROOT / "scripts/serve_contract_console.py").read_text()
        console_source = ast.parse(source)
        rust = (ROOT / "tools/contract_deploy/src/call_intent.rs").read_text()
        check_privacy.native_checks(console_source, rust)
        for step in ("authority.bind_signer_key(signer)?;", "call.fee_payment.validate()?;",
                     "authority == account", "digest == call.signing_message_hex",
                     "verify_payload(&builder.encode_payload(), &prepared)?;", "local == prepared",
                     "u32::from_le_bytes(length)", "source.read_exact(&mut input)?;",
                     ".take(MAX_PAYLOAD as u64 + 1)", "payload.len() <= MAX_PAYLOAD",
                     "verified_call_json(config.network_id,", "network_id: network.to_string(),",
                     "TransactionBuilder::new(config.network_id,",
                     "builder.set_ttl(Duration::from_millis(ttl));"):
            with self.subTest(step=step), self.assertRaises(ValueError):
                check_privacy.native_checks(console_source, rust.replace(step, ""))
        for old, new in [
            ('verified["network_id"] != signer.network_id', 'False'),
            ('+ encoded + payload', '+ encoded + payload[:-1]'),
            ('len(encoded).to_bytes(4, "little")', 'len(encoded).to_bytes(4, "big")'),
            ('prepared.get("transaction_payload_b64")', 'request.get("transaction_payload_b64")'),
            ('input=verifier_input', 'input=encoded'),
            ('json.loads(result.stdout.decode("utf-8"), object_pairs_hook=_unique_request_fields)',
             'json.loads(result.stdout)'),
            ('stderr=subprocess.DEVNULL', 'stderr=subprocess.PIPE'),
            ('"prepared call failed native intent verification"', 'result.stderr'),
            ('if result.returncode:', 'if result.returncode == 1:'),
            ('set(verified) != {"network_id", "tx_hash_hex"}', 'False'),
            ('verified["tx_hash_hex"]', 'request["tx_hash_hex"]'),
        ]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                check_privacy.native_checks(ast.parse(source.replace(old, new)), rust)
        with self.assertRaises(ValueError):
            check_privacy.native_checks(console_source, rust.replace(
                "let digest =", "builder.set_creation_time(Duration::from_millis(0)); let digest ="))

    def test_transaction_digest_and_decoding_must_match(self):
        source = (ROOT / "scripts/serve_contract_console.py").read_text()
        for step in ("digest[-1] |= 1", "transaction_payload, digest_size=32",
                     '"signing_message": signing_message,'):
            with self.subTest(step=step), self.assertRaises(ValueError):
                check_privacy.detached_checks(ast.parse(source.replace(step, "")))

    def test_signing_invocation_passes_two_unlinked_private_files(self):
        # The subprocess is intercepted. Neither OpenSSL nor a network is used.
        message = b"synthetic-message"
        def inspect(command, *, pass_fds, close_fds, **_):
            key_fd, message_fd = pass_fds
            self.assertTrue(close_fds)
            self.assertEqual(command, ["tool", "pkeyutl", "-sign", "-rawin",
                "-inkey", f"/dev/fd/{key_fd}", "-keyform", "DER", "-in", f"/dev/fd/{message_fd}"])
            for fd in pass_fds:
                metadata = os.fstat(fd)
                self.assertEqual(stat.S_IMODE(metadata.st_mode), 0o600)
                self.assertEqual(metadata.st_nlink, 0)
            self.assertTrue(os.read(key_fd, 128).endswith(bytes.fromhex("ab" * 32)))
            self.assertEqual(os.read(message_fd, 128), message)
            return subprocess.CompletedProcess(command, 0, b"x" * 64)

        with mock.patch.object(auth.shutil, "which", return_value="tool"), \
                mock.patch.object(auth.subprocess, "run", side_effect=inspect), \
                mock.patch.object(auth, "verify_ed25519_signature_b64", return_value=False):
            with self.assertRaisesRegex(ValueError, "signing pair"):
                auth.sign_ed25519_message("802620" + "ab" * 32, None, message, context="test")

    @unittest.skipUnless(shutil.which("openssl"), "requires local OpenSSL")
    def test_openssl_anonymous_input_round_trip(self):
        # This fixed synthetic seed is public. No client configuration is read.
        private = "802620" + bytes(range(32)).hex()
        public = "ed0120" + "03a107bff3ce10be1d70dd18e74bc09967e4d6309ba50d5f1ddc8664125531b8"
        message = b"SoraSwap offline fixture, not a transaction"
        signature = auth.sign_ed25519_message(private, public, message, context="fixture")
        self.assertTrue(auth.verify_ed25519_signature_b64(public, message, signature))
        self.assertFalse(auth.verify_ed25519_signature_b64(public, message + b"x", signature))

    def test_extraction_classifies_by_input_and_rejects_unsupported_code(self):
        def project(expr):
            return list(check_privacy.projection(ast.parse(expr, mode="eval").body))

        self.assertEqual(project('{"public": signer.private_key}'), ['("public", .privateKey)'])
        self.assertEqual(project('{"public": signer.basic_auth}'), ['("public", .credentials)'])
        with self.assertRaises(ValueError):
            project('{"public": new_encoding(signer.private_key)}')
        with self.assertRaises(ValueError):
            check_privacy.guard(ast.parse("user_defined()", mode="eval").body)


class SigningRouteTests(unittest.TestCase):
    def setUp(self):
        self.url = "https://fixture.invalid"
        self.signer = console.SignerBinding(
            environment="local", config_path=Path("fixture"), authority="alice",
            torii_url=self.url, network_id="network", private_key="unused",
            public_key="public", basic_auth=None, warnings=[])
        self.http = self.enterContext(mock.patch.object(console, "canonical_account_request_headers"))
        self.transaction = self.enterContext(mock.patch.object(console, "sign_transaction_message_ed25519"))
        self.opener = self.enterContext(mock.patch.object(console.urllib.request, "build_opener"))

    def tearDown(self):
        self.http.assert_not_called()
        self.transaction.assert_not_called()
        self.opener.assert_not_called()

    def test_browser_rejects_ambiguous_selectors_and_duplicate_json_fields(self):
        def parse(raw):
            headers = {"Content-Type": "application/json", "Content-Length": str(len(raw))}
            return console.parse_request_body(SimpleNamespace(headers=headers, rfile=io.BytesIO(raw)))

        self.assertEqual(parse(b'{"environment":"local"}'), {"environment": "local"})
        for field in ["environment", "authority"]:
            for bad in [None, 0, False, [], {}, "", " alice", "alice "]:
                with self.subTest(field=field, bad=bad), self.assertRaises(ValueError):
                    parse(json.dumps({field: bad}).encode())
        for raw in [br'{"authority":"bob","auth\u006frity":"alice"}',
                    b'{"environment":"testnet","environment":"local"}',
                    b'{"payload":{"amount":"1","amount":"2"}}']:
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, "duplicate field"):
                parse(raw)

    def test_browser_and_trader_stop_before_dispatch_on_mismatch(self):
        env = {"torii_url": self.url, "mutation_policy": {"allowed": True}}
        state = mock.Mock()
        state.resolve_environment.return_value = env, self.signer
        state.resolve_contract.return_value = env, {"contract_address": "fixture"}, self.signer
        for cls, extra in [(console.ContractConsoleHandler, "/api/bridge/inspect"),
                           (trader.TraderUiHandler, "/api/view/batch")]:
            for path, field in itertools.product(["/api/view", "/api/call", extra], ["authority", "environment"]):
                handler = object.__new__(cls)
                handler.server = SimpleNamespace(state=state)
                handler.path = path
                payload = dict(authority="alice", environment="local", contract_address="fixture",
                               entrypoint="run", items=[{}])
                payload[field] = "other"
                raw = json.dumps(payload).encode()
                handler.headers = {"Content-Type": "application/json", "Content-Length": str(len(raw))}
                handler.rfile = io.BytesIO(raw)
                with self.subTest(cls=cls, path=path, field=field), mock.patch.object(
                    console, "json_response"
                ) as reply, mock.patch.object(console, "execute_detached_contract_call") as submit:
                    handler.do_POST()
                    self.assertEqual(reply.call_args.args[1], 400)
                    self.assertIn(field, reply.call_args.args[2]["error"])
                    submit.assert_not_called()

    def test_canonical_routes_require_exact_payload_signer(self):
        for path in console.CANONICAL_ACCOUNT_AUTH_PATHS:
            for signer, environment, payload in [
                    (self.signer, "local", {}), (self.signer, "local", {"authority": "bob"}),
                    (self.signer, None, {"authority": "alice"}),
                    (self.signer, "production", {"authority": "alice"}),
                    (replace(self.signer, config_path=None), "local", {"authority": "alice"}),
                    (replace(self.signer, authority=None), "local", {"authority": None})]:
                with self.subTest(path=path, env=environment, payload=payload), self.assertRaises(ValueError):
                    console.proxy_torii_request(self.url, path, method="POST", payload=payload,
                        query=None, basic_auth=None, timeout=1, environment=environment,
                        canonical_signer=signer)

    def test_detached_rechecks_actual_authority_after_local_verification(self):
        upstream = mock.Mock(return_value={"ok": True, "response_json": {}})
        for env, name in [("testnet", "alice"), ("local", "bob")]:
            result = console.execute_detached_contract_call(
                upstream, environment=env, signer=self.signer, torii_url=self.url,
                request_payload={"authority": name}, timeout=1, estimate_gas=True)
            self.assertFalse(result["ok"])
            upstream.assert_not_called()

        def changed(*args):
            args[3]["authority"] = "bob"
            return "0" * 64

        with mock.patch.object(console, "verify_local_call_intent", side_effect=changed), mock.patch.object(
            console, "validate_contract_call_response", return_value={"signing_message": b"x" * 32}
        ):
            result = console.execute_detached_contract_call(
                upstream, environment="local", signer=self.signer, torii_url=self.url,
                request_payload={"authority": "alice"}, timeout=1)
        self.assertFalse(result["ok"])
        self.assertIn("authority", result["error"])
        upstream.assert_called_once()

    def test_native_verifier_requires_resolved_network_before_signing(self):
        network = "hash:" + "AB" * 32 + "#B99E"
        other = "hash:" + "CD" * 32 + "#2A02"
        signer = replace(self.signer, network_id=network)
        tx = "ab" * 32
        reply = {"network_id": network, "tx_hash_hex": tx}
        prepared = {
            "stable": {"fee_payment": {}, "code_hash_hex": "af" * 32, "payload_digest_hex": "bb" * 32},
            "creation_time_ms": 12345, "signing_message": b"x" * 32, "transaction_payload_b64": "AP8K",
        }
        with mock.patch.object(console.shutil, "which", return_value="helper"), mock.patch.dict(
            os.environ, SORASWAP_CONTRACT_DEPLOY_BIN="helper"
        ), mock.patch.object(
            console.subprocess, "run"
        ) as native, mock.patch.object(console, "validate_contract_call_response", return_value=prepared):
            native.return_value = subprocess.CompletedProcess([], 0, (json.dumps(reply) + "\n").encode())
            self.assertEqual(console.verify_local_call_intent(
                ROOT, "local", signer, {"authority": "alice"}, prepared, Path("fixture.to")), tx)
            self.assertEqual(native.call_args.args[0], [
                "helper", "verify-call", "--config", "fixture", "--artifact", "fixture.to"])
            frame = native.call_args.kwargs["input"]
            split = 4 + int.from_bytes(frame[:4], "little")
            self.assertNotIn("network_id", json.loads(frame[4:split]))
            self.assertEqual(frame[split:], b"\x00\xff\n")
            self.assertEqual(native.call_args.kwargs["stderr"], subprocess.DEVNULL)
            self.assertEqual(native.call_args.kwargs["stdout"], subprocess.PIPE)
            for bad in [None, "", "AB==", "AA", "AP8K\n"]:
                with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "transaction_payload_b64"):
                    console.verify_local_call_intent(ROOT, "local", signer, {"authority": "alice"},
                        {**prepared, "transaction_payload_b64": bad}, Path("fixture.to"))
            with self.assertRaisesRegex(ValueError, "call intent exceeds"):
                console.verify_local_call_intent(ROOT, "local", signer, {"payload": "x" * (2 * 1024 * 1024)},
                    prepared, Path("fixture.to"))
            native.assert_called_once()
            for code, output in [(1, b"\xffsynthetic-secret"), (-9, json.dumps(reply).encode()),
                                 (0, b"\xffsynthetic-secret")]:
                native.return_value = subprocess.CompletedProcess([], code, output, b"unlabelled-secret")
                upstream = mock.Mock(return_value={"ok": True, "response_json": {}})
                with self.subTest(code=code), mock.patch.object(console, "sign_transaction_message_ed25519") as sign:
                    result = console.execute_detached_contract_call(
                        upstream, environment="local", signer=signer, torii_url=self.url,
                        request_payload={"authority": "alice"}, timeout=1, artifact=Path("fixture.to"))
                    self.assertEqual(result["error"], "prepared call failed native intent verification"
                                     if code else "native call verifier returned invalid JSON")
                    self.assertNotIn("secret", json.dumps(result))
                    sign.assert_not_called()
                    upstream.assert_called_once()
            for response in [
                tx, json.dumps(tx), "[]", "{}", json.dumps({"tx_hash_hex": tx}),
                json.dumps({"network_id": network}), json.dumps({**reply, "extra": 0}),
                json.dumps({**reply, "network_id": other}), json.dumps({**reply, "network_id": None}),
                json.dumps({**reply, "network_id": network.lower()}),
                json.dumps({**reply, "tx_hash_hex": "00" * 32}), json.dumps({**reply, "tx_hash_hex": tx.upper()}),
                '{"network_id":"' + other + '",' + json.dumps(reply)[1:],
                '{"tx_hash_hex":"' + "bb" * 32 + '",' + json.dumps(reply)[1:],
            ]:
                with self.subTest(response=response):
                    native.reset_mock()
                    native.return_value = subprocess.CompletedProcess([], 0, response.encode())
                    upstream = mock.Mock(return_value={"ok": True, "response_json": {}})
                    result = console.execute_detached_contract_call(
                        upstream, environment="local", signer=signer, torii_url=self.url,
                        request_payload={"authority": "alice"}, timeout=1, artifact=Path("fixture.to"))
                    self.assertFalse(result["ok"])
                    self.assertEqual(result["error_code"], "contract_call_detached_signing_failed")
                    if response == json.dumps({**reply, "network_id": other}):
                        self.assertIn("network differs", result["error"])
                    native.assert_called_once()
                    upstream.assert_called_once()

    def test_shell_binds_stdin_cli_config_and_origin(self):
        request = {"authority": "alice", "contract_address": "fixture", "entrypoint": "run", "gas_limit": 1}
        argv = ["transport", "--config", "fixture", "--authority", "alice", "--environment", "local",
                "--torii-url", self.url, "view"]
        for body, signer in [({**request, "authority": "bob"}, self.signer),
                             (request, replace(self.signer, authority="other")),
                             (request, replace(self.signer, environment="testnet")),
                             (request, replace(self.signer, torii_url="https://other.invalid"))]:
            stdin = SimpleNamespace(buffer=io.BytesIO(json.dumps(body).encode()))
            with mock.patch.object(sys, "stdin", stdin), mock.patch.object(sys, "argv", argv), mock.patch.object(
                transport, "load_signer_binding", return_value=signer
            ), mock.patch.object(transport, "_execute_once") as send:
                with self.assertRaises(transport.ContractTransportError):
                    transport.main()
                send.assert_not_called()

    def test_source_checker_rejects_bypasses(self):
        files = ["serve_contract_console.py", "serve_trader_ui.py", "current_torii_contract.py", "common.sh"]
        sources = [(ROOT / "scripts" / f).read_text() for f in files]
        for index, old, new in [
            (0, "object_pairs_hook=_unique_request_fields", "object_pairs_hook=dict"),
            (0, "authority = derived_authority", "authority = authority_override"),
            (0, "if authority_override != derived_authority:", "if False:"),
            (0, "authority=payload.get(\"authority\")", "authority=signer.authority"),
            (0, "require_bound_payload_signer(canonical_signer, environment, payload)", "pass"),
            (0, "require_bound_payload_signer(signer, environment, request_payload)", "pass"),
            (0, "self.require_mutations_allowed(env_record)", "pass"),
            (1, 'body.get("authority", signer.authority)', "signer.authority"),
            (1, "contract_console.require_bound_request_signer(", "skip("),
            (1, "canonical_signer=signer,", "canonical_signer=other,"),
            (2, 'request.get("authority") != authority', "False"),
            (2, "authority=args.authority", "authority=signer.authority"),
            (2, "signer.torii_url is None or", "False or"),
            (3, '--environment "$environment"', '--environment "local"'),
        ]:
            with self.subTest(old=old):
                changed = sources.copy()
                self.assertIn(old, changed[index])
                changed[index] = changed[index].replace(old, new)
                console_ast, trader_ast, shell_ast = map(ast.parse, changed[:3])
                with self.assertRaises(ValueError):
                    check_privacy.signer_routes(console_ast, trader_ast, shell_ast, changed[3])
                    check_privacy.detached_checks(console_ast)


class SigningFileTests(unittest.TestCase):
    def setUp(self):
        # Resolve the platform's temporary directory before observing writes.
        tempfile.gettempdir()
        self.inputs = [b"fixture-one", b"fixture-two"]
        self.handles = []
        self.create = tempfile.TemporaryFile
        self.real_run = subprocess.run
        self.enterContext(mock.patch.object(auth.shutil, "which", return_value="stub"))
        self.run_child = self.enterContext(mock.patch.object(auth.subprocess, "run"))
        self.files = self.enterContext(mock.patch.object(auth.tempfile, "TemporaryFile", side_effect=self.open))

    def open(self, **kwargs):
        handle = self.create(**kwargs)
        self.handles.append(handle)
        return handle

    def invoke(self):
        return auth._run_openssl_pkeyutl(["/dev/fd/{fd0}", "/dev/fd/{fd1}"], self.inputs)

    def assert_closed(self, count):
        self.assertEqual(len(self.handles), count)
        self.assertTrue(all(handle.closed for handle in self.handles))

    def test_anonymous_short_writes_are_rewound_and_passed_in_order(self):
        write = os.write
        chunks = []

        def short_write(fd, view):
            metadata = os.fstat(fd)
            self.assertGreater(fd, 2)
            self.assertFalse(os.get_inheritable(fd))
            self.assertTrue(stat.S_ISREG(metadata.st_mode))
            self.assertEqual(stat.S_IMODE(metadata.st_mode), 0o600)
            self.assertEqual(metadata.st_uid, os.geteuid())
            self.assertEqual(metadata.st_nlink, 0)
            self.assertEqual(metadata.st_size, os.lseek(fd, 0, os.SEEK_CUR))
            chunks.append(bytes(view[:3]))
            return write(fd, view[:3])

        def read_inputs(command, **options):
            self.assertEqual(options["pass_fds"], tuple(h.fileno() for h in self.handles))
            self.assertTrue(options["close_fds"])
            # Exercise /dev/fd in an actual child, with no OpenSSL or real keys.
            reader = "import sys; sys.stdout.buffer.write(b'|'.join(open(p, 'rb').read() for p in sys.argv[1:]))"
            return self.real_run([sys.executable, "-I", "-c", reader, *command[2:]], **options)

        self.run_child.side_effect = read_inputs
        with mock.patch.object(auth.os, "write", side_effect=short_write):
            result = self.invoke()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, b"|".join(self.inputs))
        self.assertEqual(b"".join(chunks), b"".join(self.inputs))
        self.assertGreater(len(chunks), len(self.inputs))
        self.assert_closed(2)

    def test_second_open_failure_closes_first_input(self):
        def second_fails(**kwargs):
            if self.handles:
                raise OSError("no second file")
            return self.open(**kwargs)

        self.files.side_effect = second_fails
        with self.assertRaisesRegex(OSError, "no second file"):
            self.invoke()
        self.run_child.assert_not_called()
        self.assert_closed(1)

    def test_linked_file_is_rejected_before_any_write(self):
        self.create = tempfile.NamedTemporaryFile
        with mock.patch.object(auth.os, "write") as write:
            with self.assertRaisesRegex(OSError, "unsafe"):
                self.invoke()
        write.assert_not_called()
        self.run_child.assert_not_called()
        self.assert_closed(1)

    def test_insecure_partial_write_stops_before_retry(self):
        write = os.write

        def change_mode(fd, view):
            n = write(fd, view[:1])
            os.fchmod(fd, 0o640)
            return n

        with mock.patch.object(auth.os, "write", side_effect=change_mode) as observed:
            with self.assertRaisesRegex(OSError, "unsafe"):
                self.invoke()
        observed.assert_called_once()
        self.run_child.assert_not_called()
        self.assert_closed(1)

    def test_final_size_check_rejects_truncation(self):
        write = os.write

        def truncate(fd, view):
            n = write(fd, view)
            os.ftruncate(fd, 0)
            return n

        with mock.patch.object(auth.os, "write", side_effect=truncate):
            with self.assertRaisesRegex(OSError, "unsafe"):
                self.invoke()
        self.run_child.assert_not_called()
        self.assert_closed(1)

    def test_child_timeout_closes_all_inputs(self):
        self.run_child.side_effect = subprocess.TimeoutExpired("stub", 10)
        with self.assertRaisesRegex(ValueError, "failed to execute"):
            self.invoke()
        self.assert_closed(2)

    def test_staging_extractor_rejects_changed_scope_or_order(self):
        source = (ROOT / "scripts/iroha_canonical_request_auth.py").read_text()
        expected = check_privacy.signing_command(ast.parse(source))
        for old, new in (
            ("files.enter_context(", "("),
            ("_check_signing_input(fd, offset)", "pass"),
            ("_check_signing_input(fd, len(view))", "pass"),
            ("view[offset:]", "view"),
            ("os.lseek(fd, 0, os.SEEK_SET)", "pass"),
            ("pass_fds=tuple(descriptors)", "pass_fds=()"),
        ):
            with self.subTest(changed=old), self.assertRaises(ValueError):
                check_privacy.signing_command(ast.parse(source.replace(old, new)))
        changed = source.replace("opened.st_nlink != 0", "opened.st_nlink != 1")
        self.assertNotEqual(expected, check_privacy.signing_command(ast.parse(changed)))


if __name__ == "__main__":
    unittest.main()
