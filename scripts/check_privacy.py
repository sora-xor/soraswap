#!/usr/bin/env python3
"""Extract a small, closed subset of the signer and credential policy into Lean.

No config, key, runtime environment, deployment output or network is read.
Unsupported AST shapes must be reviewed before the model can be regenerated.
"""

from __future__ import annotations

import argparse
import ast
from functools import cache
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "formal/SoraSwap/PrivacySource.lean"


def only(items, label):
    values = list(items)
    if len(values) != 1:
        raise ValueError(f"expected exactly one {label}, found {len(values)}")
    return values[0]


def function(module, name):
    return only((node for node in ast.walk(module) if isinstance(node, ast.FunctionDef)
                 and node.name == name), name)


def same_target(node, name):
    return (isinstance(node, ast.Assign) and len(node.targets) == 1
            and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name)


def assigned(tree, name):
    return only((node.value for node in ast.walk(tree) if same_target(node, name)), name)


def result(tree):
    return only((node.value for node in ast.walk(tree) if isinstance(node, ast.Return)),
                f"return in {tree.name}")


@cache
def expression_shape(expression):
    return ast.dump(ast.parse(expression, mode="eval").body)


def same(node, expression):
    return ast.dump(node) == expression_shape(expression)


def guard(node):
    """Translate rejection conditions over file metadata, signers and drafts."""
    fields = {
        "production": "production",
        "stat.S_IMODE(opened.st_mode)": "mode",
        "opened.st_nlink": "links",
        "opened.st_uid": "owner",
        "opened.st_size": "size",
        "expected_size": "expected",
        "fd": "fd",
        "os.get_inheritable(fd)": "inheritable",
        "stat.S_ISREG(opened.st_mode)": "regular",
        "os.geteuid()": "user",
        "self.configured": "configured",
        "bool(self.private_key)": "hasPrivate",
        "bool(self.public_key)": "hasPublic",
        "bool(self.authority)": "hasAuthority",
        "bool(self.network_id)": "hasNetwork",
        "authority": "requested",
        "request.get('authority')": "bodyAccount",
        "signer.authority": "bound",
        "signer.network_id": "signerNetwork",
        "verified['network_id']": "nativeNetwork",
        "environment": "requestedEnv",
        "signer.environment": "boundEnv",
        "signer.can_call": "(canCall configured hasPrivate hasPublic hasAuthority hasNetwork)",
        "len(signing_message)": "signingMessage.length",
        "signing_message": "signingMessage",
        "iroha_transaction_signing_message(transaction_payload)": "(digest payload)",
        "browser_call_time_ms()": "now",
        "expires_at_ms": "expires",
        "submitted['tx_hash_hex']": "txHash",
        "submitted['entrypoint_hash_hex']": "entryHash",
        "receipt.get('tx_hash_hex')": "receiptTx",
        "receipt.get('entrypoint_hash_hex')": "receiptEntry",
        "tx_hash_hex": "txHash",
        "entrypoint_hash_hex": "entryHash",
        "expected_hash": "expected",
        "require_https": "requireHttps",
        "parsed.scheme.lower()": "scheme",
        "'https'": '"https"',
        "url_origin(request_url, require_https=basic_auth is not None)": "upstream",
        "configured_origin": "configured",
    }
    for expression, name in fields.items():
        if same(node, expression):
            return name
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
        return str(node.value)
    if isinstance(node, ast.BoolOp):
        op = {ast.And: " && ", ast.Or: " || "}[type(node.op)]
        return "(" + op.join(map(guard, node.values)) + ")"
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        return "!" + guard(node.operand)
    if isinstance(node, ast.Compare) and len(node.ops) == 1:
        if isinstance(node.ops[0], ast.GtE):
            return f"decide ({guard(node.left)} ≥ {guard(node.comparators[0])})"
        if isinstance(node.ops[0], ast.LtE):
            return f"decide ({guard(node.left)} ≤ {guard(node.comparators[0])})"
        op = {ast.NotEq: "!=", ast.Eq: "=="}[type(node.ops[0])]
        return f"({guard(node.left)} {op} {guard(node.comparators[0])})"
    raise ValueError(f"unsupported guard in line {node.lineno}")


def rejects(node):
    return (isinstance(node, ast.If) and not node.orelse
            and len(node.body) == 1 and isinstance(node.body[0], ast.Raise))


def private_file_guard(tree, name):
    test = only((node.test for node in ast.walk(function(tree, name)) if rejects(node)
                 and any(same(part, "opened.st_uid") for part in ast.walk(node.test))),
                f"file guard in {name}")
    return guard(test)


def proxy_guards(console):
    proxy = function(console, "proxy_torii_request")
    origin = function(console, "url_origin")
    if not (same(assigned(proxy, "configured_origin"),
                 "url_origin(torii_url, require_https=basic_auth is not None, require_root=True)")
            and same(assigned(proxy, "opener"), "urllib.request.build_opener(NoRedirectHandler())")
            and same(result(function(console, "redirect_request")), "None")):
        raise ValueError("unrecognized proxy origin or redirect policy")
    tls = only((stmt.test for stmt in origin.body if rejects(stmt)
                and any(same(part, "require_https") for part in ast.walk(stmt.test))), "TLS guard")
    route = only((stmt.test for stmt in proxy.body if rejects(stmt)
                  and any(same(part, "configured_origin") for part in ast.walk(stmt.test))), "origin guard")
    return [
        "def denyScheme (requireHttps : Bool) (scheme : String) : Bool := " + guard(tls),
        "def denyOrigin (upstream configured : String) : Bool := " + guard(route), "",
    ]


def js_body(js, name):
    """Selected top-level declarations in the two UI files, without indentation."""
    body = only(re.findall(r"^function " + name + r"\([^\n]*\) \{(.*?)^\}", js, re.M | re.S), name)
    return " ".join(line.strip() for line in body.splitlines()
                    if line.strip() and not line.lstrip().startswith("//"))


def check_key_policy(console, evidence):
    """Bind the ASCII filter to the actual recursive request and summary paths."""
    for tree, name, source in (
        (console, "_normalized_request_key", 'return re.sub(r"[^a-z0-9]", "", str(key).lower())'),
        (console, "sensitive_request_key", "return _normalized_request_key(key) in SENSITIVE_REQUEST_KEYS"),
        (evidence, "sensitive_key", """
normalized = re.sub(r"[^a-z0-9]", "", str(value).lower())
return normalized in SENSITIVE_KEYS
"""),
        (console, "contains_sensitive_request_value", """
if isinstance(value, dict):
    for key, entry in value.items():
        if sensitive_request_key(key) and entry not in (None, ""):
            return True
        if contains_sensitive_request_value(entry):
            return True
if isinstance(value, list):
    return any(contains_sensitive_request_value(entry) for entry in value)
return False
"""),
        (console, "redact_sensitive_request_value", """
if isinstance(value, dict):
    redacted: dict[str, Any] = {}
    for key, entry in value.items():
        normalized = _normalized_request_key(key)
        if normalized in SENSITIVE_REQUEST_KEYS:
            redacted[key] = "[redacted]"
        elif normalized in LARGE_SIGNING_REQUEST_KEYS and isinstance(entry, str):
            redacted[key] = f"[omitted-base64:{len(entry)}]"
        else:
            redacted[key] = redact_sensitive_request_value(entry)
    return redacted
if isinstance(value, list):
    return [redact_sensitive_request_value(entry) for entry in value]
return value
"""),
    ):
        fn = function(tree, name)
        if fn.decorator_list or list(map(ast.dump, fn.body)) != list(map(ast.dump, ast.parse(source).body)):
            raise ValueError(f"unrecognized JSON key policy in {name}")
    if not same(assigned(function(console, "redact_diagnostic_text"), "normalized_key"),
                "_normalized_request_key(key)"):
        raise ValueError("unrecognized diagnostic key normalization")


def check_js_key_policy(js):
    if (js.count("SENSITIVE_JSON_KEYS") != 2
            or "function isSensitiveJsonKey(key) {" not in js
            or js_body(js, "isSensitiveJsonKey") !=
               'return SENSITIVE_JSON_KEYS.has(String(key).toLowerCase().replace(/[^a-z0-9]/g, ""));'
            or "function sanitizeJsonForDisplay(value) {" not in js
            or js_body(js, "sanitizeJsonForDisplay") !=
               'if (Array.isArray(value)) { return value.map((entry) => sanitizeJsonForDisplay(entry)); } '
               'if (value && typeof value === "object") { return Object.fromEntries( Object.entries(value) '
               '.filter(([key]) => !isSensitiveJsonKey(key)) '
               '.map(([key, entry]) => [key, sanitizeJsonForDisplay(entry)]), ); } return value;'):
        raise ValueError("unrecognized browser JSON key normalization or display filter")


def local_storage(js, app):
    """Resolve each direct local write to its literal key and saved expression."""
    trader = app == "trader"
    raw = only(re.findall(r"const STORAGE_KEYS = \{([^}]+)\};", js), app + " local storage")
    pairs = re.findall(r'(\w+): "([\w.]+)",', raw)
    names = dict(pairs)
    writes = re.findall(r"saveStorage\(STORAGE_KEYS\.(\w+), (state\.[\w.]+)\);", js)
    target = "localStorage" if trader else "window.localStorage"
    if (raw.split() != " ".join(f'{k}: "{v}",' for k, v in pairs).split()
            or len(names) != len(pairs) or list(names) != [k for k, _ in writes]
            or js.count("saveStorage") != 1 + len(writes)
            or js.count("localStorage") != (3 if trader else 2)
            or js.count("sessionStorage") != (3 if trader else 0)
            or f"{target}.getItem(key)" not in js_body(js, "loadStorage")
            or f"{target}.setItem(key, JSON.stringify(value));" not in js_body(js, "saveStorage")):
        raise ValueError(f"unrecognized {app} storage projection")
    if trader:
        clear = js_body(js, "clearTraderState")
        if ("localStorage.removeItem(key);" not in js_body(js, "clearStorage")
                or "state.tradeSessions.clear(); persistPendingTrades(); const clearedPreferences = "
                   "Object.values(STORAGE_KEYS).map(clearStorage).every(Boolean);" not in clear
                or "persistSelection: false," not in clear
                or "state.local.authorityByEnvironment[environmentName] = currentAuthority();"
                   not in js_body(js, "rememberAuthority")
                or js_body(js, "currentAuthority") != "return authorityInput.value.trim();"
                or "state.local.selectedEnvironment = state.currentEnvironment.name;" not in js
                or "state.liveModeEnabled = !state.liveModeEnabled;" not in js):
            raise ValueError("unrecognized trader preferences or clearing")
    else:
        full = js_body(js, "clearOperatorState")
        if (js_body(js, "persistLocalState") != " ".join(
                f"saveStorage(STORAGE_KEYS.{k}, {expr});" for k, expr in writes)
                or "state.local.recentRequests = []; state.local.transactionStatuses = {}; persistLocalState();"
                   not in js_body(js, "clearLocalHistory")
                or not full.startswith("clearLocalHistory();")
                or not re.search(r"state\.local\.bridgeBookmarks = defaultBridgeBookmarks\(\); "
                                 r"state\.local\.proofLookups = \[\]; .* persistLocalState\(\);", full)
                or js_body(js, "defaultBridgeBookmarks") !=
                   "return { assetKeys: [], routes: [], transfers: [], messageIds: [], };"):
            raise ValueError("unrecognized console persistence or clearing")
    return [f"def {app}Writes : List (String × String) := [",
            "  " + ",\n  ".join(f'("{names[k]}", "{expr}")' for k, expr in writes), "]", ""]


def console_storage(js):
    """Require the filter before truncation, including on every recursive object visit."""
    check_js_key_policy(js)
    preview = js_body(js, "summarizeJsonValue")
    metadata = js_body(js, "buildRequestMetadataSnapshot")
    depth = only(set(re.findall(r"depth >= (\d+)", preview)), "console preview depth")
    items, fields = re.findall(r"\.slice\(0, (\d+)\)", preview)
    expected = (
        'if (value == null || typeof value === "number" || typeof value === "boolean") { return value; } '
        'if (typeof value === "string") { return truncateText(value); } '
        'if (Array.isArray(value)) { if (depth >= %s) { return `[${value.length} item(s)]`; } '
        'return value.slice(0, %s).map((entry) => summarizeJsonValue(entry, depth + 1)); } '
        'if (typeof value === "object") { if (depth >= %s) { return "{...}"; } '
        'return Object.fromEntries( Object.entries(value) .filter(([key]) => !isSensitiveJsonKey(key)) '
        '.slice(0, %s) .map(([key, entry]) => [key, summarizeJsonValue(entry, depth + 1)]) ); } '
        'return truncateText(value);'
    ) % (depth, items, depth, fields)
    if preview != expected or "function summarizeJsonValue(value, depth = 0)" not in js:
        raise ValueError("unrecognized console preview projection")
    top = only(re.findall(r"Object\.keys\(requestPayload\)\.filter\(\(key\) => !isSensitiveJsonKey\(key\)\)"
                          r"\.slice\(0, (\d+)\)", metadata), "console history keys")
    if (metadata != 'if (!requestPayload || typeof requestPayload !== "object") { return null; } '
               'return { authority: requestPayload.authority || null, '
               'gasLimit: Number.isFinite(Number(requestPayload.gas_limit)) ? Number(requestPayload.gas_limit) : null, '
               'topLevelKeys: Object.keys(requestPayload).filter((key) => !isSensitiveJsonKey(key)).slice(0, '
               + top + '), bridgeIds: extractBridgeBookmarkSnapshot(requestPayload), preview: summarizeJsonValue(requestPayload), };'
            or js_body(js, "extractBridgeBookmarkSnapshot") !=
               'const snapshot = { assetKeys: [], routes: [], transfers: [], messageIds: [], }; '
               'if (!requestPayload || typeof requestPayload !== "object") { return snapshot; } '
               'const payload = requestPayload.payload; if (payload && typeof payload === "object") { '
               'addUniqueValue(snapshot.assetKeys, payload.asset_key); addUniqueValue(snapshot.routes, payload.route); '
               'addUniqueValue(snapshot.transfers, payload.transfer); addUniqueValue(snapshot.messageIds, payload.message_id); '
               '} return snapshot;'
            or js_body(js, "newCallAttempt") !=
               'return { id: `${Date.now()}-${Math.random().toString(16).slice(2, 8)}`, createdAtMs: Date.now(), '
               'actionType: "contract_call", environment: preview.environment, scopeKey: identity, contractKey, '
               'contractAddress: preview.contract_address, entrypoint: preview.entrypoint, requestPath: "/api/call", '
               'bridgeRelated: contractKey === BRIDGE_CONTRACT_KEY, awaitingHash: true, };'
            or js_body(js, "recordRequestFromResult") !=
               'record.awaitingHash = false; record.txHashHex = hash; record.submitted = submitted; '
               'record.requestMetadata = buildRequestMetadataSnapshot(requestPayload); enqueueTransactionTracking(record); '
               'if (record.bridgeRelated && record.submitted) { '
               'applyBridgeBookmarksSnapshot(record.environment, record.requestMetadata?.bridgeIds); }'
            or 'recordRequestFromResult(request.record, preview, hash, submitted);' not in js):
        raise ValueError("unrecognized console metadata")
    return [*local_storage(js, "console"),
            f"def previewDepth : Nat := {depth}", f"def previewItems : Nat := {items}",
            f"def previewFields : Nat := {fields}", f"def historyKeys : Nat := {top}", ""]


def trader_storage(js):
    """Extract the trader's pending-receipt field selection and scope tuple."""
    check_js_key_policy(js)
    scope = only(re.findall(r"function tradeScope\(\) \{\s*const env = state.currentEnvironment;"
                            r"\s*return JSON.stringify\(\[([^\]]+)\]\);\s*\}", js), "trade scope")
    body = js_body(js, "persistPendingTrades")
    with_hash, without_hash = only(re.findall(
        r"if \(!outcome\) entries\.push\(\{ scope, receipt: hash \? "
        r"\{ ([\w, ]+) \} : \{ ([\w, ]+) \} \}\);", body), "unresolved receipt projections")
    pending = only(re.findall(r'const PENDING_TRADES_KEY = "([\w.]+)";', js), "trader session key")
    if not body.startswith(
            "const entries = []; for (const { scope, receipts } of state.tradeSessions.values()) { "
            "for (const { hash, label, outcome, startedAtMs } of receipts) { "
            "if (!outcome) entries.push({ scope, receipt: hash ? { " + with_hash + " } : { "
            + without_hash + " } }); } } try { "
            "if (entries.length) sessionStorage.setItem(PENDING_TRADES_KEY, JSON.stringify(entries)); "
            "else sessionStorage.removeItem(PENDING_TRADES_KEY);"):
        raise ValueError("unrecognized trader storage write")
    keys = [key.strip() for key in scope.split(",")]
    if not all(re.fullmatch(r"[a-zA-Z0-9_?.()]+", name) for name in keys):
        raise ValueError("unrecognized scope component")
    return [
        *local_storage(js, "trader"),
        f'def sessionKey := "{pending}"', "",
        "def tradeScope : List String := " + json.dumps(keys),
        "def pendingFields (hasHash : Bool) : List String :=",
        "  if hasHash then " + json.dumps([key.strip() for key in with_hash.split(",")]),
        "  else " + json.dumps([key.strip() for key in without_hash.split(",")]), "",
    ]


# Classify expressions by *input*, independently of which output key uses them.
# Presence and signatures are intentional releases. The Lean theorems require
# every other value to be independent of private keys and passwords.
PUBLIC = (
    "signer.configured", "signer.config_path.name if signer.config_path else None",
    "signer.authority", "signer.torii_url", "signer.network_id", "signer.chain_discriminant",
    "signer_source_label(signer.source)",
    "[redact_local_warning_paths(warning) for warning in signer.warnings]",
    "torii_url", "origin", "chain", "network_id", "discriminant",
    "account.get('public_key')", "account.get('profile')",
    "stat.S_IMODE(opened.st_mode)", "opened.st_nlink",
    "after.st_dev", "after.st_ino", "stat.S_IFMT(after.st_mode)", "stat.S_IMODE(after.st_mode)",
    "after.st_nlink", "after.st_size", "after.st_mtime_ns", "after.st_ctime_ns",
    "canonical_ed25519_account_header(public_key)",
    "base64.b64encode(bytes.fromhex(raw_ed25519_public_key_hex(public_key))).decode('ascii')",
    "str(timestamp_ms)", "nonce", "request_payload", "prepared['transaction_payload_b64']",
    "prepared['stable']['fee_payment']", "public_key_hex",
)


def dependency(node):
    for expression in PUBLIC:
        if same(node, expression):
            return ".visible " + json.dumps(expression)
    for expression, kind in {
        "signer.can_call": ".callEnabled",
        "signer.basic_auth is not None": ".authPresent",
        "auth is not None": ".authPresent",
        "signature": ".requestSignature",
        "signature_b64": ".transactionSignature",
        "signer.private_key": ".privateKey",
        "account.get('private_key')": ".privateKey",
        "private_key": ".privateKey",
        "signer.basic_auth": ".credentials",
        "auth": ".credentials",
    }.items():
        if same(node, expression):
            return kind
    raise ValueError(f"unreviewed output expression in line {node.lineno}")


def projection(node, prefix=""):
    if not isinstance(node, ast.Dict):
        raise ValueError("expected output dictionary")
    for key, value in zip(node.keys, node.values):
        name = "**" if key is None else ast.literal_eval(key)
        if not re.fullmatch(r"[a-zA-Z0-9_-]+|\*\*", name):
            raise ValueError("unexpected output field")
        if isinstance(value, ast.Dict):
            yield from projection(value, prefix + name + ".")
        else:
            yield f'("{prefix}{name}", {dependency(value)})'


def check_signing(console, auth):
    sign = function(auth, "sign_ed25519_message")
    detached = function(console, "sign_transaction_message_ed25519")
    if not (rejects(sign.body[-2]) and same(sign.body[-2].test,
            "not verify_ed25519_signature_b64(public_key, message, signature_b64)")
            and same(assigned(sign, "signature_b64"), "base64.b64encode(signed.stdout).decode('ascii')")
            and same(result(detached),
                     "sign_ed25519_message(private_key, public_key, message, "
                     "context='detached transaction signing')")
            and same(result(sign), "signature_b64")):
        raise ValueError("local signature verification changed")
    call = function(console, "execute_detached_contract_call")
    headers = function(auth, "build_account_request_headers")
    if not (same(assigned(headers, "message"),
                 "canonical_account_request_message(network_id, method, request_url, body, timestamp_ms, nonce)")
            and same(assigned(headers, "signature"),
                 "sign_ed25519_message(private_key, public_key, message, "
                 "context='canonical account request signing')")
            and same(assigned(call, "signature_b64"),
                     "sign_transaction_message_ed25519(str(signer.private_key or ''), "
                     "signer.public_key, prepared['signing_message'])")
            and same(assigned(call, "public_key_hex"), "raw_ed25519_public_key_hex(signer.public_key)")):
        raise ValueError("unreviewed signature source")
    message = result(function(auth, "canonical_account_request_message"))
    if not same(message, r'b"iroha.app.request.network.v1\0" + canonical_network_id_bytes(network_id) + target'):
        raise ValueError("canonical request domain separation changed")
    return list(message.left.left.value)


def signing_inputs(auth):
    """Extract the descriptor gate and check the entire write and cleanup scope."""
    check = function(auth, "_check_signing_input")
    if not (len(check.body) == 2 and same_target(check.body[0], "opened")
            and same(check.body[0].value, "os.fstat(fd)") and rejects(check.body[1])):
        raise ValueError("unrecognized Ed25519 descriptor guard")
    staging = ast.parse("""
handle = files.enter_context(tempfile.TemporaryFile(mode="w+b", buffering=0))
fd = handle.fileno()
os.fchmod(fd, 0o600)
view = memoryview(payload)
offset = 0
while offset < len(view):
    _check_signing_input(fd, offset)
    written = os.write(fd, view[offset:])
    if written <= 0 or written > len(view) - offset:
        raise OSError("invalid write while preparing Ed25519 signing input")
    offset += written
_check_signing_input(fd, len(view))
os.lseek(fd, 0, os.SEEK_SET)
return fd
""")
    runner = ast.parse("""
openssl = shutil.which("openssl")
if not openssl:
    raise ValueError("local Ed25519 signing requires the openssl executable")
with ExitStack() as files:
    descriptors = [_anonymous_regular_file(files, value) for value in inputs]
    command = [openssl, "pkeyutl", *arguments]
    command = [
        part.format(**{f"fd{index}": fd for index, fd in enumerate(descriptors)})
        for part in command
    ]
    try:
        return subprocess.run(command, env={}, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              check=False, close_fds=True, pass_fds=tuple(descriptors), timeout=10)
    except (OSError, subprocess.SubprocessError):
        raise ValueError("local Ed25519 signing failed to execute") from None
""")
    for name, expected in [("_anonymous_regular_file", staging), ("_run_openssl_pkeyutl", runner)]:
        fn = function(auth, name)
        if fn.decorator_list or list(map(ast.dump, fn.body)) != list(map(ast.dump, expected.body)):
            raise ValueError(f"unrecognized Ed25519 descriptor handling in {name}")
    return [
        "def denySigningInput (fd : Nat) (inheritable regular : Bool)",
        "    (mode owner user links size expected : Nat) : Bool :=",
        "  " + guard(check.body[1].test), "",
    ]


def signing_command(auth):
    """Read the OpenSSL command template and the ordered descriptor inputs."""
    signer = function(auth, "sign_ed25519_message")
    invocation = assigned(signer, "signed")
    if not (isinstance(invocation, ast.Call) and same(invocation.func, "_run_openssl_pkeyutl")
            and len(invocation.args) == 2 and not invocation.keywords
            and same(invocation.args[1], "[private_der, message]")):
        raise ValueError("unrecognized OpenSSL invocation")
    args = ["tool", '"pkeyutl"']
    for arg in ast.literal_eval(invocation.args[0]):
        if arg in ("/dev/fd/{fd0}", "/dev/fd/{fd1}"):
            args.append('"/dev/fd/" ++ toString ' + ("keyFd" if "fd0" in arg else "messageFd"))
        elif re.fullmatch("[A-Za-z0-9-]+", arg):
            args.append(json.dumps(arg))
        else:
            raise ValueError("unrecognized OpenSSL argument")
    return [
        *signing_inputs(auth),
        "def signingCommand (tool : String) (keyFd messageFd : Nat) : List String :=",
        "  [" + ", ".join(args) + "]", "",
    ]


def detached_checks(console):
    """Extract straight-line signing and submission steps with early failure."""
    call = function(console, "execute_detached_contract_call")
    draft = function(console, "validate_prepared_transaction")
    expiry = function(console, "require_live_browser_call")
    response = function(console, "validate_contract_call_response")
    digest = function(console, "iroha_transaction_signing_message")
    expected = ast.parse("""
digest = bytearray(hashlib.blake2b(transaction_payload, digest_size=32).digest())
digest[-1] |= 1
return bytes(digest)
""")
    if not (list(map(ast.dump, digest.body)) == list(map(ast.dump, expected.body))
            and same(assigned(draft, "transaction_payload_b64"),
                     "response_json.get('transaction_payload_b64')")
            and same(assigned(draft, "signing_message_b64"), "response_json.get('signing_message_b64')")
            and same(assigned(draft, "transaction_payload"),
                     "decode_canonical_base64(transaction_payload_b64, 'transaction_payload_b64', "
                     "maximum=16 * 1024 * 1024)")
            and same(assigned(draft, "signing_message"),
                     "decode_canonical_base64(signing_message_b64, 'signing_message_b64', maximum=32)")
            and same(result(draft), "{'transaction_payload_b64': transaction_payload_b64, "
                     "'signing_message': signing_message, 'signing_message_b64': signing_message_b64}")):
        raise ValueError("unrecognized transaction digest or draft decoding")
    receipt_test = only((stmt for stmt in response.body if rejects(stmt)
                         and any(same(part, "receipt.get('tx_hash_hex')")
                                 for part in ast.walk(stmt.test))), "receipt binding")
    if not (len(expiry.body) == 1 and rejects(expiry.body[0]) and rejects(draft.body[-2])
            and same(assigned(response, "draft"),
                     "validate_prepared_transaction(response_json, context=context)")):
        raise ValueError("unrecognized duration or signing message check")
    blocks = [stmt for stmt in call.body if isinstance(stmt, ast.Try)]
    if len(blocks) != 4:
        raise ValueError("unexpected detached signing control flow")
    initial, sign, submit, admit = blocks
    binding = "require_bound_payload_signer(signer, environment, request_payload)"
    if (call.body[1] is not initial or len(initial.body) != 1
            or not isinstance(initial.body[0], ast.Expr) or not same(initial.body[0].value, binding)):
        raise ValueError("missing initial binding before detached call")
    for block in blocks:
        if (block.orelse or block.finalbody or not block.handlers
                or any(not isinstance(handler.body[-1], ast.Return) for handler in block.handlers)):
            raise ValueError("expected fail-closed detached signing handlers")
    if not (len(admit.body) == 2 and rejects(admit.body[-1]) and len(submit.body) == 1
            and same(assigned(admit, "submitted"),
                     "validate_contract_call_response(submission_payload.get('response_json'), "
                     "expected_request=submission_request, submitted=True, expected_preparation=prepared)")
            and same(assigned(submit, "submission_payload"),
                     "execute_upstream_request(environment=environment, signer=signer, torii_url=torii_url, "
                     "mode='call-submit', path='/v1/contracts/call', request_payload=submission_request, "
                     "timeout=timeout)")):
        raise ValueError("unexpected submission or admission check")
    stages = ["entry", "initialBinding"]
    clock_reads = iter(["beforeVerify", "beforeSign", "beforeSend"])
    for stmt in sign.body:
        if isinstance(stmt, ast.Expr) and same(stmt.value, binding):
            stages.append("binding")
        elif isinstance(stmt, ast.Expr) and same(stmt.value, "require_live_browser_call(expires_at_ms)"):
            stages.append(next(clock_reads))
        elif rejects(stmt) and same(stmt.test,
                "simulated_hashes and simulated_hashes != "
                "(prepared['stable']['code_hash_hex'], prepared['stable']['abi_hash_hex'])"):
            stages.append("simulation")
        elif isinstance(stmt, ast.Assign) and len(stmt.targets) == 1:
            name = stmt.targets[0].id
            if name == "prepared" and same(stmt.value,
                    "validate_contract_call_response(preparation_payload.get('response_json'), "
                    "expected_request=request_payload, submitted=False)"):
                stages.append("draft")
            elif name == "expected_hash" and same(stmt.value,
                    "verify_local_call_intent(repo_root, environment, signer, request_payload, prepared, artifact)"):
                stages.append("verify")
            elif name in {"signature_b64", "public_key_hex", "submission_request"}:
                # Exact RHS expressions are checked by check_signing and projection.
                stages.append({"signature_b64": "sign", "public_key_hex": "publicKey",
                               "submission_request": "assemble"}[name])
            else:
                raise ValueError(f"unexpected assignment in signing block at line {stmt.lineno}")
        else:
            raise ValueError(f"unexpected signing step at line {stmt.lineno}")
    stages.append("send")
    if stages.count("binding") != 1:
        raise ValueError("missing final binding before detached signing")
    return [
        "def expired (now expires : Nat) : Bool := " + guard(expiry.body[0].test),
        "def denyDraft (digest : List UInt8 → List UInt8) (payload signingMessage : List UInt8) : Bool :=",
        "  " + guard(draft.body[-2].test),
        "def denyReceipt (txHash entryHash receiptTx receiptEntry : String) : Bool :=",
        "  " + guard(receipt_test.test),
        "def denyAdmission (txHash entryHash expected : String) : Bool :=",
        "  " + guard(admit.body[-1].test), "",
        "inductive Stage where", "  | entry | initialBinding | binding | draft | simulation | beforeVerify | verify | beforeSign",
        "  | sign | publicKey | assemble | beforeSend | send", "  deriving DecidableEq", "",
        "def stages : List Stage :=", "  [." + ", .".join(stages) + "]", "",
        "def httpStages : List Stage := [.entry, .binding, .sign]", "",
    ]


def calls(tree, name):
    return [n for n in ast.walk(tree) if isinstance(n, ast.Call) and
            (isinstance(n.func, ast.Name) and n.func.id == name or
             isinstance(n.func, ast.Attribute) and n.func.attr == name)]


def forwards(call, **expected):
    """Reject omitted, substituted and unpacked arguments at a signing boundary."""
    actual = {kw.arg: kw.value for kw in call.keywords}
    if (None in actual or len(actual) != len(call.keywords)
            or any(k not in actual or not same(actual[k], expr) for k, expr in expected.items())):
        raise ValueError(f"unexpected signer handoff at line {call.lineno}")


def checked_try(stmts, call, exit_kind=ast.Return):
    gate = only((s for s in stmts if isinstance(s, ast.Try) and len(s.body) == 1
                 and isinstance(s.body[0], ast.Expr) and same(s.body[0].value, call)), call)
    if (gate.orelse or gate.finalbody or not gate.handlers
            or any(not isinstance(h.body[-1], exit_kind) for h in gate.handlers)):
        raise ValueError("signer gate failure must stop the request")
    return gate


def writes(tree, variable):
    return [n for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == variable
            and isinstance(n.ctx, (ast.Store, ast.Del))]


def browser_routes(module, *, trader=False):
    """Check the four browser blocks that construct authenticated requests."""
    prefix = "contract_console." if trader else ""
    for name in (["do_POST"] if trader else ["do_POST", "handle_bridge_inspect"]):
        fn = function(module, name)
        if not (same(assigned(fn, "body"), prefix + "parse_request_body(self)")
                and same(assigned(fn, "environment"), "body.get('environment', '')")
                and len(writes(fn, "environment")) == len(writes(fn, "body")) == 1):
            raise ValueError("unexpected browser environment selection")
        groups = [fn.body]
        if trader:
            batch = only((s for s in fn.body if isinstance(s, ast.If)
                          and same(s.test, "parsed.path == '/api/view/batch'")), "trader batch")
            groups = [batch.body, fn.body[fn.body.index(batch) + 1:]]
            if not isinstance(batch.body[-1], ast.Return) or batch.orelse:
                raise ValueError("trader batch must exit before individual dispatch")
        checked = []
        for stmts in groups:
            block = ast.Module(body=stmts, type_ignores=[])
            auth = only((s for s in stmts if same_target(s, "authority")), "browser authority")
            gate = checked_try(stmts, prefix +
                "require_bound_request_signer(signer, authority=authority, environment=environment)")
            var = "request_payload" if trader else "upstream_request"
            record = only((s for s in ast.walk(block) if isinstance(s, ast.AnnAssign)
                           and isinstance(s.target, ast.Name) and s.target.id == var), "request object")
            if not (same(auth.value, "body.get('authority', signer.authority)")
                    and len(writes(block, "authority")) == len(writes(block, "signer")) == 1
                    and auth.lineno < gate.lineno < record.lineno
                    and isinstance(record.value, ast.Dict)
                    and all(isinstance(k, ast.Constant) for k in record.value.keys)
                    and [ast.unparse(v) for k, v in zip(record.value.keys, record.value.values)
                         if k.value == "authority"] == ["authority"]):
                raise ValueError("unreviewed browser authority selection or ordering")
            detached = calls(block, "execute_detached_contract_call")
            upstream = calls(block, "execute_upstream_request")
            if len(upstream) != 1 or len(detached) != int(name == "do_POST" and stmts is groups[-1]):
                raise ValueError("unexpected browser dispatch")
            for call in detached + upstream:
                if call.lineno <= record.lineno:
                    raise ValueError("browser dispatch before authority validation")
                forwards(call, signer="signer", environment="environment",
                         torii_url="torii_url", request_payload=var)
                checked.append(call)
            if detached:
                mutation = only((s for s in stmts if isinstance(s, ast.If)
                                 and same(s.test, "parsed.path == '/api/call'")), "mutation branch")
                allow = checked_try(mutation.body, "self.require_mutations_allowed(env_record)")
                if (detached[0] not in calls(mutation, "execute_detached_contract_call")
                        or detached[0].lineno <= allow.lineno
                        or not same(detached[0].args[0], "self.execute_upstream_request")):
                    raise ValueError("detached browser dispatch must follow mutation permission")
        if set(checked) != set(calls(fn, "execute_detached_contract_call") + calls(fn, "execute_upstream_request")):
            raise ValueError("unreviewed browser signer path")


def check_wire_guard(console):
    """Bind the shared client scanner and the checks on a detached call's live payload."""
    expected = ast.parse(r'''
def send_browser_error(handler: BaseHTTPRequestHandler, code: int) -> None:
    """Keep rejected request text out of HTTP reason phrases and error pages."""
    handler.close_connection = True
    handler.send_response(code)
    handler.send_header("Connection", "close")
    handler.send_header("Content-Length", "0")
    handler.send_header("Cache-Control", "no-store")
    send_browser_security_headers(handler)
    handler.end_headers()


def with_profile_guards(signer: SignerBinding, profiles: dict[str, SignerBinding]) -> SignerBinding:
    """Attach scan inputs without changing the selected account or its authorization."""
    others = tuple(p for p in profiles.values() if p is not signer)
    if not others:
        return signer
    return dataclasses.replace(
        signer,
        _other_keys=tuple(p.private_key for p in others if p.private_key),
        _other_logins=tuple(p.basic_auth for p in others if p.basic_auth is not None),
    )


def protected_keys(signer: SignerBinding | None) -> tuple[str, ...]:
    if signer is None:
        return ()
    selected = (signer.private_key,) if signer.private_key else ()
    return tuple(dict.fromkeys(selected + signer._other_keys))


def protected_logins(
    signer: SignerBinding | None, supplied: tuple[str, str] | None = None,
) -> tuple[tuple[str, str], ...]:
    pairs = (supplied,) if supplied is not None else ()
    if signer is not None:
        if signer.basic_auth is not None:
            pairs += (signer.basic_auth,)
        pairs += signer._other_logins
    return tuple(dict.fromkeys(pairs))


def require_seed_free(signer: SignerBinding | None, raw: bytes) -> None:
    """Check a wire field against every configured signing key."""
    keys = protected_keys(signer)
    if not keys:
        return
    try:
        if len(raw) > MAX_UPSTREAM_RESPONSE_BYTES:
            raise ConfigError("signer scan limit exceeded")
        for key in keys:
            assert_output_has_no_credentials(
                raw,
                {"account": {"private_key": key}},
                secret_files=[],
                protect_prefixes=True,
            )
    except (ConfigError, ValueError):
        raise ValueError("signing key material is not allowed on the Torii wire") from None


def require_json_seed_free(signer: SignerBinding | None, raw: bytes) -> None:
    """Check the wire spelling and the strings exposed by JSON decoding."""
    require_seed_free(signer, raw)
    if protected_keys(signer) and b"\\" in raw:
        require_seed_free(signer, _decode_output_escapes(raw))


def require_bound_payload_signer(
    signer: SignerBinding,
    environment: str | None,
    payload: dict[str, Any] | None,
) -> None:
    """Check the actual outbound account immediately before using a signing key."""
    if not environment or not isinstance(payload, dict):
        raise ValueError("signed contract requests require an environment and a JSON object")
    require_bound_request_signer(signer, authority=payload.get("authority"), environment=environment)
    encoded = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    require_json_seed_free(signer, encoded)
    for login in protected_logins(signer):
        require_basic_request_free(login, encoded_payload=encoded)''')
    # The scan inputs are private dataclass fields. The common helper may
    # copy an account to attach a snapshot, never to replace its authority.
    cls = only((node for node in console.body if isinstance(node, ast.ClassDef)
                and node.name == "SignerBinding"), "signer binding")
    fields = ast.parse("""
_other_keys: tuple[str, ...] = dataclasses.field(default=(), repr=False, compare=False)
_other_logins: tuple[tuple[str, str], ...] = dataclasses.field(default=(), repr=False, compare=False)
""").body
    extra = [node for node in cls.body if isinstance(node, ast.AnnAssign)
             and ast.unparse(node.target) in {"_other_keys", "_other_logins"}]
    if list(map(ast.dump, extra)) != list(map(ast.dump, fields)):
        raise ValueError("review the private credential snapshot")
    # Restrict the definitions that may bind the reviewed names. The scanner
    # implementation and its Lean projection are pinned by check_client_echo.
    helpers = {"with_profile_guards", "protected_keys", "protected_logins",
               "require_seed_free", "require_json_seed_free", "require_bound_payload_signer",
               "require_bound_request_signer",
               "canonical_account_request_headers", "proxy_torii_request", "read_limited_text",
               "reject_upstream_credential_echo", "execute_detached_contract_call",
               "sign_transaction_message_ed25519", "emit_access_log", "print_startup", "console_line_safe",
               "require_basic_free",
               "require_json_basic_free", "require_basic_request_free", "build_proxy_result", "json_response", "send_browser_error"}
    imports = {"dataclasses": {"dataclass"},
               "secure_client_config": {"ConfigError", "assert_output_has_no_credentials",
                                        "_decode_output_escapes"},
               "iroha_canonical_request_auth": {"build_account_request_headers"}}
    modules = {"base64", "dataclasses", "json", "urllib.parse", "urllib.request", "urllib.error"}
    functions = {name: only((node for node in console.body if isinstance(node, ast.FunctionDef)
                             and node.name == name and not node.decorator_list), name) for name in helpers}
    for fn in expected.body:
        if ast.dump(functions[fn.name]) != ast.dump(fn):
            raise ValueError(f"review signer wire checks in {fn.name}")
    allowed = set(functions.values())
    for source, names in imports.items():
        for name in names:
            allowed.add(only((alias for stmt in console.body if isinstance(stmt, ast.ImportFrom)
                              and stmt.module == source and stmt.level == 0 for alias in stmt.names
                              if alias.name == name and not alias.asname), f"{name} from {source}"))
    for name in modules:
        allowed.add(only((alias for stmt in console.body if isinstance(stmt, ast.Import)
                          for alias in stmt.names if alias.name == name and not alias.asname), name))
    limit = only((stmt for stmt in console.body if same_target(stmt, "MAX_UPSTREAM_RESPONSE_BYTES")),
                 "signer scan bound")
    if not same(limit.value, "10_485_760"):
        raise ValueError("unexpected signer scan bound")
    allowed.add(limit.targets[0])
    protected = helpers.union(*imports.values(), {name.split(".")[0] for name in modules},
                              {"MAX_UPSTREAM_RESPONSE_BYTES", "len", "dict", "tuple", "ValueError", "UnicodeEncodeError", "OSError"})
    for node in ast.walk(console):
        if node in allowed:
            continue
        if isinstance(node, ast.alias):
            name = node.asname or node.name.split(".")[0]
        elif isinstance(node, ast.arg):
            name = node.arg
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.ExceptHandler,
                               ast.MatchAs, ast.MatchStar)):
            name = node.name
        elif isinstance(node, ast.MatchMapping):
            name = node.rest
        elif isinstance(node, (ast.Name, ast.Attribute)) and not isinstance(node.ctx, ast.Load):
            while isinstance(node, ast.Attribute):
                node = node.value
            name = node.id if isinstance(node, ast.Name) else None
        else:
            continue
        if name in protected or name == "*":
            raise ValueError("shadowed signer wire binding")


def signer_routes(console, trader, shell, common):
    """Check caller gates, actual payload guards and the selected shell pipe."""
    check_wire_guard(console)
    loader = function(console, "load_signer_binding")
    cls = only((n for n in console.body if isinstance(n, ast.ClassDef)
                and n.name == "SignerBinding"), "signer class")
    if not (len(cls.decorator_list) == 1 and same(cls.decorator_list[0], "dataclass(repr=False, frozen=True)")
            and same(assigned(loader, "config"), "read_signer_config_secure(resolved_path, environment, repo_root)")
            and same(assigned(loader, "account"), "config.get('account')")
            and same(assigned(loader, "network_id"), "resolve_network_id(config, resolved_path)")
            and isinstance(loader.body[-1], ast.Return)
            and same(loader.body[-1].value, "SignerBinding(environment=environment, config_path=resolved_path, "
                     "authority=authority, torii_url=torii_url, network_id=str(network_id), "
                     "private_key=str(private_key) if private_key else None, "
                     "public_key=str(public_key) if public_key else None, basic_auth=basic_auth, "
                     "warnings=warnings, source=source, chain_discriminant=chain_discriminant)")):
        raise ValueError("signer configuration or selection changed")
    # The two paths differ only in whether a chain discriminant was supplied.
    selected = only((n for n in loader.body if isinstance(n, ast.If)
                     and same(n.test, "public_key")), "derived authority")
    derivation = ast.parse("""
if public_key:
    if chain_discriminant is None:
        derived_authority, warning = derive_authority_from_public_key(str(public_key), environment)
    else:
        derived_authority, warning = derive_authority_from_public_key(str(public_key), environment, chain_discriminant)
    if warning:
        warnings.append(warning)
    if authority_override is not None:
        if derived_authority is None:
            raise ValueError("authority override cannot be verified against the configured signer public key")
        if authority_override != derived_authority:
            raise ValueError("authority override does not match the configured signer public key")
    authority = derived_authority
""")
    if (ast.dump(selected) != ast.dump(derivation.body[0]) or len(writes(loader, "authority")) != 2
            or writes(loader, "environment") or selected is not loader.body[-3]
            or not same_target(loader.body[-4], "authority")):
        raise ValueError("unexpected signer account derivation")
    for key in ("private_key", "public_key"):
        values = [n.value for n in ast.walk(loader) if same_target(n, key)]
        if not (len(values) == 2 and same(values[0], f"nonempty_string(account.get('{key}'))")
                and same(values[1], "None") and len(writes(loader, key)) == 2):
            raise ValueError("unexpected signer key source")
    parser = function(console, "parse_request_body")
    if not (same(assigned(parser, "parsed"), "json.loads(decoded, object_pairs_hook=_unique_request_fields)")
            and same(result(parser), "parsed")
            and same(assigned(function(shell, "_read_request"), "decoded"),
                     "json.loads(raw, object_pairs_hook=_closed_json_object)")):
        raise ValueError("unexpected request object decoding")
    for mod, name in [(console, "_unique_request_fields"), (shell, "_closed_json_object")]:
        body = function(mod, name).body
        if not (len(body) == 3 and isinstance(body[1], ast.For) and len(body[1].body) == 2
                and not body[1].orelse and same(body[1].iter, "pairs")
                and ast.unparse(body[1].target) == "(key, value)"
                and rejects(body[1].body[0]) and same(body[1].body[0].test, "key in result")
                and ast.unparse(body[1].body[1]) == "result[key] = value"
                and isinstance(body[-1], ast.Return) and same(body[-1].value, "result")):
            raise ValueError("duplicate request fields must fail")
    selectors = only((s for s in parser.body if isinstance(s, ast.For)), "selector checks")
    if not (same(selectors.iter, "('environment', 'authority')") and ast.unparse(selectors.target) == "field"
            and len(selectors.body) == 1 and isinstance(selectors.body[0], ast.If)
            and same(selectors.body[0].test, "field in parsed")
            and same(assigned(selectors, "selector"), "parsed[field]")
            and rejects(selectors.body[0].body[-1])
            and same(selectors.body[0].body[-1].test,
                     "not isinstance(selector, str) or not selector or selector != selector.strip()")):
        raise ValueError("ambiguous browser request selectors")
    browser_routes(console)
    browser_routes(trader, trader=True)
    main = function(shell, "main")
    account = function(shell, "_validate_request").body[0]
    if not (rejects(account) and same(account.test, "request.get('authority') != authority")
            and same(assigned(main, "args"), "_parser().parse_args()")
            and same(assigned(main, "request"), "_read_request()")
            and same(assigned(main, "path"), "_validate_request(args.command, request, args.authority)")
            and same(assigned(main, "signer"), "load_signer_binding(args.environment, args.config, "
                     "args.authority, source='shell-contract-transport', repo_root=Path(REPO_ROOT))")
            and same_target(main.body[3], "path") and same_target(main.body[5], "signer")
            and main.body[6] is checked_try(main.body,
                "require_bound_request_signer(signer, authority=args.authority, environment=args.environment)", ast.Raise)
            and same(assigned(main, "require_https"), "signer.basic_auth is not None or args.environment == 'production'")
            and rejects(main.body[8]) and same(main.body[8].test,
                "signer.torii_url is None or url_origin(signer.torii_url, require_https=require_https, require_root=True) "
                "!= url_origin(args.torii_url, require_https=require_https, require_root=True)")
            and isinstance(main.body[9], ast.If) and same(main.body[9].test, "args.command == 'call'")):
        raise ValueError("unexpected shell selector, signer or Torii origin gate")
    for name in ["_execute_once", "execute_detached_contract_call"]:
        dispatch = only(calls(main, name), name)
        if (dispatch not in calls(main.body[9], name) or
                (name == "execute_detached_contract_call" and
                 (len(dispatch.args) != 1 or not same(dispatch.args[0], "_execute_once")))):
            raise ValueError("shell dispatch outside validated branch")
        forwards(dispatch, signer="signer", environment="args.environment",
                 torii_url="args.torii_url", request_payload="request")
    for command in ("call", "view"):
        script = common.split(f"submit_contract_{command}() {{", 1)[1].split("\n}", 1)[0]
        pipe = " ".join(script.replace("\\\n", " ").split())
        flags = '"${artifact_args[@]}" ' if command == "call" else ""
        if not ('--arg authority "$authority"' in pipe and "'{ authority: $authority," in pipe
                and "printf '%s\\n' \"$request\" | python3 \"$SORASWAP_ROOT/scripts/current_torii_contract.py\" "
                '--config "$config" --environment "$environment" --authority "$authority" '
                '--torii-url "$torii_base" --timeout "$max_time_secs" ' + flags + command + " " in pipe):
            raise ValueError("unexpected shell signer arguments")
    for mod, name in [(console, "execute_upstream_request"), (trader, "execute_upstream_request"),
                      (shell, "_execute_once")]:
        dispatch = only(calls(mod, "proxy_torii_request"), "Torii dispatcher")
        fn = function(mod, name)
        if (dispatch not in calls(fn, "proxy_torii_request")
                or any(writes(fn, k) for k in ("signer", "environment", "request_payload", "torii_url"))):
            raise ValueError("proxy invocation outside selected transport")
        if mod is shell:
            if [ast.unparse(arg) for arg in dispatch.args] != ["torii_url", "path"]:
                raise ValueError("shell proxy must preserve the checked URL")
        else:
            forwards(dispatch, torii_url="torii_url", path="path")
        forwards(dispatch, payload="request_payload", environment="environment",
                 canonical_signer="signer", basic_auth="signer.basic_auth")
    proxy = function(console, "proxy_torii_request")
    path = only((s for s in proxy.body if isinstance(s, ast.If)
                 and same(s.test, "path in CANONICAL_ACCOUNT_AUTH_PATHS")), "signed route")
    if not (isinstance(path.body[-3], ast.Expr) and same(path.body[-3].value,
                    "require_bound_payload_signer(canonical_signer, environment, payload)")
            and same_target(path.body[-2], "canonical_headers")
            and same(path.body[-2].value, "canonical_account_request_headers(canonical_signer, "
                     "method=method, request_url=request_url, body=encoded_payload)")
            and len(calls(console, "canonical_account_request_headers")) == 1
            and len(calls(console, "sign_transaction_message_ed25519")) == 1):
        raise ValueError("invalid HTTP signing sequence")
    return [
        "def browserAccount (explicit : Option String) (bound : String) := explicit.getD bound", "",
        "def denyShellAccount (bodyAccount requested : String) : Bool := " + guard(account.test),
        "def denyShellOrigin (configured : Option String) (requested : String) : Bool :=",
        "  configured != some requested", "",
    ]


def native_checks(console, rust):
    """Project the equality tests on the single success path of verify-call.

    Rust expressions for parsing, building and hashing remain opaque. Require
    the same operands and propagation of errors before interpreting a check.
    """
    local = function(console, "verify_local_call_intent")
    handoff = ast.parse("""
encoded = json.dumps(intent).encode("utf-8")
if len(encoded) > 2 * 1024 * 1024:
    raise ValueError("call intent exceeds the input limit")
payload = decode_canonical_base64(
    prepared.get("transaction_payload_b64"), "transaction_payload_b64", maximum=16 * 1024 * 1024,
)
verifier_input = len(encoded).to_bytes(4, "little") + encoded + payload
""").body
    reply = ast.parse("""
try:
    executable = shutil.which(str(helper))
    if not executable:
        raise ValueError("unable to run the native call verifier from tools/contract_deploy")
    result = subprocess.run(
        [executable, "verify-call", "--config", str(signer.config_path), "--artifact", str(artifact)],
        env={}, input=verifier_input, close_fds=True,
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        timeout=30, check=False,
    )
except (OSError, subprocess.TimeoutExpired) as exc:
    raise ValueError("unable to run the native call verifier from tools/contract_deploy") from exc
if result.returncode:
    raise ValueError("prepared call failed native intent verification")
try:
    verified = json.loads(result.stdout.decode("utf-8"), object_pairs_hook=_unique_request_fields)
except (ValueError, RecursionError) as exc:
    raise ValueError("native call verifier returned invalid JSON") from exc
if not isinstance(verified, dict) or set(verified) != {"network_id", "tx_hash_hex"}:
    raise ValueError("invalid native call verification response")
canonical_network_id_bytes(verified["network_id"])
if verified["network_id"] != signer.network_id:
    raise ValueError("native call verifier network differs from the bound signer")
return _required_lower_hash(verified["tx_hash_hex"], "locally derived transaction hash")
""").body
    if not (same(assigned(local, "intent"),
                 "{**request, 'fee_payment': prepared['stable']['fee_payment'], "
                 "'creation_time_ms': prepared['creation_time_ms'], "
                 "'code_hash_hex': prepared['stable']['code_hash_hex'], "
                 "'payload_digest_hex': prepared['stable']['payload_digest_hex'], "
                 "'signing_message_hex': prepared['signing_message'].hex()}")
            and same_target(local.body[-len(reply)-len(handoff)-1], "intent")
            and list(map(ast.dump, local.body[-len(reply)-len(handoff):-len(reply)])) == list(map(ast.dump, handoff))
            and len(calls(local, "run")) == 1
            and not writes(local, "signer")
            and list(map(ast.dump, local.body[-len(reply):])) == list(map(ast.dump, reply))
            and result(local) is local.body[-1].value):
        raise ValueError("unrecognized native verifier handoff")
    network_guard = guard(local.body[-2].test)
    failure = ast.literal_eval(local.body[-len(reply)+1].body[0].exc.args[0])

    code = rust.split("fn verify_authority(", 1)[1].split("#[cfg(test)]", 1)[0]
    tokens = re.sub(r'\s+', '', code)
    # Replace only guard diagnostics. Check the verifier and response encoder,
    # including the use of the same resolved network in the builder and reply.
    guard_pattern = r'ensure!\(([^,]+),"[^"]*"\);'
    guards = re.findall(guard_pattern, tokens)
    required = [
        "authority:&AccountId,account:&AccountId,signer:&PublicKey)->Result<()>{",
        "CHECK;",
        "authority.bind_signer_key(signer)?;",
        "Ok(())}",
        "#[derive(norito::derive::JsonSerialize)]structVerifiedCall{network_id:String,tx_hash_hex:String,}",
        "fnverified_call_json(network:NetworkId,tx_hash:&[u8])->Result<String>{"
        "Ok(norito::json::to_json(&VerifiedCall{network_id:network.to_string(),"
        "tx_hash_hex:hex::encode(tx_hash),})?)}",
        "//Alength-delimitedJSONobjectfollowedbytheexactpreparedtransaction."
        "//KeepthetwolimitsindependentandcomparetheentireremainderatEOF.",
        "fnread_intent(mutsource:implRead)->Result<(Vec<u8>,Vec<u8>)>{",
        "constMAX_BYTES:usize=2*1024*1024;constMAX_PAYLOAD:usize=16*1024*1024;",
        "letmutlength=[0_u8;4];source.read_exact(&mutlength)?;",
        "letsize=u32::from_le_bytes(length)asusize;CHECK;",
        "letmutinput=vec![0;size];source.read_exact(&mutinput)?;",
        "letmutpayload=Vec::new();source.take(MAX_PAYLOADasu64+1).read_to_end(&mutpayload)?;",
        "CHECK;Ok((input,payload))}",
        "fnverify_payload(local:&[u8],prepared:&[u8])->Result<()>{CHECK;Ok(())}",
        "pubfnverify(config:&Config,artifact:&Path)->Result<()>{",
        "let(input,prepared)=read_intent(io::stdin().lock())?;",
        "letcall:Call=norito::json::from_slice(&input)?;",
        "verify_authority(&call.authority,&config.account,config.key_pair.public_key(),)?;",
        "call.fee_payment.validate()?;",
        "letartifact=SelectedRegularFile::capture(artifact)?.read(MAX_DEPLOYMENT_ARTIFACT_BYTES)?;",
        "let(intent,arguments)=trusted_contract_intent(&artifact,call.contract_address,"
        "&call.entrypoint,call.payload.unwrap_or_else(||Value::Object(Map::new())),false,)?;",
        "letcode_hash=hex::encode(intent.invocation.expected_code_hash.as_ref());",
        "CHECK;",
        "letcanonical_arguments=arguments.as_ref().map(norito::json::to_json).transpose()?.unwrap_or_default();",
        "CHECK;",
        "letmutbuilder=TransactionBuilder::new(config.network_id,config.account.clone(),call.fee_payment);",
        "builder.set_creation_time(Duration::from_millis(call.creation_time_ms));",
        "ifletSome(ttl)=call.transaction_ttl_ms{builder.set_ttl(Duration::from_millis(ttl));}",
        "letbuilder=builder.with_metadata(intent.metadata)"
        ".with_executable(Executable::ContractCall(intent.invocation));",
        "verify_payload(&builder.encode_payload(),&prepared)?;",
        "letdigest=hex::encode(builder.payload_hash_bytes());",
        "CHECK;",
        'println!("{}",verified_call_json(config.network_id,builder.hash_as_entrypoint().as_ref())?);',
        "Ok(())}",
    ]
    if re.sub(guard_pattern, "CHECK;", tokens) != "".join(required):
        raise ValueError("unrecognized native intent control flow")
    comparisons = {
        "authority==account": "authority == selected",
        "size<=MAX_BYTES": "decide (size ≤ 2097152)",
        "!payload.is_empty()&&payload.len()<=MAX_PAYLOAD":
            "decide (0 < prepared.length ∧ prepared.length ≤ 16777216)",
        "local==prepared": "built == prepared",
        "call.code_hash_hex==code_hash": "code == artifact",
        "blake3::hash(canonical_arguments.as_bytes()).to_hex().as_str()==call.payload_digest_hex":
            "canonical == arguments",
        "digest==call.signing_message_hex": "computed == message",
    }
    if guards != list(comparisons):
        raise ValueError("unrecognized native intent comparisons")
    return [
        "def verifierReply (decode : List UInt8 → Except String String) (rc : Int)",
        "    (stdout _stderr : List UInt8) : Except String String :=",
        "  if rc != 0 then .error " + json.dumps(failure) + " else decode stdout", "",
        "def intentChecks (size : Nat) (authority selected nativeNetwork signerNetwork : String)",
        "    (code artifact canonical arguments : String)",
        "    (built prepared computed message : List UInt8) (keyBound feeValid : Bool) : Bool :=",
        "  keyBound && feeValid && !" + network_guard + " &&\n    " +
        " &&\n    ".join(comparisons[g] for g in guards), "",
    ]


def generate(root=ROOT):
    scripts = root / "scripts"
    console = ast.parse((scripts / "serve_contract_console.py").read_text())
    config = ast.parse((scripts / "secure_client_config.py").read_text())
    auth = ast.parse((scripts / "iroha_canonical_request_auth.py").read_text())
    common = (scripts / "common.sh").read_text().split("soraswap_redact_sensitive_text() {", 1)[1]
    evidence = ast.parse(common.split("python3 -c '", 1)[1].split("\n' ", 1)[0])
    check_key_policy(console, evidence)
    sets = {
        "requestKeys": ast.literal_eval(assigned(console, "SENSITIVE_REQUEST_KEYS")),
        "largeKeys": ast.literal_eval(assigned(console, "LARGE_SIGNING_REQUEST_KEYS")),
        "evidenceKeys": ast.literal_eval(assigned(evidence, "SENSITIVE_KEYS")),
    }
    for directory, name in [("contract_console", "consoleKeys"), ("trader", "traderKeys")]:
        js = (root / "ui" / directory / "app.js").read_text()
        body = only(re.findall(r"const SENSITIVE_JSON_KEYS = new Set\(\[([^\]]+)\]\);", js), name)
        sets[name] = json.loads("[" + body.strip().removesuffix(",") + "]")
    out = [
        "-- Generated by scripts/check_privacy.py --write from public source expressions.",
        "import Std", "", "namespace SoraSwap.Privacy.Source", "",
    ]
    for name, keys in sets.items():
        if not keys or not all(re.fullmatch("[a-z0-9]+", key) for key in keys):
            raise ValueError(f"unexpected policy key in {name}")
        out += [f"def {name} : List String :=", "  " + json.dumps(sorted(keys)), ""]
    for name, module, fn in [
        ("denyConfig", config, "load_config"), ("denySigner", console, "read_signer_config_secure"),
        ("denyToken", config, "read_secret_token_file"),
    ]:
        prod = "" if name == "denyToken" else "(production : Bool) "
        out += [f"def {name} {prod}(mode links owner user : Nat) : Bool :=",
                "  " + private_file_guard(module, fn), ""]
    params = "(configured hasPrivate hasPublic hasAuthority hasNetwork : Bool)"
    if not same(result(function(console, "configured")), "self.config_path is not None"):
        raise ValueError("signer configuration presence check changed")
    checks = function(console, "require_bound_request_signer").body
    if not checks or not all(map(rejects, checks)):
        raise ValueError("bound signer guard changed")
    out += [
        f"def canCall {params} : Bool :=", "  " + guard(result(function(console, "can_call"))), "",
        f"def denyCall {params} (requested bound requestedEnv boundEnv : String) : Bool :=",
        "  " + " || ".join(guard(check.test) for check in checks), "",
        f"def domain : List UInt8 := {check_signing(console, auth)}", "",
        *proxy_guards(console),
        *signer_routes(console, ast.parse((scripts / "serve_trader_ui.py").read_text()),
                       ast.parse((scripts / "current_torii_contract.py").read_text()),
                       (scripts / "common.sh").read_text()),
        *console_storage((root / "ui/contract_console/app.js").read_text()),
        *trader_storage((root / "ui/trader/app.js").read_text()),
        *signing_command(auth),
        *detached_checks(console),
        *native_checks(console, (root / "tools/contract_deploy/src/call_intent.rs").read_text()),
        "inductive Input where", "  | visible (expression : String)",
        "  | callEnabled | authPresent | requestSignature | transactionSignature",
        "  | privateKey | credentials", "  deriving DecidableEq", "",
    ]
    for name, node in [
        ("snapshot", result(function(console, "signer_snapshot"))),
        ("metadata", assigned(function(config, "load_config"), "metadata")),
        ("headers", result(function(auth, "build_account_request_headers"))),
        ("submission", assigned(function(console, "execute_detached_contract_call"), "submission_request")),
    ]:
        out += [f"def {name} : List (String × Input) := [", "  " + ",\n  ".join(projection(node)), "]", ""]
    return "\n".join(out + ["end SoraSwap.Privacy.Source", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the Lean source projections")
    args = parser.parse_args()
    source = generate()
    if args.write:
        OUTPUT.write_text(source)
    elif source != OUTPUT.read_text():
        raise SystemExit("PrivacySource.lean is stale. Review changes before regenerating with --write.")
    print("Privacy source projections match signer, client, evidence and both UIs.")


if __name__ == "__main__":
    main()
