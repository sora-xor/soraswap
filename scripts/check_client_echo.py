"""Check the byte-oriented CLI credential guard and authenticated curl scan.

The token read prefix, validated metadata and CLI dispatch are checked by
check_file_identity and check_client_output. Match the remaining decoder,
the credential set, the limit and the producer's failure behavior here.
"""
from __future__ import annotations

import ast
from hashlib import sha256
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLIENT = ROOT / "scripts/secure_client_config.py"
SHELL = ROOT / "scripts/common.sh"
MODEL = ROOT / "formal/SoraSwap/ClientEcho.lean"
SHARED = ROOT / "formal/SoraSwap/ResponseTokens.lean"
CURL_HELPERS = ("complete_fanout", "read_curl_file", "write_curl_bytes", "write_curl_body")


def check_decoder(text: str):
    if text.count("def digit ") != 1 or text.count("private theorem digit_bounds ") != 1:
        raise ValueError("review escape decoder projection boundaries")
    body = text[text.index("def digit "):text.index("private theorem digit_bounds ")]
    if sha256(body.encode()).hexdigest() != "8d4816c6d93f4e1a80d34e07240be86f6823d4fc9bbd449ea0d8a58b4a6e7d8d":
        raise ValueError("review the one-pass byte decoder in OutputEscapes.lean")


def check_escape_binding(module: ast.Module):
    """Require a single direct import and reject shadowing of the shared decoder."""
    name = "_decode_output_escapes"
    matches = [alias for node in module.body if isinstance(node, ast.ImportFrom)
               and node.level == 0 and node.module == "secure_client_config"
               for alias in node.names if alias.name == name and not alias.asname]
    if len(matches) != 1:
        raise ValueError("review the JSON escape decoder binding")
    for node in ast.walk(module):
        if isinstance(node, ast.alias) and node is not matches[0]:
            if (node.asname or node.name.split(".")[0]) in ("*", name):
                raise ValueError("shadowed JSON escape decoder import")
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and node.name == name:
            raise ValueError("shadowed JSON escape decoder")
        if isinstance(node, ast.Name) and node.id == name and isinstance(node.ctx, (ast.Store, ast.Del)):
            raise ValueError("rebound JSON escape decoder")
    check_escape_source(CLIENT.read_text())


def check_escape_source(source: str):
    check_decoder(MODEL.with_name("OutputEscapes.lean").read_text())
    tree = ast.parse(source)
    functions = [n for n in tree.body
                 if isinstance(n, ast.FunctionDef) and n.name == "_decode_output_escapes"]
    pattern, expected = ast.parse(r'''_OUTPUT_ESCAPE = re.compile(
    rb'\\(?:["\\/bfnrt]'
    rb'|u[dD][89aAbB][0-9a-fA-F]{2}\\u[dD][c-fC-F][0-9a-fA-F]{2}'
    rb'|u[0-9a-fA-F]{4})'
)


def _decode_output_escapes(
    raw: bytes, *, cuts: tuple[tuple[bytes, bytes], ...] = (),
) -> bytes:
    """Decode one layer of JSON escapes in otherwise arbitrary diagnostic bytes."""
    short = {
        b'"': b'"', b"\\": b"\\", b"/": b"/", b"b": b"\b",
        b"f": b"\f", b"n": b"\n", b"r": b"\r", b"t": b"\t",
    }
    decoded = bytearray()
    view = memoryview(raw)
    cursor = 0
    for match in _OUTPUT_ESCAPE.finditer(raw):
        decoded.extend(view[cursor:match.start()])
        escape = match[0]
        # A fresh decoder copies an incomplete escape literally. Check for a
        # match spanning the decoded bytes and a proper prefix of this escape.
        if cuts:
            for left, right in cuts:
                if len(right) < len(escape) and escape.startswith(right) and decoded.endswith(left):
                    raise ConfigError("command output contained credential material and was suppressed")
        if len(escape) == 2:
            decoded.extend(short[escape[1:]])
        else:
            point = int(escape[2:6], 16)
            if len(escape) == 12:
                low = int(escape[8:12], 16)
                point = 0x10000 + ((point - 0xD800) << 10) + (low - 0xDC00)
            if 0xD800 <= point <= 0xDFFF:
                decoded.extend(escape)
            else:
                decoded.extend(chr(point).encode("utf-8"))
        cursor = match.end()
    if cursor == 0:
        return raw
    decoded.extend(view[cursor:])
    return bytes(decoded)
''').body
    assignments = [n for n in tree.body if ast.dump(n) == ast.dump(pattern)]
    if len(assignments) != 1:
        raise ValueError("review shared JSON escape pattern")
    target = assignments[0].targets[0]
    for node in ast.walk(tree):
        if node is target:
            continue
        if ((isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load) and node.id == target.id)
                or (isinstance(node, ast.alias) and (node.asname or node.name.split(".")[0]) == target.id)
                or getattr(node, "name", None) == target.id or getattr(node, "arg", None) == target.id
                or getattr(node, "rest", None) == target.id):
            raise ValueError("rebound JSON escape pattern")
    if len(functions) != 1 or ast.dump(functions[0]) != ast.dump(expected):
        raise ValueError("review diagnostic JSON escape decoder against OutputEscapes")


def check_inline(module: ast.Module, model: str) -> None:
    """Keep seed-only and key-pair extraction shared by both output guards."""
    helpers = [n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == "_ed25519_seed_token"]
    expected = ast.parse(r'''def _ed25519_seed_token(text: str) -> str | None:
    """Select the seed for redaction only. No key derivation or signing here."""
    body = text.removeprefix("ed25519:")
    if re.fullmatch(r"802620[0-9A-Fa-f]{64}", body):
        return body
    if re.fullmatch(r"802640[0-9A-Fa-f]{128}", body):
        return "802620" + body[6:70]
    return None
''').body[0]
    if len(helpers) != 1 or ast.dump(helpers[0]) != ast.dump(expected):
        raise ValueError("review Ed25519 seed selection in both output guards")
    projection = '''def bare (s : String) :=
  if s.toList.take 8 = "ed25519:".toList then String.ofList (s.toList.drop 8) else s

def token (digits : List Char) := String.ofList ("802620".toList ++ digits)

def split (s : String) : Option (String × Option String) :=
  if (parse .secret s).isSome then some (s,none) else
    let xs := s.toList
    let secret := token ((xs.drop 6).take 64)
    let pub := token (xs.drop 70)
    if xs.take 6 = "802640".toList ∧ (parse .secret secret).isSome ∧ (parse .secret pub).isSome
    then some (secret,some pub) else none

def normalize (s : String) := (split (bare s)).map Prod.fst'''
    if model.count("\n" + projection + "\n") != 1:
        raise ValueError("review the inline multihash projection in InlineKey.lean")


def check_seed_source(source: str):
    """Bind the shared seed checks used by diagnostics and public client fields."""
    check_escape_source(source)
    seed = MODEL.with_name("SeedEcho.lean").read_text()
    if seed.count("namespace Projection") != 1 or seed.count("end Projection") != 1:
        raise ValueError("review signing seed scan boundaries")
    body = seed[seed.index("namespace Projection"):seed.index("end Projection")]
    if sha256(body.encode()).hexdigest() != "d5d631e391bac989073f550b335e38ec9437903b629b256d037eef1fce618a84":
        raise ValueError("review the signing seed scan in SeedEcho.lean")
    module = ast.parse(source)
    check_inline(module, MODEL.with_name("InlineKey.lean").read_text())
    # Keep the bindings checked here in sync with the hashed curl helpers below.
    helpers = {"_seed_frame_match", "_check_output_fragments", "_walk_output_escapes", "event_restart_tails",
               "_contains_signing_seed", "_ed25519_seed_token", "_decode_output_escapes", "curl_auth_directive",
               "check_sent_auth", "_validate_auth", "assert_output_has_no_credentials",
               "identity", "_open_regular_nofollow", "_check_owned_output", "_read_complete",
               "release_curl_output", *CURL_HELPERS}
    imports = {"base64", "re", "os", "hmac", "stat"}
    protected = helpers | imports | {"bytes", "memoryview", "tuple", "range", "max", "len", "any",
                                    "map", "set", "frozenset", "zip", "dict"}
    seen = []
    defined = set()
    for node in ast.walk(module):
        if isinstance(node, ast.Name) and node.id in protected and not isinstance(node.ctx, ast.Load):
            raise ValueError("reassigned credential scan or curl binding")
        if isinstance(node, ast.Attribute) and not isinstance(node.ctx, ast.Load):
            root = node.value
            while isinstance(root, ast.Attribute):
                root = root.value
            if isinstance(root, ast.Name) and root.id in imports:
                raise ValueError("reassigned credential scan or curl dependency")
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and node.name in protected:
            if (node not in module.body or node.name not in helpers or node.name in defined
                    or not isinstance(node, ast.FunctionDef) or node.decorator_list):
                raise ValueError("shadowed credential scan or curl binding")
            defined.add(node.name)
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            for alias in node.names:
                binding = alias.asname or alias.name.split(".")[0]
                if binding in protected or binding == "*":
                    if (node not in module.body or not isinstance(node, ast.Import)
                            or binding not in imports or alias.name != binding or alias.asname):
                        raise ValueError("shadowed credential scan or curl import")
                    seen.append(binding)
    if sorted(seen) != sorted(imports) or defined != helpers:
        raise ValueError("review credential scan and curl bindings")
    reviewed = {
        "_check_output_fragments": "9bdc2db0a911ee92ab59060707372644f421d0f565c1ae4d5f320f1bec4f036e",
        "event_restart_tails": "b9c0aa6f6428ca7a7a70432c1514f2bf99f242fd381b6c573d71ffa460af0a6f",
        "_walk_output_escapes": "99bea4db3fe41af1440706da4659d2b6d977474917ff4807cc52a2c75834c7ca",
    }
    for node in module.body:
        if isinstance(node, ast.FunctionDef) and node.name in reviewed:
            if sha256(ast.get_source_segment(source, node).encode()).hexdigest() != reviewed[node.name]:
                raise ValueError("review reverse credential scan and bounded continuation windows")
    functions = [n for n in module.body if isinstance(n, ast.FunctionDef)
                 and n.name in ("_contains_signing_seed", "_seed_frame_match")]
    expected = ast.parse(r'''def _contains_signing_seed(token: str, raw: bytes, decoded: bytes) -> bool:
    """Detect an Ed25519 private multihash payload even when its tag was removed or changed."""
    if not re.fullmatch(r"802620[0-9A-Fa-f]{64}", token):
        return False
    seed = bytes.fromhex(token[6:])
    der = bytes.fromhex("302e020100300506032b657004220420") + seed
    # The standard Base64 spelling of 32 bytes has one trailing '='.
    encoded_seed = base64.b64encode(seed)[:-1]
    encoded_der = base64.b64encode(der)
    digits = seed.hex().encode("ascii")
    # A seed may be embedded at any of the three Base64 alignments.
    # First search for ten complete triples. On a hit, check every seed
    # bit, allowing only the adjoining bits of the surrounding bytes.
    blocks = tuple(base64.b64encode(seed[i:i + 30]) for i in range(3))
    table = bytes.maketrans(b"-_", b"+/")
    for stream in (raw, decoded):
        if seed in stream or encoded_seed in stream or encoded_der in stream or digits in stream.lower():
            return True
        compact = stream.translate(table, b" \t\n\v\f\r")
        if _seed_frame_match(seed, blocks, compact):
            return True
    return False


def _seed_frame_match(seed: bytes, blocks: tuple[bytes, ...], compact: bytes) -> bool:
    if not any(block in compact for block in blocks):
        return False
    # leading byte count, preceding residues, following residues,
    # step between following bytes, significant Base64 characters
    for offset, heads, tails, step, width in (
        (0, 1, 4, 64, 43), (1, 4, 1, 16, 43), (2, 16, 16, 16, 44),
    ):
        for head in range(heads):
            prefix = bytes([head]) * offset
            for tail in range(tails):
                encoded = base64.b64encode(prefix + seed + bytes([step * tail]))
                if encoded[offset:offset + width] in compact:
                    return True
    return False
''').body
    if list(map(ast.dump, functions)) != list(map(ast.dump, expected)):
        raise ValueError("review diagnostic and public key seed scanner against SeedEcho")


def check_curl_binding(text: str) -> None:
    if text.count("namespace Projection") != 1 or text.count("end Projection") != 1:
        raise ValueError("review curl credential binding boundaries")
    body = text[text.index("namespace Projection"):text.index("end Projection")]
    if sha256(body.encode()).hexdigest() != "75ff9369fb6f55eafbf10102cc0745eb631191dc5634c22035c6ace35b7d0272":
        raise ValueError("review authentication descriptor and scan in CurlBinding.lean")


def check(source: str, shell: str, model: str, shared: str):
    check_seed_source(source)
    check_curl_binding(MODEL.with_name("CurlBinding.lean").read_text())
    module = ast.parse(source)

    def function(name):
        items = [n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == name]
        if len(items) != 1 or items[0].decorator_list:
            raise ValueError(f"review {name}")
        return items[0]

    def same(nodes, expected, label):
        if [ast.dump(n) for n in nodes] != [ast.dump(n) for n in ast.parse(expected).body]:
            raise ValueError(f"review {label} against ClientEcho")

    values = [n for n in ast.walk(module) if isinstance(n, ast.Name)
              and isinstance(n.ctx, ast.Store) and n.id == "MAX_DIAGNOSTIC_BYTES"]
    assignments = [n for n in module.body if isinstance(n, ast.Assign)
                   and len(n.targets) == 1 and n.targets == values]
    if len(assignments) != 1 or type(limit := ast.literal_eval(assignments[0].value)) is not int or limit < 1:
        raise ValueError("review diagnostic byte limit")

    same(function("read_secret_token_file").body[2:], r"""try:
    text = raw.decode("utf-8")
except UnicodeDecodeError as exc:
    raise ConfigError("secret file must be UTF-8") from exc
lines = text.splitlines()
if len(lines) != 1 or not lines[0] or lines[0].strip() != lines[0]:
    raise ConfigError("secret file must contain exactly one non-empty token line")
return lines[0]
""", "token decoding")
    parser = function("build_parser").body
    same([n for n in parser if ast.unparse(n).startswith(("release =", "release.add_argument("))], r"""
release = subparsers.add_parser("release-curl-output")
release.add_argument("--config", required=True)
release.add_argument("--production", action="store_true")
release.add_argument("--status", type=int, required=True)
release.add_argument("--staged", nargs="+", required=True)
release.add_argument("targets", nargs="*")
""", "protected curl arguments")
    same([function("release_curl_output")], r'''def release_curl_output(args: argparse.Namespace, data: dict[str, Any], config: os.stat_result) -> int:
    """Scan and release the same immutable bytes, including on curl failure."""
    try:
        check_sent_auth(data)
        families = ["stdout", "stderr", "headers"] + ["response"] * len(args.targets)
        remaining = MAX_DIAGNOSTIC_BYTES
        files = []
        for path, family in zip(args.staged, families, strict=True):
            raw = read_curl_file(path, family, remaining)
            remaining -= len(raw)
            files.append(raw)
        assert_output_has_no_credentials(b"".join(files), data, secret_files=[])
        # A trailing backslash in one component can mask an escape in the next.
        for raw in files:
            assert_output_has_no_credentials(raw, data, secret_files=[])
        if args.status == 0 and not complete_fanout(files[2]):
            return 3
        # Delivery omits headers and writes the response files before the streams.
        # Also check each requested name across nonconsecutive writes.
        outputs = files[3:] + files[:2]
        for payload in outputs:
            assert_output_has_no_credentials(payload, data, secret_files=[], protect_prefixes=True)
        assert_output_has_no_credentials(b"".join(outputs), data, secret_files=[], protect_prefixes=True)
        assert_output_has_no_credentials(b"".join(files[:2]), data, secret_files=[], protect_prefixes=True)
        grouped: dict[str, list[bytes]] = {}
        for target, body in zip(args.targets, files[3:], strict=True):
            grouped.setdefault(target, []).append(body)
        for bodies in grouped.values():
            assert_output_has_no_credentials(b"".join(bodies), data, secret_files=[], protect_prefixes=True)
    except (ConfigError, OSError, ValueError):
        return 1
    try:
        for target, body in zip(args.targets, files[3:], strict=True):
            write_curl_body(target, body, config)
        write_curl_bytes(1, files[0])
        write_curl_bytes(2, files[1])
    except (ConfigError, OSError, ValueError):
        return 4
    return 0
''', "capture, checks and output order")
    same([n for n in function("main").body if isinstance(n, ast.If)
          and ast.unparse(n.test) == "args.command == 'release-curl-output'"], """
if args.command == "release-curl-output":
    return release_curl_output(args, data, config_stat)
""", "protected curl dispatch")
    implementation = "\n".join(ast.get_source_segment(source, function(name)) for name in CURL_HELPERS)
    if sha256(implementation.encode()).hexdigest() != "aa04d35028573d4d3f68004319f4aaf61d2f7686d1e9468694bde28c7a3d06f4":
        raise ValueError("review curl file identity, fanout validation and response writes")
    release = MODEL.with_name("CurlRelease.lean").read_text()
    projection = release[release.index("abbrev File"):release.index("end Projection")]
    if sha256(projection.encode()).hexdigest() != "e351e503cb3b0c50b6db3b0d24132830d9517bb22a92519df34ac1b3c4edec3e":
        raise ValueError("review capture and delivery in CurlRelease.lean")
    same([function("_validate_auth")], r"""def _validate_auth(data: dict[str, Any], *, scheme: str) -> dict[str, str] | None:
    auth = data.get("basic_auth")
    if auth is None:
        return None
    if not isinstance(auth, dict):
        raise ConfigError("client config basic_auth must be a table")
    if set(auth) != {"web_login", "password"}:
        raise ConfigError("client config basic_auth requires only web_login and password")
    login = _nonempty_string(auth.get("web_login"), "client config basic_auth.web_login")
    password = _nonempty_string(auth.get("password"), "client config basic_auth.password")
    if ":" in login:
        raise ConfigError("client config basic_auth.web_login must not contain ':'")
    if scheme != "https":
        raise ConfigError("client config basic_auth requires an HTTPS Torii URL")
    return {"web_login": login, "password": password}
""", "_validate_auth")
    same([function("curl_auth_directive")], r"""def curl_auth_directive(data: dict[str, Any]) -> str:
    auth = data.get("basic_auth")
    if auth is None:
        return ""
    joined = f"{auth['web_login']}:{auth['password']}"
    encoded = base64.b64encode(joined.encode("utf-8")).decode("ascii")
    return f'header = "Authorization: Basic {encoded}"'
""", "curl_auth_directive")
    same([function("check_sent_auth")], r"""def check_sent_auth(data: dict[str, Any]) -> None:
    # The first inspection and this validation are separate config reads.
    # Bind the scan to what was sent, including an explicit anonymous line.
    expected = (curl_auth_directive(data) + "\n").encode("ascii")
    try:
        with os.fdopen(3, "rb") as captured:
            sent = captured.read(len(expected) + 1)
    except OSError as exc:
        raise ConfigError("cannot read captured client authentication") from exc
    if not hmac.compare_digest(sent, expected):
        raise ConfigError("client authentication changed during the request")
""", "check_sent_auth")
    same([function("assert_output_has_no_credentials")], r"""def assert_output_has_no_credentials(
    raw: bytes,
    data: dict[str, Any],
    *,
    secret_files: list[str],
    protect_prefixes: bool = False,
) -> None:
    if len(raw) > MAX_DIAGNOSTIC_BYTES:
        raise ConfigError(f"command output exceeds {MAX_DIAGNOSTIC_BYTES} bytes")
    tokens: set[str] = set()
    account = data.get("account")
    if not isinstance(account, dict):
        raise ConfigError("client config account must be a table")
    private_key = account.get("private_key")
    if isinstance(private_key, str) and private_key:
        tokens.add(private_key)
        signing_key = private_key.strip()
        if _ed25519_seed_token(signing_key) is not None:
            tokens.add(signing_key)
    auth = data.get("basic_auth")
    if isinstance(auth, dict):
        login = auth.get("web_login")
        password = auth.get("password")
        if isinstance(login, str) and isinstance(password, str):
            joined = f"{login}:{password}"
            encoded = base64.b64encode(joined.encode("utf-8")).decode("ascii")
            tokens.update({password, joined, encoded, f"Basic {encoded}"})
    for path in secret_files:
        tokens.add(read_secret_token_file(path))

    seeds = {_ed25519_seed_token(token) for token in tokens}
    tokens.update(seed for seed in seeds if seed is not None)
    expanded = set(tokens)
    for token in tokens:
        expanded.add(json.dumps(token, ensure_ascii=True)[1:-1])
        expanded.add(urllib.parse.quote(token, safe=""))
        expanded.add(base64.b64encode(token.encode("utf-8")).decode("ascii"))
    for token in expanded:
        if token and token.encode("utf-8") in raw:
            raise ConfigError("command output contained credential material and was suppressed")
    if protect_prefixes:
        # A proper prefix of a JSON escape has at most eleven bytes. Only
        # text and raw seeds can contain a backslash. Full-token matches
        # wholly in either half are already checked by the two normal scans.
        words = [token.encode("utf-8") for token in expanded]
        words.extend(bytes.fromhex(seed[6:]) for seed in seeds if seed is not None)
        cuts = tuple(
            (word[:i], word[i:]) for word in words
            for i in range(max(1, len(word) - 11), len(word)) if word[i] == 92
        )
        decoded = _decode_output_escapes(raw, cuts=cuts)
    else:
        decoded = _decode_output_escapes(raw)
    for token in expanded:
        if token and token.encode("utf-8") in decoded:
            raise ConfigError("command output contained credential material and was suppressed")

    for token in tokens:
        if _contains_signing_seed(token, raw, decoded):
            raise ConfigError("command output contained credential material and was suppressed")
    if protect_prefixes:
        _check_output_fragments(raw, words, seeds, cuts)
""", "credential and encoding selection")
    same([n for n in function("main").body if isinstance(n, ast.If)
          and ast.unparse(n.test) == "args.command == 'assert-output-clean'"], r"""if args.command == "assert-output-clean":
    raw = sys.stdin.buffer.read(MAX_DIAGNOSTIC_BYTES + 1)
    if len(raw) > MAX_DIAGNOSTIC_BYTES:
        raise ConfigError(f"command output exceeds {MAX_DIAGNOSTIC_BYTES} bytes")
    assert_output_has_no_credentials(raw, data, secret_files=args.secret_file, protect_prefixes=True)
    return 0
""", "diagnostic input limit")

    wrapper = r'''soraswap_assert_client_output_clean() {
  local config="$1"
  shift
  local public_env secret_file
  local -a production_args secret_args

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  production_args=()
  [[ "$public_env" != "production" ]] || production_args=(--production)
  secret_args=()
  for secret_file in "$@"; do
    [[ -n "$secret_file" ]] || continue
    secret_args+=(--secret-file "$secret_file")
  done
  SORASWAP_PUBLIC_ENV="$public_env" \
    soraswap_secure_client_config_tool "$SORASWAP_ROOT" assert-output-clean \
      --config "$config" \
      "${production_args[@]}" \
      "${secret_args[@]}"
}'''
    curl_wrapper = r'''soraswap_release_curl_output() {
  local config="$1" public_env
  shift
  local -a production_args
  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  production_args=()
  [[ "$public_env" != "production" ]] || production_args=(--production)
  SORASWAP_PUBLIC_ENV="$public_env" \
    soraswap_secure_client_config_tool "$SORASWAP_ROOT" release-curl-output \
      --config "$config" "${production_args[@]}" "$@"
}'''
    scan = r'''    soraswap_release_curl_output "$config" --status "$curl_status" \
      --staged "$stdout_file" "$stderr_file" "$header_file" "${output_temp_files[@]}" \
      -- "${output_targets[@]}" 3< <(builtin printf '%s\n' "$auth_line") || release_status=$?'''
    if (shell.count("soraswap_assert_client_output_clean() {") != 1 or shell.count(wrapper) != 1
            or shell.count("soraswap_release_curl_output() {") != 1
            or shell.count(curl_wrapper) != 1 or shell.count(scan) != 1):
        raise ValueError("review the authenticated curl credential scan")
    # Pin the whole function so a second send, an early copy or a
    # diagnostic replay on a nonzero curl exit cannot precede the check.
    start = "soraswap_curl_for_config() {"
    if shell.count(start) != 1:
        raise ValueError("review the protected curl function")
    pos = shell.index(start)
    body = shell[pos:shell.index("\n}", pos) + 2]
    if sha256(body.encode()).hexdigest() != "0290fa296b4b204d7df8e6875afc88d14a09c9d4a3f62ec615c960a62e98c289":
        raise ValueError("review curl inspection, send, scan and release against CurlBinding")
    plan = MODEL.with_name("CurlPlan.lean").read_text()
    options = plan[plan.index("inductive Part"):plan.index("end Projection")]
    if sha256(options.encode()).hexdigest() != "3abb2c0529dd563d48ca10f390082d2f57ff32624aa948b476529baacebf5ceb":
        raise ValueError("review the protected request grammar in CurlPlan.lean")
    child = plan[plan.index("namespace Process"):plan.index("end Process")]
    if sha256(child.encode()).hexdigest() != "0dd90ef51716ad7e6ced05e6be8fda617eb42e5e638cc2441357d172ae4d20e6":
        raise ValueError("review child process argv and inheritance in CurlPlan.lean")
    pos = shell.index("soraswap_url_origin() {")
    url = shell[pos:shell.index("\n}", pos) + 2]
    if (shell.count("soraswap_url_origin() {") != 1 or
            sha256(url.encode()).hexdigest() != "a0b2b1b2d6bc04717e622dfbc96faeca9b7b53773fd25b3e16dca1608344edfa"):
        raise ValueError("review URL origin selection for the protected curl plan")
    # These shared definitions describe Basic auth and one encoding pass.
    for fragment in ('''def basicSeeds (c : Codecs) : Auth → List String
  | none => []
  | some (login, password) =>
    let joined := login ++ ":" ++ password
    let encoded := c.base64 joined
    [password, joined, encoded, "Basic " ++ encoded]''', '''def forms (c : Codecs) (s : String) :=
  [s, c.jsonEscape s, c.urlQuote s, c.base64 s]'''):
        if shared.count(fragment) != 1:
            raise ValueError("review the shared Basic or codec projection")
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    lean = re.sub(r"\n\n+", "\n\n", lean)
    projection = '''def utf8 (s : String) : Bytes := s.toUTF8.data.toList

namespace Projection

def maximum : Nat := LIMIT

def signerKey (s : String) := DecodedReply.trim AccessLog.Projection.space s

def original (c : Codecs) (k : Credentials) :=
  k.privateKey.toList.filter (fun s => !s.isEmpty) ++
  (k.privateKey.toList.map signerKey).filter (fun s => (InlineKey.normalize s).isSome) ++
  basicSeeds c k.login ++ k.files

def selected (c : Codecs) (k : Credentials) :=
  let tokens := original c k
  tokens ++ tokens.filterMap InlineKey.normalize

def expanded (c : Codecs) (k : Credentials) :=
  ((selected c k).flatMap (forms c)).filter (fun s => !s.isEmpty)

def clean (c : Codecs) (k : Credentials) (raw : Bytes) :=
  let read := raw.take (maximum + 1)
  decide (read.length ≤ maximum) &&
    !(expanded c k).any fun s => decide (List.IsInfix (utf8 s) read)

def stream : List (Bool × Bytes) → Bool × Bytes
  | [] => (true, [])
  | (false, bytes) :: _ => (false, bytes)
  | (true, bytes) :: rest =>
    let tail := stream rest
    (tail.1, bytes ++ tail.2)

def unescaped (c : Codecs) (k : Credentials) (raw : Bytes) :=
  let decoded := OutputEscapes.decode raw
  !(expanded c k).any fun s => decide (List.IsInfix (utf8 s) decoded)

def passed (c : Codecs) (k : Credentials) (files : List (Bool × Bytes)) :=
  let reader := stream files
  reader.1 && clean c k reader.2 && unescaped c k reader.2
    && SeedEcho.Projection.clean (selected c k) reader.2

end Projection'''.replace("LIMIT", str(limit))
    if lean.count("namespace Projection") != 1 or "\n" + projection + "\n" not in lean:
        raise ValueError("review the CLI token and stream projection")


if __name__ == "__main__":
    check(CLIENT.read_text(), SHELL.read_text(), MODEL.read_text(), SHARED.read_text())
    print("CLI credential variants, bounded input and protected curl scan match the reviewed projection")
