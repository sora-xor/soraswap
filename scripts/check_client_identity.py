"""Check the selected testnet identity controls against SoraSwap.ClientIdentity.

Read repository source only. The shell projection covers argument defaults
and forwarding. It does not prove which executable, environment or flags a
caller chooses. The Python comparison ignores diagnostic text on rejection.
"""

import ast
import json
from pathlib import Path
import re

from check_client_output import StripErrors, block, check as check_output

ROOT = Path(__file__).resolve().parents[1]
CLIENT = ROOT / "scripts/secure_client_config.py"
COMMON = ROOT / "scripts/common.sh"
MODEL = ROOT / "formal/SoraSwap/ClientIdentity.lean"


def require(test, where):
    if not test:
        raise ValueError(f"review {where} against SoraSwap.ClientIdentity")


def defaults(shell):
    values = []
    for key in ("CHAIN_ID", "NETWORK_ID", "CHAIN_DISCRIMINANT"):
        name = f"SORASWAP_TESTNET_{key}_DEFAULT"
        lines = re.findall(rf'^{name}="([A-Za-z0-9:#-]+)"$', shell, re.M)
        require(len(lines) == 1 and shell.count(name + "=") == 1, name)
        values.append(lines[0])
    wrapper = r'''soraswap_secure_client_config_tool() {
  local root="${1:-$SORASWAP_ROOT}"
  shift

  python3 "$SORASWAP_SECURE_CLIENT_CONFIG_TOOL" \
    --repo-root "$root" \
    --public-env "${SORASWAP_PUBLIC_ENV:-}" \
    --taira-chain-id "$SORASWAP_TESTNET_CHAIN_ID_DEFAULT" \
    --taira-network-id "$SORASWAP_TESTNET_NETWORK_ID_DEFAULT" \
    --taira-discriminant "$SORASWAP_TESTNET_CHAIN_DISCRIMINANT_DEFAULT" \
    "$@"
}'''
    require(wrapper in shell and shell.count("soraswap_secure_client_config_tool()") == 1,
            "testnet flag forwarding")
    return values


def projection(source, shell):
    # Reuse the gate for the complete dispatch, inspect and key outputs,
    # stdin key overrides, rendered account fields and owned-file sink.
    check_output(source)
    module = StripErrors().visit(ast.parse(source))

    def body(name, positional):
        nodes = [n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == name]
        require(len(nodes) == 1 and not nodes[0].decorator_list, name)
        args = nodes[0].args
        require(not args.posonlyargs and [a.arg for a in args.args] == positional.split(), name)
        return nodes[0].body

    block(body("build_parser", "")[:7], """
        parser = argparse.ArgumentParser()
        parser.add_argument("--repo-root", required=True)
        parser.add_argument("--public-env", default="")
        parser.add_argument("--taira-chain-id", required=True)
        parser.add_argument("--taira-network-id", required=True)
        parser.add_argument("--taira-discriminant", type=int, required=True)
        subparsers = parser.add_subparsers(dest="command", required=True)
    """, "identity arguments")
    account = body("resolve_account_discriminant", "account")
    block(account, """
        explicit = account.get("chain_discriminant")
        if explicit is not None and (type(explicit) is not int or not 1 <= explicit <= 65535):
            raise
        profile = account.get("profile", "")
        if not isinstance(profile, str):
            raise
        name = profile.strip().lower()
        if not name:
            return explicit
        expected = {"taira": 369, "minamoto": 753}.get(name)
        if expected is None:
            raise
        if explicit is not None and explicit != expected:
            raise
        return expected
    """, "account profile resolution")
    block(body("_nonempty_string", "value label"), """
        if not isinstance(value, str) or not value:
            raise
        if any(ord(char) < 0x20 or ord(char) == 0x7F for char in value):
            raise
        return value
    """, "literal identity strings")
    block(body("_canonical_network_id", "value label"), """
        network_id = _nonempty_string(value, label)
        if NETWORK_ID_RE.fullmatch(network_id) is None:
            raise
        literal, checksum = network_id.split("#")
        if binascii.crc_hqx(literal.encode("ascii"), 0xFFFF) != int(checksum, 16) or int(literal[-1], 16) & 1 == 0:
            raise
        return network_id
    """, "network identity")
    resolver = body("resolve_network_id", "data config_path")
    require(isinstance(resolver[0], ast.Expr) and isinstance(resolver[0].value, ast.Constant),
            "network_id_file docstring")
    block(resolver[1:], r"""
        if "network_id_file" not in data:
            if "network_id" not in data:
                raise
            return _canonical_network_id(data["network_id"], "client config network_id")
        if "network_id" in data:
            raise
        name = _nonempty_string(data["network_id_file"], "network_id_file")
        file_path = config_path.parent / name
        try:
            fd, before = _open_regular_nofollow(str(file_path), repo_root=None)
            try:
                content = _read_complete(fd, maximum=512)
                if identity(before) != identity(os.fstat(fd)):
                    raise
            finally:
                os.close(fd)
            encoded = content.decode("ascii")
        except (OSError, UnicodeError) as exc:
            raise
        if not encoded.endswith("\n"):
            raise
        return _canonical_network_id(encoded[:-1], "network_id_file")
    """, "network file resolution")

    loader = body("load_config", "path")
    require(len(loader) == 16 and isinstance(loader[12], ast.If) and
            ast.unparse(loader[12].test) == "production" and not loader[12].orelse,
            "nonproduction loader path")
    block(loader[3:12], """
        try:
            data = tomllib.loads(text)
        except tomllib.TOMLDecodeError as exc:
            raise
        if not isinstance(data, dict):
            raise
        torii_url, parsed, origin = _parse_http_url(data.get("torii_url"), "client config torii_url")
        auth = _validate_auth(data, scheme=parsed.scheme.lower())
        chain = _nonempty_string(data.get("chain"), "client config chain")
        network_id = resolve_network_id(data, Path(path).absolute())
        account = data.get("account")
        if not isinstance(account, dict):
            raise
        try:
            discriminant = resolve_account_discriminant(account)
        except ValueError as exc:
            raise
    """, "identity loading")
    block(loader[13:14], """
        if not public_key_role_ok(account.get("public_key"), account.get("private_key")):
            raise
    """, "public key role verification")
    assign = loader[14]
    require(isinstance(assign, ast.Assign) and len(assign.targets) == 1 and
            ast.unparse(assign.targets[0]) == "metadata" and isinstance(assign.value, ast.Dict),
            "identity metadata")
    keys = [ast.literal_eval(k) for k in assign.value.keys]
    require(len(keys) == len(set(keys)), "unambiguous metadata")
    fields = dict(zip(keys, map(ast.unparse, assign.value.values)))
    require(fields.get("chain") == "chain" and fields.get("network_id") == "network_id" and
            fields.get("chain_discriminant") == "discriminant", "metadata identity fields")
    block(loader[-1:], "return data, opened, metadata", "loader result")
    guard = body("_validate_taira_identity",
                 "account metadata taira_chain_id taira_network_id taira_discriminant")
    block(guard, """
        retired_overrides = [name for name in ("SORASWAP_TESTNET_CHAIN_ID", "SORASWAP_TESTNET_CHAIN_DISCRIMINANT")
                             if name in os.environ]
        if retired_overrides:
            raise
        chain = metadata["chain"]
        if chain != taira_chain_id:
            label = chain if re.fullmatch(r"[A-Za-z0-9_-]{1,64}", chain) else "<invalid>"
            raise
        if metadata["network_id"] != taira_network_id:
            raise
        if metadata["chain_discriminant"] is None:
            if str(account.get("profile") or "").strip().lower() != "taira":
                raise
        elif metadata["chain_discriminant"] != taira_discriminant:
            raise
    """, "testnet identity guard")
    renderer = body("_render_config", "data metadata")
    require(len(renderer) == 35 and isinstance(renderer[10], ast.If)
            and ast.unparse(renderer[10].test) == "public_env == 'testnet'", "testnet render branch")
    block(renderer[:10], """
        account = data.get("account")
        if not isinstance(account, dict):
            raise
        chain = metadata["chain"]
        network_id = metadata["network_id"]
        torii_url = metadata["torii_url"]
        configured_origin = metadata["torii_origin"]
        auth = data.get("basic_auth")
        torii_override = os.environ.get("SORASWAP_TORII_URL", "")
        if torii_override:
            torii_url, override_parts, override_origin = _parse_http_url(torii_override, "Torii override")
            if auth is not None and override_origin != configured_origin:
                raise
            if public_env == "production":
                if override_parts.scheme.lower() != "https" or override_parts.path not in {"", "/"}:
                    raise
                if override_origin != configured_origin:
                    raise
        configured_discriminant = metadata["chain_discriminant"]
    """, "render input")
    block(renderer[10].body, """
        _validate_taira_identity(account, metadata, taira_chain_id, taira_network_id, taira_discriminant)
        discriminant = taira_discriminant
    """, "testnet validation before materialization")
    block(renderer[11:13], """
        if not isinstance(discriminant, int) or isinstance(discriminant, bool) or not 1 <= discriminant <= 65535:
            raise
        chain = _nonempty_string(chain, "rendered client config chain")
    """, "rendered identity")
    block(renderer[17:18], """
        if not public_key_role_ok(public_key, private_key) or not public_key_role_ok(
            public_key, account.get("private_key")):
            raise
    """, "rendered public key role")
    block(renderer[29:32], """
        lines = [f"chain = {_toml_string(chain)}", f"network_id = {_toml_string(network_id)}",
                 f"torii_url = {_toml_string(torii_url)}"]
        if "http_transport_policy" in data:
            policy = data["http_transport_policy"]
            if policy not in ("ordinary", "direct_loopback"):
                raise
            lines.append(f"http_transport_policy = {_toml_string(policy)}")
        if request_timeout_ms is not None:
            lines.append(f"torii_request_timeout_ms = {request_timeout_ms}")
    """, "rendered network fields")
    for statement in renderer[13:29]:
        for node in ast.walk(statement):
            if isinstance(node, ast.Name):
                require(node.id not in {"chain", "network_id", "metadata", "discriminant", "public_env",
                                        "taira_chain_id", "taira_network_id", "taira_discriminant"},
                        "unexpected identity access during key and timeout selection")
    for stmts in (loader, renderer):
        require(sum(isinstance(n, ast.Return) for stmt in stmts for n in ast.walk(stmt)) == 1,
                "unexpected result path")
    chain, network, number = defaults(shell)
    profiles = ast.literal_eval(account[6].value.func.value)
    retired = ast.literal_eval(guard[0].value.generators[0].iter)
    return f'''namespace Source

def taira : Identity :=
  ⟨"{chain}",
   "{network}", {number}⟩

def retired := {json.dumps(retired)}

def expected (name : String) : Option Int :=
  if name = "taira" then some {profiles["taira"]} else if name = "minamoto" then some {profiles["minamoto"]} else none

end Source'''


def check(source, shell, model):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    require(lean.count("namespace Source") == 1 and projection(source, shell) in lean,
            "testnet identity projection")


if __name__ == "__main__":
    check(CLIENT.read_text(), COMMON.read_text(), MODEL.read_text())
    print("Testnet identity arguments, loader, guard and materialization match the Lean projection")
