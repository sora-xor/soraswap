#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Source gate for the key role check before metadata and address conversion.

Reuse the identity, output and diagnostics checks for the full CLI dispatch,
treasury read, signer loader, placeholder handling and converter argv. Check
the additional guard, shell forwarding and the Lean projection here.
"""
import ast
from hashlib import sha256
from pathlib import Path
import re

import check_client_identity as identity
import check_client_output as output
from check_client_echo import check_seed_source
from check_client_output import block
import check_signer_diagnostics as diagnostics

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / "formal/SoraSwap/PublicKeyRole.lean"
CLIENT, CONSOLE, COMMON = identity.CLIENT, diagnostics.CONSOLE, identity.COMMON

# Exact reviewed functions, including argument order and failure propagation.
SHELL = {
    "soraswap_inspect_client_config": "5a8976f1dc3e3df55e94d81ea4158b04dd7050576eb92c6914498888d053b697",
    "account_public_key_from_config": "5a4b96917aa2e3880cec7f56553aea63640899322aebd7b4eaca347fb2692593",
    "authority_from_config": "7d62e639a659f4e4065987d3e666daf23fd1065a0f2b3ef7e8e8caa50d692a17",
    "account_for_public_key": "1dc747daa07f70d3906a49c7ad076766874c008afccc8f085abe6f59467ec563",
    "soraswap_select_treasury": "cdc941ab9db7597137fcfb665d0326e6b0485d35431d3e5e4cfab0b5f76d47ff",
}
PROJECTION = "5d2db24bbae7b94f00c7aef6808bc85c5da8a2eed2d62865567d7ea6186d0eb8"
PUBLICATION = "51352686e99c9e0749dd026e17399b8430356346e61aa6d47731a06f1f59d99e"
CLAIMS = "3a1cd3eb258420aed3292a80a50e56930cdd155efad1c57367f15ff02d5fce4a"


def require(ok, what):
    if not ok:
        raise ValueError(f"review {what} against SoraSwap.PublicKeyRole")


def claims(model):
    """Pin the protections and their hypotheses in addition to the executable checks."""
    rows = []
    for name in ("InlineSafe", "Safe"):
        matches = re.findall(rf"^def {name} [^\n]*(?:\n [^\n]*)*", model, re.M)
        require(len(matches) == 1, name)
        rows.append(matches[0])
    for name in (
        "length70 window_iff tagged_iff taggedPair_iff nibble normalized allowed_iff Safe.no_pair "
        "Safe.inline_bytes Safe.inline_no_seed Safe.no_seed Safe.seed_bytes Safe.separate released_iff published "
        "shell_forward agree rendered_keys treasury_keys treasury_inline_bytes treasury_forward "
        "first_line metadata_no_seed metadata_inline_bytes metadata_seed_bytes metadata_agree binding_fields"
    ).split():
        matches = re.findall(rf"^(?:private )?theorem {re.escape(name)}\b(?:(?!\n\S).)*? := by$",
                             model, re.M | re.S)
        require(len(matches) == 1, name)
        rows.append(matches[0])
    return "\n".join(rows)


def function(module, name):
    nodes = [node for node in module.body if isinstance(node, ast.FunctionDef) and node.name == name]
    require(len(nodes) == 1 and not nodes[0].decorator_list, name)
    return nodes[0]


def guard_binding(module, *, imported):
    name = "public_key_role_ok"
    reserved = {name} if imported else {name, "re"}
    definitions = []
    regex_imports = 0
    for n in ast.walk(module):
        if isinstance(n, ast.Name) and n.id in reserved:
            require(isinstance(n.ctx, ast.Load), "role guard reassignment")
        elif isinstance(n, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)) and n.name in reserved:
            require(n.name == name, "regex shadowing")
            definitions.append(n)
        elif isinstance(n, ast.arg) and n.arg in reserved:
            raise ValueError("role guard shadowed by parameter")
        elif isinstance(n, (ast.Import, ast.ImportFrom)):
            for alias in n.names:
                binding = alias.asname or alias.name.split(".")[0]
                require(binding != "*", "wildcard import")
                if not imported and binding == "re":
                    require(isinstance(n, ast.Import) and n in module.body
                            and alias.name == "re" and not alias.asname, "regex import")
                    regex_imports += 1
                if binding == name:
                    require(imported and isinstance(n, ast.ImportFrom) and n.module == "secure_client_config"
                            and n.level == 0 and alias.name == name and alias.asname is None
                            and n in module.body, "role guard import")
                    definitions.append(n)
    require(len(definitions) == 1 and isinstance(definitions[0], ast.ImportFrom) == imported,
            "role guard definition")
    require(imported or regex_imports == 1, "regex binding")


def check(client, console, shell, model):
    check_seed_source(client)
    identity.check(client, shell, identity.MODEL.read_text())
    output.check(client)
    diagnostics.check(console, diagnostics.MODEL.read_text())
    cli, web = ast.parse(client), ast.parse(console)
    guard_binding(cli, imported=False)
    guard_binding(web, imported=True)
    # The stdout projection ignores error text. These two errors must
    # never interpolate the rejected line or configuration.
    for node in ast.walk(function(cli, "main")):
        if (isinstance(node, ast.If) and isinstance(node.test, ast.UnaryOp)
                and isinstance(node.test.operand, ast.Call)
                and ast.unparse(node.test.operand.func) == "public_key_role_ok"):
            label = "metadata" if ast.unparse(node.test.operand.args[0]) == "rendered_metadata" else "origin"
            require(len(node.body) == 1 and isinstance(node.body[0], ast.Raise)
                    and node.body[0].cause is None
                    and ast.unparse(node.body[0].exc) == f"ConfigError('invalid public client {label}')",
                    "public metadata error")
    block([function(cli, "public_key_role_ok")], '''
        def public_key_role_ok(public_key: Any, private_key: Any) -> bool:
            """Keep private key material out of public fields without choosing an account scheme."""
            if public_key is None:
                return True
            if not isinstance(public_key, str) or any(ord(c) < 0x20 or ord(c) == 0x7F for c in public_key):
                return False
            if re.search(r"802620[0-9A-Fa-f]{64}|802640[0-9A-Fa-f]{128}", public_key):
                return False
            secret = private_key.strip() if isinstance(private_key, str) else ""
            if not secret:
                return True
            if public_key.strip() == secret:
                return False
            token = _ed25519_seed_token(secret)
            if token is not None:
                fold = str.maketrans("ABCDEF", "abcdef")
                if token[6:].translate(fold) in public_key.translate(fold):
                    return False
                try:
                    raw = public_key.encode("utf-8")
                    assert_output_has_no_credentials(
                        raw, {"account": {"private_key": token}}, secret_files=[], protect_prefixes=True,
                    )
                    decoded = _decode_output_escapes(raw)
                    if decoded != raw:
                        assert_output_has_no_credentials(
                            decoded, {"account": {"private_key": token}}, secret_files=[], protect_prefixes=True,
                        )
                except (UnicodeEncodeError, ConfigError, ValueError):
                    return False
            return True
    ''', "public key role guard")
    loader = function(cli, "load_config").body
    block(loader[-4:-2], '''
        if production:
            if parsed.scheme.lower() != "https":
                raise ConfigError("production client config torii_url must use https")
            if parsed.path not in {"", "/"}:
                raise ConfigError("production client config torii_url must be a Torii root URL")
            if account.get("chain_discriminant") is None:
                raise ConfigError("production account.chain_discriminant is required")
            for key in ("public_key", "private_key"):
                _nonempty_string(account.get(key), f"production client config account.{key}")
            _validate_production_identity(
                chain=chain, network_id=network_id, parsed=parsed, account=account, discriminant=discriminant,
                taira_chain_id=taira_chain_id, taira_network_id=taira_network_id,
                taira_discriminant=taira_discriminant)
        if not public_key_role_ok(account.get("public_key"), account.get("private_key")):
            raise ConfigError("invalid client config account.public_key")
    ''', "guard before metadata")
    metadata = loader[-2].value
    fields = dict(zip(map(ast.literal_eval, metadata.keys), map(ast.unparse, metadata.values), strict=True))
    require(fields.get("account_public_key") == "account.get('public_key')", "metadata key source")
    renderer = function(cli, "_render_config").body
    block(renderer[13:18], '''
        public_key = public_key_override or account.get("public_key")
        private_key = private_key_override or account.get("private_key")
        public_key = _nonempty_string(public_key, "client config account.public_key")
        private_key = _nonempty_string(private_key, "client config account.private_key")
        if not public_key_role_ok(public_key, private_key) or not public_key_role_ok(
            public_key, account.get("private_key")):
            raise ConfigError("invalid rendered account.public_key")
    ''', "rendered key pair")
    treasury = function(cli, "local_treasury").body[-6].body
    block(treasury[-3:-2], """
        if not public_key_role_ok(selected["account_public_key"], data["account"].get("private_key")):
            raise ConfigError("invalid local treasury public key")
    """, "original client guard on treasury output")
    require(not any(isinstance(n, ast.Name) and n.id in {"public_key", "private_key"}
                    for stmt in renderer[18:-3] for n in ast.walk(stmt)), "key replacement before rendering")
    block([function(web, "nonempty_string")], '''
        def nonempty_string(value: Any) -> str | None:
            return str(value).strip() if isinstance(value, str) and value.strip() else None
    ''', "signer input normalization")
    require(sum(isinstance(n, ast.Name) and n.id == "derive_authority_from_public_key"
                for n in ast.walk(web)) == 2, "converter callers")
    for name, digest in SHELL.items():
        matches = re.findall(rf"^{name}\(\) \{{.*?^\}}", shell, re.M | re.S)
        require(len(matches) == 1 and sha256(matches[0].encode()).hexdigest() == digest, name)
    require(model.count("namespace Projection") == model.count("end Projection") == 1,
            "model boundaries")
    body = model[model.index("namespace Projection"):model.index("end Projection")]
    require(sha256(body.encode()).hexdigest() == PROJECTION, "key selection, role guard or releases")
    require(model.count("namespace Publication") == model.count("end Publication") == 1,
            "publication boundaries")
    body = model[model.index("namespace Publication"):model.index("end Publication")]
    require(sha256(body.encode()).hexdigest() == PUBLICATION, "serialized metadata or signer endpoint")
    require(sha256(claims(model).encode()).hexdigest() == CLAIMS, "public field guarantees")


if __name__ == "__main__":
    check(CLIENT.read_text(), CONSOLE.read_text(), COMMON.read_text(), MODEL.read_text())
    print("Checked client and signer key selection, role guard, metadata and converter paths")
