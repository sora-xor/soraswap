# SPDX-License-Identifier: Apache-2.0
"""Check the Basic pairs loaded into the shared console and trader registry.

The signer diagnostics projection checks the TOML read, absent-config branch
and SignerBinding return. Here we check the intervening login validation and
the selected pair's path into the registry. The wire and SSE checks cover
UTF-8 encoding and the Authorization header separately.
"""
import ast

from check_mutation_consent import match
from check_privacy import function, only, same
from check_signer_diagnostics import CONSOLE, project


def bindings(module, signer, loader, builder):
    decorator = only((alias for stmt in module.body if isinstance(stmt, ast.ImportFrom)
                      and stmt.module == "dataclasses" and not stmt.level for alias in stmt.names
                      if alias.name == "dataclass" and not alias.asname), "dataclass import")
    reviewed = {signer, loader, builder, decorator, function(module, "read_signer_config_secure")}
    protected = {node.name for node in reviewed} | {
        "ord", "any", "isinstance", "set", "str", "dict", "sorted", "ValueError", "*",
    }
    for node in ast.walk(module):
        if node in reviewed:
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
            if isinstance(node, ast.Attribute) and node.attr == "basic_auth":
                raise ValueError("reassigned Basic credentials")
            while isinstance(node, ast.Attribute):
                node = node.value
            name = node.id if isinstance(node, ast.Name) else None
        else:
            continue
        if name in protected:
            raise ValueError("shadowed profile login validation")


def check(source: str):
    project(source)
    module = ast.parse(source)
    loader = function(module, "load_signer_binding")
    builder = function(module, "build_signer_bindings")
    signer = only((n for n in module.body if isinstance(n, ast.ClassDef)
                   and n.name == "SignerBinding"), "SignerBinding")
    bindings(module, signer, loader, builder)
    if (signer.bases or signer.keywords or len(signer.decorator_list) != 1
            or not same(signer.decorator_list[0], "dataclass(repr=False, frozen=True)")
            or any(not isinstance(n, ast.AnnAssign) and not (
                isinstance(n, ast.FunctionDef) and n.name in {
                    "configured", "can_call", "can_authenticate_requests"}) for n in signer.body)):
        raise ValueError("review SignerBinding construction")
    match([n for n in signer.body if isinstance(n, ast.AnnAssign)
           and isinstance(n.target, ast.Name) and n.target.id == "basic_auth"],
          "basic_auth: tuple[str, str] | None", "Basic credential field")

    # project() fixes the preceding 14 and final 8 statements of the loader.
    match(loader.body[14:19], """
        raw_torii_url = config.get("torii_url")
        if raw_torii_url is None and environment != "production" and config.get("basic_auth") is None:
            torii_url = None
        else:
            if not isinstance(raw_torii_url, str):
                raise ValueError(f"torii_url in {config_label} must be a string")
            require_https = environment == "production" or config.get("basic_auth") is not None
            url_origin(raw_torii_url, require_https=require_https, require_root=environment == "production")
            torii_url = normalize_torii_url(raw_torii_url)
        basic_auth_cfg = config.get("basic_auth")
        basic_auth: tuple[str, str] | None = None
        if basic_auth_cfg is not None:
            if not isinstance(basic_auth_cfg, dict) or set(basic_auth_cfg) != {"web_login", "password"}:
                raise ValueError(f"basic_auth in {config_label} requires only web_login and password")
            login = basic_auth_cfg.get("web_login")
            password = basic_auth_cfg.get("password")
            if not isinstance(login, str) or not login or not isinstance(password, str) or not password:
                raise ValueError(f"basic_auth in {config_label} requires non-empty string values")
            if ":" in login or any(ord(char) < 0x20 or ord(char) == 0x7F for char in login + password):
                raise ValueError(f"basic_auth in {config_label} contains an invalid value")
            basic_auth = (login, password)
    """, "profile login validation")
    for stmt in loader.body[19:-8]:
        for node in ast.walk(stmt):
            if (isinstance(node, ast.Name) and node.id in {"basic_auth", "basic_auth_cfg", "login", "password"}
                    or isinstance(node, (ast.Import, ast.ImportFrom, ast.Try, ast.Match, ast.FunctionDef,
                                         ast.AsyncFunctionDef, ast.ClassDef))):
                raise ValueError("review Basic credentials after validation")

    if builder not in module.body:
        raise ValueError("missing shared signer registry")
    match([builder], """
        def build_signer_bindings(
            repo_root: Path, signer_assignments: dict[str, str], authority_assignments: dict[str, str],
            *, auto_discover: bool,
        ) -> dict[str, SignerBinding]:
            discovered_configs: dict[str, Path] = {}
            if auto_discover:
                for environment, candidate in candidate_default_signer_configs(repo_root).items():
                    if environment in signer_assignments:
                        continue
                    if config_supports_autodiscovery(candidate, environment, repo_root):
                        discovered_configs[environment] = candidate
            environments = set(discovered_configs) | set(signer_assignments) | set(authority_assignments)
            signers: dict[str, SignerBinding] = {}
            for environment in sorted(environments):
                explicit_path = signer_assignments.get(environment)
                config_path = explicit_path or (
                    str(discovered_configs[environment]) if environment in discovered_configs else None)
                if explicit_path:
                    source = "explicit"
                elif config_path is not None:
                    source = "auto"
                else:
                    source = "authority"
                signers[environment] = load_signer_binding(
                    environment=environment, config_path=config_path,
                    authority_override=authority_assignments.get(environment), source=source, repo_root=repo_root)
            return signers
    """, "profile registry")


if __name__ == "__main__":
    check(CONSOLE.read_text())
    print("Checked Basic login validation and profile registry construction")
