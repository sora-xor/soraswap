"""Extract the signer warning path from the console without importing or running it.

Check the converter, TOML rejection and the configured loader's warning path.
The existing privacy check covers signer selection and the public snapshot.
File opening, successful config validation, the environment, and execution of
the external converter are outside this restricted projection.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
from string import Template
from textwrap import dedent

ROOT = Path(__file__).resolve().parents[1]
CONSOLE = ROOT / "scripts/serve_contract_console.py"
MODEL = ROOT / "formal/SoraSwap/SignerDiagnostics.lean"


def literal(node):
    if (not isinstance(node, ast.Constant) or type(node.value) is not str
            or not node.value or not node.value.isprintable()):
        raise ValueError("expected a literal signer diagnostic")
    return json.dumps(node.value, ensure_ascii=False)


def translate(name, node):
    if name == "command" and isinstance(node, ast.List):
        terms = {"str(iroha_cli)": "tool", "network_prefix": "networkPrefix", "public_key": "publicKey"}
        argv = [terms.get(ast.unparse(arg)) or literal(arg) for arg in node.elts]
        return "[" + ", ".join(argv) + "]"
    if name in {"publicWarning", "privateWarning", "endpointWarning"} and isinstance(node, ast.JoinedStr):
        if len(node.values) != 3 or ast.dump(node.values[1]) != ast.dump(
                ast.parse("f'{config_label}'", mode="eval").body.values[0]):
            raise ValueError("expected only the signer config basename")
        return literal(node.values[0]) + " ++ p.basename ++ " + literal(node.values[2])
    return literal(node)


def project(source: str) -> str:
    module = ast.parse(source)
    slots = {}

    def body(name, parameters):
        matches = [n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == name]
        if len(matches) != 1 or matches[0].decorator_list:
            raise ValueError(f"expected one undecorated {name}")
        args = matches[0].args
        if (args.posonlyargs or args.vararg or args.kwarg or args.kw_defaults.count(None) != len(args.kwonlyargs)
                or [a.arg for a in args.args + args.kwonlyargs] != parameters.split()
                or [ast.unparse(v) for v in args.defaults] != (["None"] if name.startswith("derive_") else [])):
            raise ValueError(f"unexpected signer parameters in {name}")
        return matches[0].body

    def match(actual, pattern):
        if isinstance(pattern, ast.Name) and pattern.id.startswith("SLOT_"):
            name = pattern.id[5:]
            expression = translate(name, actual)
            if slots.setdefault(name, expression) != expression:
                raise ValueError(f"inconsistent {name} in signer diagnostics")
            return
        if type(actual) is type(pattern):
            if isinstance(pattern, ast.AST):
                for field, expected in ast.iter_fields(pattern):
                    match(getattr(actual, field), expected)
                return
            if isinstance(pattern, list) and len(actual) == len(pattern):
                for x, y in zip(actual, pattern, strict=True):
                    match(x, y)
                return
            if actual == pattern:
                return
        raise ValueError("unreviewed control flow or expression in signer diagnostics")

    def block(actual, expected):
        match(actual, ast.parse(dedent(expected)).body)

    reader = body("read_signer_config_secure", "path environment repo_root")
    # check_file_identity covers opening, reading and closing the file.
    # Bind the decoder directly to that close, without a diagnostic gap.
    if len(reader) != 13 or not isinstance(reader[9], ast.Try):
        raise ValueError("unexpected statements between signer file read and decode")
    block(reader[9].finalbody, "os.close(fd)")
    block(reader[10:], """
        try:
            config = tomllib.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, tomllib.TOMLDecodeError):
            raise ValueError(SLOT_malformed) from None
        if not isinstance(config, dict):
            raise ValueError("signer config root must be a TOML table")
        return config
    """)
    block(body("derive_authority_from_public_key", "public_key environment configured_discriminant"), """
        if not public_key or not public_key_role_ok(public_key, None):
            return None, "invalid authority public key"
        explicit_cli = os.environ.get("SORASWAP_IROHA_CLI_BIN", "").strip()
        if explicit_cli:
            iroha_cli = Path(explicit_cli).expanduser().absolute()
        else:
            try:
                iroha_root = selected_iroha_root(REPO_ROOT)
            except ValueError:
                return None, SLOT_workspace
            debug_cli = iroha_root / "target" / "debug" / "iroha"
            release_cli = iroha_root / "target" / "release" / "iroha"
            iroha_cli = debug_cli if debug_cli.exists() else release_cli
        if not iroha_cli.is_file() or not os.access(iroha_cli, os.X_OK):
            return None, SLOT_executable
        try:
            network_prefix = infer_network_prefix(environment, configured_discriminant)
        except ValueError:
            return None, SLOT_prefix
        command = SLOT_command
        try:
            completed = subprocess.run(command, env={}, close_fds=True, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                       stderr=subprocess.DEVNULL, text=True, check=False, timeout=20)
        except Exception:
            return None, SLOT_failure
        if completed.returncode != 0:
            return None, SLOT_failure
        lines = [line.strip() for line in completed.stdout.splitlines() if line.strip()]
        if not lines:
            return None, SLOT_empty
        if not authority_matches(public_key, network_prefix, lines[-1]):
            return None, SLOT_failure
        return lines[-1], None
    """)
    loader = body("load_signer_binding", "environment config_path authority_override source repo_root")
    block(loader[:14], """
        warnings: list[str] = []
        if config_path is None:
            return SignerBinding(environment=environment, config_path=None, authority=authority_override,
                torii_url=None, network_id=None, private_key=None, public_key=None, basic_auth=None,
                warnings=warnings, source=source)
        resolved_path = Path(config_path).expanduser()
        if not resolved_path.is_absolute():
            resolved_path = Path.cwd() / resolved_path
        resolved_path = resolved_path.absolute()
        config_label = resolved_path.name
        config = read_signer_config_secure(resolved_path, environment, repo_root)
        try:
            network_id = resolve_network_id(config, resolved_path)
        except ConfigError as exc:
            raise ValueError(str(exc)) from exc
        account = config.get("account")
        if not isinstance(account, dict):
            raise ValueError(f"account in {config_label} must be a table")
        public_key = nonempty_string(account.get("public_key"))
        private_key = nonempty_string(account.get("private_key"))
        if not public_key or not private_key:
            raise ValueError(f"account in {config_label} requires non-empty public_key and private_key")
        if not public_key_role_ok(public_key, private_key):
            raise ValueError("invalid signer account.public_key")
    """)
    # The rest of the config checks provide inputs to this projection.
    for statement in loader[14:-8]:
        for node in ast.walk(statement):
            if isinstance(node, (ast.Return, ast.Yield, ast.YieldFrom)) or (
                isinstance(node, ast.Name) and node.id in {
                    "warnings", "authority_override", "public_key", "private_key",
                    "derive_authority_from_public_key",
                }
            ) or (isinstance(node, ast.Name) and node.id == "config_label" and not isinstance(node.ctx, ast.Load)):
                raise ValueError("unexpected signer diagnostic input or exit before derivation")
    block(loader[-8:], """
        if not public_key_role_ok(torii_url, private_key) or not public_key_role_ok(network_id, private_key):
            raise ValueError("invalid public signer endpoint or network")
        if isinstance(public_key, str) and looks_like_placeholder(public_key):
            warnings.append(SLOT_publicWarning)
            public_key = None
        if isinstance(private_key, str) and looks_like_placeholder(private_key):
            warnings.append(SLOT_privateWarning)
            private_key = None
        if environment in PUBLIC_MUTATION_ENVIRONMENTS and torii_url and looks_like_reserved_public_endpoint(torii_url):
            warnings.append(SLOT_endpointWarning)
            torii_url = None
        authority = authority_override
        if public_key:
            if chain_discriminant is None:
                derived_authority, warning = derive_authority_from_public_key(str(public_key), environment)
            else:
                derived_authority, warning = derive_authority_from_public_key(str(public_key), environment, chain_discriminant)
            if warning:
                warnings.append(warning)
            if authority_override is not None:
                if derived_authority is None:
                    raise ValueError(SLOT_unverified)
                if authority_override != derived_authority:
                    raise ValueError(SLOT_mismatch)
            authority = derived_authority
        if authority is None:
            warnings.append(SLOT_noAuthority)
        return SignerBinding(environment=environment, config_path=resolved_path, authority=authority,
                torii_url=torii_url, network_id=str(network_id), private_key=str(private_key) if private_key else None,
                public_key=str(public_key) if public_key else None, basic_auth=basic_auth, warnings=warnings,
                source=source, chain_discriminant=chain_discriminant)
    """)
    return PROJECTION.substitute(slots)


PROJECTION = Template("""namespace Projection

def command (tool networkPrefix publicKey : String) :=
  $command

def convert : Run → Option String × Option String
  | .workspace _ => (none, some $workspace)
  | .executable _ => (none, some $executable)
  | .invalidPrefix _ => (none, some $prefix)
  | .exception _ => (none, some $failure)
  | .finished code lines _ =>
    if code ≠ 0 then (none, some $failure)
    else match lines.reverse with
      | [] => (none, some $empty)
      | last :: _ => (some last, none)

def warnings (p : Flags) : List String :=
  (if p.publicPlaceholder then [$publicWarning] else []) ++
  (if p.privatePlaceholder then [$privateWarning] else []) ++
  (if p.reservedEndpoint then [$endpointWarning] else [])

def finish (p : Flags) (authority warning : Option String) : Report :=
  let initial := warnings p ++ warning.toList
  (authority, if authority.isNone then initial ++ [$noAuthority] else initial)

def bind (p : Flags) (derived warning : Option String) : Except String Report :=
  if p.publicPlaceholder then .ok (finish p p.requested none)
  else if p.requested.isSome then
    if derived.isNone then .error $unverified
    else if p.requested ≠ derived then .error $mismatch
    else .ok (finish p derived warning)
  else .ok (finish p derived warning)

def load (p : Flags) : Outcome → Except String Report
  | .malformed _ => .error $malformed
  | .parsed run => bind p (convert run).1 (convert run).2

end Projection""")


def check(source: str, model: str):
    projection = project(source)
    if model.count("namespace Projection") != 1 or "\n" + projection + "\n" not in model:
        raise ValueError("review signer diagnostics against SignerDiagnostics.lean")


if __name__ == "__main__":
    check(CONSOLE.read_text(), MODEL.read_text())
    print("Signer parser rejection, authority conversion and warnings match the Lean projection")
