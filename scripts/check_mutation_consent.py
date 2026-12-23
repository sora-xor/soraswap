"""Bind public mutation consent and endpoint selection to both browser routes."""
import ast
import re
from textwrap import dedent

from check_privacy import ROOT, assigned, browser_routes, calls, function, only, same, writes

CONSOLE = ROOT / "scripts/serve_contract_console.py"
TRADER = ROOT / "scripts/serve_trader_ui.py"
MODEL = ROOT / "formal/SoraSwap/MutationConsent.lean"


def body(module, name, parameters):
    fn = function(module, name)
    if (fn.decorator_list or [a.arg for a in fn.args.args] != parameters.split()
            or fn.args.vararg or fn.args.kwarg or fn.args.kwonlyargs or fn.args.posonlyargs):
        raise ValueError(f"unexpected parameters on {name}")
    return fn.body


def match(actual, expected, part):
    if [ast.dump(s) for s in actual] != [ast.dump(s) for s in ast.parse(dedent(expected)).body]:
        raise ValueError(f"review the mutation gate in {part}")


def policy(console):
    if not same(assigned(console, "PUBLIC_MUTATION_ENVIRONMENTS"), "{'testnet', 'production'}"):
        raise ValueError("changed public deployment labels")
    selection = body(console, "mutation_policy_for_environment", "environment")
    expr = assigned(function(console, "mutation_policy_for_environment"), "flag")
    if not isinstance(expr, ast.IfExp):
        raise ValueError("unexpected mutation flag selection")
    flags = []
    for value in (expr.body, expr.orelse):
        if not (isinstance(value, ast.Constant) and isinstance(value.value, str)
                and re.fullmatch("SORASWAP_ALLOW_[A-Z]+_MUTATIONS", value.value)):
            raise ValueError("expected a literal mutation flag")
        flags.append(value.value)
    prod, test = flags
    match(selection, """
        normalized_environment = environment.strip().lower()
        if normalized_environment == "local":
            return {"name": "local", "allowed": True, "requires_flag": False, "flag": None,
                    "reason": "local environments permit signed mutations by default"}
        if normalized_environment in {"testnet", "production"}:
            flag = "@prod" if normalized_environment == "production" else "@test"
            enabled = os.environ.get(flag) == "1"
            return {"name": normalized_environment or "testnet", "allowed": enabled,
                    "requires_flag": True, "flag": flag, "reason": "signed public-environment mutations are disabled until "
                    f"{flag}=1 is exported before starting the console"}
        return {"name": "custom", "allowed": True, "requires_flag": False, "flag": None,
                "reason": "custom non-public environments may permit signed mutations"}
    """.replace("@prod", prod).replace("@test", test), "environment policy")
    match(body(console, "mutation_enabled_public_deployment_evidence_issues", "state"), """
        issues: list[str] = []
        for environment in state.list_environments():
            if environment not in PUBLIC_MUTATION_ENVIRONMENTS:
                continue
            policy = mutation_policy_for_environment(environment)
            if not bool(policy.get("allowed")):
                continue
            issues.extend(public_deployment_evidence_issues(state.repo_root, environment))
        return issues
    """, "startup evidence selection")
    return prod, test


EMPTY_SIGNER = """SignerBinding(environment=environment, config_path=None, authority=None,
    torii_url=None, network_id=None, private_key=None, public_key=None, basic_auth=None,
    warnings=[], source="none")"""


def catalog(console, trader):
    validator = function(console, "validate_manifest_numeric_arguments")
    record = only((x for x in ast.walk(validator)
                   if isinstance(x, ast.Name) and x.id == "environment_record"), "numeric validator input")
    if not any(same(call, "environment_record.get('contracts')") and call.func.value is record
               for call in calls(validator, "get")):
        raise ValueError("numeric validation may only read the contracts list from the selected environment")
    lookup = body(console, "load_environment", "self environment")
    prefix = ast.Module(body=lookup[:-11], type_ignores=[])
    if writes(prefix, "environment") or any(isinstance(x, ast.Return) for x in ast.walk(prefix)):
        raise ValueError("catalog must preserve the input environment")
    match(lookup[-11:-10], "signer = self.signers.get(environment) or " + EMPTY_SIGNER, "catalog signer")
    match(lookup[-10:], """
        deployment_torii_url = normalize_torii_url(chain_fingerprint.get("torii_url") if chain_fingerprint else None)
        effective_torii_url = deployment_torii_url or signer.torii_url
        torii_url_source = "deployment" if deployment_torii_url else ("signer" if signer.torii_url else "none")
        mutation_policy = mutation_policy_for_environment(environment)
        warnings = [redact_local_warning_paths(warning) for warning in signer.warnings]
        torii_binding_valid = True
        if deployment_torii_url:
            try:
                if (environment == "production" and isinstance(chain_fingerprint, dict) and
                        chain_fingerprint.get("chain") == TAIRA_CHAIN_ID):
                    raise ValueError("production deployment evidence identifies the canonical Taira chain")
                deployment_origin = url_origin(deployment_torii_url, require_https=environment == "production",
                                                require_root=environment == "production")
                deployment_host = (urllib.parse.urlsplit(deployment_torii_url).hostname or "").lower().rstrip(".")
                if environment == "production" and (deployment_host == "taira.sora.org" or
                                                     deployment_host.endswith(".taira.sora.org")):
                    raise ValueError("production deployment evidence identifies Taira")
            except ValueError as exc:
                torii_binding_valid = False
                effective_torii_url = None
                warnings.append(f"deployment Torii URL is unsafe: {exc}")
                deployment_origin = ""
        else:
            deployment_origin = ""
        if deployment_torii_url and signer.torii_url:
            try:
                signer_origin = url_origin(signer.torii_url,
                    require_https=environment == "production" or signer.basic_auth is not None,
                    require_root=environment == "production")
            except ValueError as exc:
                signer_origin = ""
                torii_binding_valid = False
                effective_torii_url = None
                warnings.append(f"signer Torii URL is unsafe: {exc}")
            if deployment_origin != signer_origin:
                torii_binding_valid = False
                effective_torii_url = None
                warnings.append("signer config Torii origin differs from deployment; refusing proxy requests")
        if signer.basic_auth is not None and not signer.torii_url:
            torii_binding_valid = False
            effective_torii_url = None
            warnings.append("Basic Auth requires a configured signer Torii origin; refusing proxy requests")
        return {"name": environment, "torii_url": effective_torii_url, "torii_url_source": torii_url_source,
                "torii_binding_valid": torii_binding_valid, "mutation_policy": mutation_policy,
                "chain_fingerprint": chain_fingerprint, "contracts": contracts,
                "signer": {**signer_snapshot(signer), "warnings": warnings}}
    """, "deployment and signer origin comparison")
    match(body(trader, "load_environment", "self environment"), """
        loaded = self.contract_console_state.load_environment(environment)
        preferred_contract = next((contract for contract in loaded.get("contracts") or []
                                   if contract.get("contract_key") == DEFAULT_ROUTER_CONTRACT_KEY), None)
        loaded["preferred_contract_key"] = DEFAULT_ROUTER_CONTRACT_KEY
        loaded["preferred_contract"] = preferred_contract
        return loaded
    """, "trader catalog")
    match(body(trader, "resolve_proxy_environment", "self environment"), """
        if not environment:
            raise ValueError("environment is required")
        env_record, signer = self.state.resolve_environment(environment)
        torii_url = contract_console.normalize_torii_url(env_record.get("torii_url"))
        if not torii_url:
            raise ValueError(f"no Torii URL is known for environment {environment}")
        return env_record, signer, torii_url
    """, "trader selection")


def handlers(module, trader):
    browser_routes(module, trader=trader)
    lib = "contract_console." if trader else ""
    parent = "contract_console_state." if trader else ""
    state = "TraderUiState" if trader else "ContractConsoleState"
    server = "FastThreadingHTTPServer" if trader else "ThreadingHTTPServer"
    handler = "TraderUiHandler" if trader else "ContractConsoleHandler"
    # The browser JSON writer reads the same registry as both resolvers,
    # including when an error is returned before selecting any environment.
    def member(owner, name):
        cls = only((n for n in module.body if isinstance(n, ast.ClassDef) and n.name == owner), owner)
        return only((n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == name), name)

    match([member(handler, "send_error")], f"""
        def send_error(self, code: int, message: str | None = None, explain: str | None = None) -> None:
            {lib}send_browser_error(self, code)
    """, "HTTP error suppression")
    match([member(handler, "state")], f"""
        @property
        def state(self) -> {state}:
            return self.server.state
    """, "handler registry")
    if trader:
        match([member(state, "__init__"), member(state, "signers")], """
            def __init__(self, repo_root: Path, signers: dict[str, contract_console.SignerBinding]) -> None:
                self.repo_root = repo_root
                self.ui_root = repo_root / "ui" / "trader"
                self.contract_console_state = contract_console.ContractConsoleState(repo_root, signers)

            @property
            def signers(self) -> dict[str, contract_console.SignerBinding]:
                return self.contract_console_state.signers
        """, "trader registry")
    else:
        match([member(state, "__init__")], """
            def __init__(self, repo_root: Path, signers: dict[str, SignerBinding]) -> None:
                self.repo_root = repo_root
                self.deployments_root = repo_root / "deployments"
                self.ui_root = repo_root / "ui" / "contract_console"
                self.signers = signers
        """, "console registry")
    main = body(module, "main", "argv")
    receiver = "state.contract_console_state" if trader else "state"
    match(main[4:6], f"""
        state = {state}(REPO_ROOT, signers)
        evidence_issues = {lib}mutation_enabled_public_deployment_evidence_issues({receiver})
    """, "startup selection")
    gate = main[6]
    if not (isinstance(gate, ast.If) and same(gate.test, "evidence_issues") and not gate.orelse
            and isinstance(gate.body[-1], ast.Return) and same(gate.body[-1].value, "1")
            and len(calls(module, server)) == 1 and len(calls(module, "serve_forever")) == 1
            and calls(module, "serve_forever")[0].lineno > main[8].lineno):
        raise ValueError("startup evidence errors must stop the server")
    match(main[7:9], f"""
        server = {server}((args.host, args.port), {handler})
        server.state = state
    """, "server state")
    match(body(module, "resolve_environment", "self environment"),
          "loaded = self.load_environment(environment)\n"
          f"signer = self.{parent}signers.get(environment) or {lib}{EMPTY_SIGNER}\n"
          f"return loaded, {lib}with_profile_guards(signer, self.{parent}signers)", "signer and policy lookup")
    match(body(module, "require_mutations_allowed", "self env_record"), """
        policy = env_record.get("mutation_policy") or {}
        if bool(policy.get("allowed")):
            return
        reason = str(policy.get("reason") or "").strip()
        if not reason:
            reason = f"signed mutations are disabled for environment {env_record.get('name') or 'unknown'}"
        raise PermissionError(reason)
    """, "request consent")

    post = body(module, "do_POST", "self")
    if trader:
        batch = only((s for s in post if isinstance(s, ast.If)
                      and same(s.test, "parsed.path == '/api/view/batch'")), "batch")
        post = post[post.index(batch) + 1:]
    branch = ast.Module(body=post, type_ignores=[])
    resolve = only((s for s in post if isinstance(s, ast.Try) and calls(
        s, "resolve_proxy_environment" if trader else "resolve_environment")), "environment resolution")
    if (resolve.orelse or resolve.finalbody or not resolve.handlers or
            any(not isinstance(h.body[-1], ast.Return) for h in resolve.handlers)):
        raise ValueError("failed environment resolution must return")
    if trader:
        match(resolve.body, "env_record, signer, torii_url = self.resolve_proxy_environment(environment)",
              "trader environment")
    else:
        match(resolve.body, "env_record, signer = self.state.resolve_environment(environment)", "console environment")
        k = post.index(resolve)
        match(post[k + 1:k + 3], """
            torii_url = normalize_torii_url(env_record.get("torii_url"))
            if not torii_url:
                json_response(self, HTTPStatus.BAD_REQUEST,
                    {"ok": False, "error": f"no Torii URL is known for environment {environment}"})
                return
        """, "console endpoint")
    mutation = only((s for s in post if isinstance(s, ast.If)
                     and same(s.test, "parsed.path == '/api/call'")), "call branch")
    # Only the resolver, URL selection and numeric validator may access
    # env_record before dispatch. Reject even an in-place policy rewrite.
    uses = [x for x in ast.walk(branch) if isinstance(x, ast.Name) and x.id == "env_record"]
    numeric = only(calls(branch, "validate_manifest_numeric_arguments"), "argument check")
    if (len(uses) != (3 if trader else 4) or not numeric.args or not same(numeric.args[0], "env_record")
            or len(writes(branch, "torii_url")) != 1 or resolve.lineno >= numeric.lineno
            or numeric.lineno >= mutation.lineno or not isinstance(mutation.body[0], ast.Try)
            or mutation.orelse or len(mutation.body) != 5 or not isinstance(mutation.body[2], ast.Try)
            or len(calls(mutation.body[2], "execute_detached_contract_call")) != 1):
        raise ValueError("unreviewed changes to the mutation handoff")


def check(console: str, trader: str, model: str):
    c, t = ast.parse(console), ast.parse(trader)
    prod, test = policy(c)
    catalog(c, t)
    handlers(c, False)
    handlers(t, True)
    model = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if "/-" in model or "-/" in model or model.count("namespace Projection") != 1:
        raise ValueError("review comments or projection namespace")
    projection = only(re.findall(r"^namespace Projection\n(.*?)^end Projection$", model, re.M | re.S),
                      "mutation projection").strip()
    if projection != PROJECTION.replace("@prod", prod).replace("@test", test):
        raise ValueError("review the Lean mutation projection")
    definition = only(re.findall(r"^def reachesKey\b.*?(?=\n\n)", model, re.M | re.S), "signing gate")
    if definition != KEY:
        raise ValueError("review the Lean transaction gate")


PROJECTION = '''def production := "@prod"
def testnet := "@test"

def publicName (name : String) := name == "testnet" || name == "production"

def permits (flags : Flags) (normalized : String) : Bool :=
  if normalized == "local" then true
  else if publicName normalized then
    let flag := if normalized == "production" then production else testnet
    flags flag == some "1"
  else true

def issues (norm : String → String) (flags : Flags) (diagnose : String → List String)
    (names : List String) : List String :=
  names.flatMap fun name =>
    if publicName name && permits flags (norm name) then diagnose name else []

def select (deployment : Deployment) (signer : Option Endpoint) : Option Endpoint :=
  match deployment with
  | .missing => signer
  | .invalid => none
  | .valid deployed =>
    match signer with
    | none => some deployed
    | some configured => if deployed.origin != configured.origin then none else some deployed

def dispatch (norm : String → String) (flags : Flags) (deployment : Deployment)
    (signer : Option Endpoint) (scope : Scope) : Option Endpoint :=
  match scope.caller with
  | .shell .. => none
  | .browser _ => do
    let url ← select deployment signer
    guard (scope.requestedEnv != "" && scope.entry)
    guard (permits flags (norm scope.requestedEnv))
    return url'''

KEY = '''def reachesKey (norm : String → String) (flags : Flags) (dep : Deployment)
    (signer : Option Endpoint) (digest : List UInt8 → List UInt8) (d : Draft) : Option Endpoint := do
  let url ← dispatch norm flags dep signer d.scope
  guard (reaches (passed digest d) .sign stages)
  return url'''


if __name__ == "__main__":
    check(CONSOLE.read_text(), TRADER.read_text(), MODEL.read_text())
    print("Browser mutation policy, startup checks and deployment origin selection match the Lean projection")
