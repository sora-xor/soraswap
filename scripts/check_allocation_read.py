"""Restricted AST binding of the launchpad allocation read and its response.

Assume normal Python bindings, parsed JSON objects, environment and signer
lookup, faithful JSON selector quoting and Torii path interpretation, and
correct transport and serialization. This check concerns the local read
policy and ordered decoder, not the truth or availability of upstream state.
"""
from __future__ import annotations

import ast
from functools import cache, lru_cache
import json
from pathlib import Path
import re
from string import Template
from textwrap import dedent

ROOT = Path(__file__).resolve().parents[1]
TRADER = ROOT / "scripts/serve_trader_ui.py"
CONSOLE = ROOT / "scripts/serve_contract_console.py"
MODEL = ROOT / "formal/SoraSwap/AllocationRead.lean"


@lru_cache(maxsize=3)
def parse(source):
    return ast.parse(source)


@cache
def prototype(pattern):
    return ast.parse(dedent(pattern)).body[0]


def named(scope, name):
    found = [item for item in scope.body if getattr(item, "name", None) == name]
    if len(found) != 1:
        raise ValueError(f"expected one {name}")
    return found[0]


def project(source: str, console: str | None = None) -> str:
    trader, backend = parse(source), parse(CONSOLE.read_text() if console is None else console)
    handler = named(trader, "TraderUiHandler")
    values = {}

    def match(node, shape, label):
        if isinstance(shape, ast.Name) and shape.id.startswith("SLOT_"):
            value = ast.literal_eval(node)
            if type(value) is not str or not value.isprintable():
                raise ValueError(f"expected a literal in {label}")
            value = json.dumps(value, ensure_ascii=False)
            if values.setdefault(shape.id[5:], value) != value:
                raise ValueError(f"inconsistent diagnostics in {label}")
            return
        if type(node) is type(shape):
            if isinstance(node, ast.AST):
                for key, part in ast.iter_fields(shape):
                    match(getattr(node, key), part, label)
                return
            if isinstance(node, list) and len(node) == len(shape):
                for x, y in zip(node, shape, strict=True):
                    match(x, y, label)
                return
            if node == shape:
                return
        raise ValueError(f"review allocation read control flow in {label}")

    def function(scope, pattern, *, prefix=False):
        expected = prototype(pattern)
        actual = named(scope, expected.name)
        if not isinstance(actual, ast.FunctionDef):
            raise ValueError(f"unexpected declaration of {expected.name}")
        # Ignore documentation, preserve decorators, annotations and defaults.
        body = actual.body[1:] if ast.get_docstring(actual) is not None else actual.body
        if prefix:
            body = body[:len(expected.body)]
        for key, part in ast.iter_fields(expected):
            match(body if key == "body" else getattr(actual, key), part, expected.name)

    def constant(name):
        bindings = [x for x in trader.body if isinstance(x, ast.Assign) and len(x.targets) == 1
                    and isinstance(x.targets[0], ast.Name) and x.targets[0].id == name]
        if (len(bindings) != 1 or sum(isinstance(x, ast.Name) and x.id == name and isinstance(x.ctx, ast.Store)
                                     for x in ast.walk(trader)) != 1):
            raise ValueError(f"unexpected binding for {name}")
        return ast.literal_eval(bindings[0].value)

    if constant("LAUNCHPAD_CONTRACT_KEY") != "launchpad.sale_factory":
        raise ValueError("unexpected factory key")
    allocation = constant("ALLOCATION_FIELDS")
    payout = constant("SALE_PAYOUT_FIELDS")
    if (type(allocation) is not tuple or type(payout) is not tuple
            or not all(type(f) is str and re.fullmatch("[A-Za-z]+", f) for f in allocation + payout)
            or len(set(allocation + payout)) != len(allocation + payout)):
        raise ValueError("expected distinct named allocation and sale selectors")
    exc = named(trader, "LaunchpadReadError")
    if not (isinstance(exc, ast.ClassDef) and not exc.decorator_list and not exc.keywords
            and len(exc.bases) == 1 and ast.unparse(exc.bases[0]) == "ValueError"
            and len(exc.body) == 1 and ast.get_docstring(exc)):
        raise ValueError("unexpected launchpad exception type")

    function(trader, r"""
        def launchpad_name(value: object) -> str:
            if not isinstance(value, str) or not value or len(value.encode("utf-8")) > 255:
                raise LaunchpadReadError("Expected a non-empty Launchpad name of at most 255 UTF-8 bytes.")
            if not unicodedata.is_normalized("NFC", value) or re.search(
                r"[\s@#$\x00-\x1f\x7f-\x9f\u061c\u200e\u200f\u202a-\u202e\u2066-\u2069]", value):
                raise LaunchpadReadError("Invalid Launchpad name. Copy the exact ID from the contribution.")
            return value
    """)
    function(trader, """
        def decode_launchpad_record(result: dict[str, Any], address: str, paths: list[str]) -> dict[str, str]:
            data = result.get("response_json")
            if (result.get("ok") is not True or result.get("incomplete") or not isinstance(data, dict)
                or set(data) != {"contract_address", "paths", "entries", "offset", "limit"}
                or data["contract_address"] != address or data["paths"] != paths
                or type(data["offset"]) is not int or data["offset"] != 0
                or type(data["limit"]) is not int or data["limit"] != len(paths)
                or not isinstance(data["entries"], list) or len(data["entries"]) != len(paths)):
                raise LaunchpadReadError("Could not verify the exact Launchpad state response.")
            values = {}
            for path, entry in zip(paths, data["entries"], strict=True):
                field = path.split("/", 1)[0]
                if not isinstance(entry, dict) or entry.get("path") != path:
                    raise LaunchpadReadError("Unexpected Launchpad record selector.")
                if entry == {"path": path, "found": False} and entry["found"] is False:
                    if field == "SeedDeadlineSlot":
                        continue
                    if field == "AllocationSale":
                        raise LaunchpadReadError("This allocation does not exist. Check the allocation ID.")
                value = entry.get("value_json")
                if (set(entry) != {"path", "found", "value_json"} or entry["found"] is not True
                    or not isinstance(value, str) or not value or value != value.strip()):
                    raise LaunchpadReadError(f"Missing or invalid Launchpad field {field}.")
                values[field] = value
            return values
    """)
    function(handler, """
        def resolve_proxy_environment(self, environment: str) -> tuple[dict[str, Any], contract_console.SignerBinding, str]:
            if not environment:
                raise ValueError("environment is required")
            env_record, signer = self.state.resolve_environment(environment)
            torii_url = contract_console.normalize_torii_url(env_record.get("torii_url"))
            if not torii_url:
                raise ValueError(f"no Torii URL is known for environment {environment}")
            return env_record, signer, torii_url
    """)
    function(backend, """
        def require_bound_request_signer(signer: SignerBinding, *, authority: str, environment: str) -> None:
            if not signer.can_call:
                raise ValueError(f"no signer config with network_id, authority, and an Ed25519 keypair is bound for "
                                 f"environment {environment}; start the service with --signer ENV=/path/to/client.toml")
            if authority != signer.authority:
                raise ValueError("request authority does not match the bound canonical request signer")
            if environment != signer.environment:
                raise ValueError("request environment does not match the bound canonical request signer")
    """)
    for scope, ns, timeout in ((handler, "contract_console.", "30"),
                               (named(backend, "ContractConsoleHandler"), "", "DEFAULT_UPSTREAM_TIMEOUT_SECONDS")):
        function(scope, f"""
            def execute_upstream_request(self, *, environment: str, signer: {ns}SignerBinding, torii_url: str,
                mode: str, path: str, query: dict[str, Any] | None = None,
                request_payload: dict[str, Any] | None = None, timeout: int = {timeout}) -> dict[str, Any]:
                try:
                    upstream_status, response_text, upstream_content_type = {ns}proxy_torii_request(
                        torii_url=torii_url, path=path, method="GET" if request_payload is None else "POST",
                        payload=request_payload, query=query, basic_auth=signer.basic_auth, timeout=timeout,
                        canonical_signer=signer, environment=environment)
                except (OSError, ValueError, HTTPException):
                    raise ConnectionError(SLOT_transport) from None
                return {ns}build_proxy_result(environment=environment, torii_url=torii_url, signer=signer, mode=mode,
                    path=path, query=query, request_payload=request_payload, upstream_status=upstream_status,
                    upstream_content_type=upstream_content_type, response_text=response_text)
        """)
    signer = named(backend, "SignerBinding")
    function(signer, """
        @property
        def configured(self) -> bool:
            return self.config_path is not None
    """)
    function(signer, """
        @property
        def can_call(self) -> bool:
            return (self.configured and bool(self.private_key) and bool(self.public_key)
                    and bool(self.authority) and bool(self.network_id))
    """)
    function(named(trader, "TraderUiState"), """
        def resolve_environment(self, environment: str) -> tuple[dict[str, Any], contract_console.SignerBinding]:
            loaded = self.load_environment(environment)
            signer = self.contract_console_state.signers.get(environment) or contract_console.SignerBinding(
                environment=environment, config_path=None, authority=None, torii_url=None, network_id=None,
                private_key=None, public_key=None, basic_auth=None, warnings=[], source="none")
            return loaded, contract_console.with_profile_guards(signer, self.contract_console_state.signers)
    """)
    function(handler, """
        def do_POST(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            if parsed.path not in {"/api/view", "/api/view/batch", "/api/call", "/api/launchpad/allocation"}:
                contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "unknown API path"})
                return
            try:
                body = contract_console.parse_request_body(self)
            except ValueError as exc:
                contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return
            sensitive_key_error = contract_console.explicit_sensitive_key_error(body)
            if sensitive_key_error:
                contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": sensitive_key_error})
                return
            if parsed.path == "/api/launchpad/allocation":
                self.handle_launchpad_allocation(body)
                return
    """, prefix=True)
    function(handler, """
        def handle_launchpad_allocation(self, body: dict[str, Any]) -> None:
            try:
                if set(body) != {"environment", "authority", "contract_address", "allocation"}:
                    raise LaunchpadReadError("Expected environment, authority, contract_address and allocation.")
                environment, authority = body["environment"], body["authority"]
                if not isinstance(environment, str) or not isinstance(authority, str):
                    raise LaunchpadReadError("Expected a named environment and signing account.")
                record, signer, torii_url = self.resolve_proxy_environment(environment)
                contract_console.require_bound_request_signer(signer, authority=authority, environment=environment)
                factories = [item["contract_address"] for item in record["contracts"]
                             if item["contract_key"] == LAUNCHPAD_CONTRACT_KEY]
                address = body["contract_address"]
                if not isinstance(address, str) or not address or factories != [address]:
                    raise LaunchpadReadError("Select the deployed Launchpad sale factory for this environment.")
                allocation = launchpad_name(body["allocation"])
                allocation_key = json.dumps(allocation, ensure_ascii=False)
                def read(paths: list[str]) -> dict[str, str]:
                    result = self.execute_upstream_request(
                        environment=environment, signer=signer, torii_url=torii_url, mode="read",
                        path="/v1/contracts/state", query={"contract_address": address, "paths": ",".join(paths),
                        "include_value": "false", "decode": "json"}, timeout=10)
                    values = decode_launchpad_record(result, address, paths)
                    if values[SLOT_buyer] != authority:
                        raise LaunchpadReadError("This allocation does not belong to the signing account.")
                    return values
                paths = [f"{field}/json-{allocation_key}" for field in ALLOCATION_FIELDS]
                sale = launchpad_name(read(paths[:2])[SLOT_sale])
                sale_key = json.dumps(sale, ensure_ascii=False)
                values = read(paths + [f"{field}/json-{sale_key}" for field in SALE_PAYOUT_FIELDS])
                if values[SLOT_sale] != sale:
                    raise LaunchpadReadError("The allocation's sale changed. Review it again.")
                if (values[SLOT_success] == "1") != (SLOT_deadline in values):
                    raise LaunchpadReadError("Could not verify the sale's seeding deadline.")
            except KeyError:
                contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "Unknown environment."})
                return
            except LaunchpadReadError as exc:
                contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return
            except ValueError:
                contract_console.json_response(self, HTTPStatus.BAD_REQUEST,
                    {"ok": False, "error": "Invalid Launchpad request."})
                return
            except ConnectionError:
                contract_console.json_response(self, HTTPStatus.BAD_GATEWAY,
                    {"ok": False, "error": "Launchpad state unavailable."})
                return
            contract_console.json_response(self, HTTPStatus.OK, {
                "ok": True, "environment": environment, "contract_address": address,
                "allocation": allocation, "state": values})
    """)

    def fields(items, split):
        return json.dumps(items[:split])[:-1] + ",\n  " + json.dumps(items[split:])[1:]

    return PROJECTION.substitute(values, allocation=fields(allocation, 3), payout=fields(payout, 5))


PROJECTION = Template("""namespace Projection

def allocationFields := $allocation

def saleFields := $payout

def allocationPaths (r : Request) : List Selector :=
  allocationFields.map fun f => (f, r.allocation)

def fullPaths (r : Request) (sale : String) : List Selector :=
  allocationPaths r ++ saleFields.map fun f => (f, sale)

def authorize (name : String → Bool) (r : Request) : Bool := decide (
  r.exactBody ∧ r.scope.requestedEnv ≠ "" ∧ r.scope.check r.authority ∧
  r.address ≠ "" ∧ r.factories = [r.address] ∧ name r.allocation)

def decode : List Selector → List Entry → Option Values
  | [], [] => some []
  | p :: ps, e :: es =>
    if e.wellFormed ∧ e.path = p then
      match e.value with
      | some x => (decode ps es).map ((p.1, x) :: ·)
      | none => if p.1 = "SeedDeadlineSlot" then decode ps es else none
    else none
  | _, _ => none

def read (r : Request) (ps : List Selector) (d : Response) : Option Values :=
  if d.complete ∧ d.address = r.address ∧ d.paths = ps ∧ d.offset = 0 ∧
      d.limit = ps.length ∧ d.entries.length = ps.length then
    (decode ps d.entries).filter fun vs => vs.lookup $buyer == some r.authority
  else none

def discover (name : String → Bool) (r : Request) (first : Response) : Option String :=
  if authorize name r then
    ((read r ((allocationPaths r).take 2) first).bind fun vs =>
      vs.lookup $sale).filter name
  else none

def release (name : String → Bool) (r : Request) (first last : Response) : Option Values :=
  (discover name r first).bind fun sale =>
    (read r (fullPaths r sale) last).filter fun vs =>
      vs.lookup $sale == some sale &&
      ((vs.lookup $success == some "1") == (vs.lookup $deadline).isSome)

def connectionError (_url _path _exception : String) := $transport

end Projection""")


def check(source: str, model: str, console: str | None = None):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (lean.count("namespace Projection") != 1
            or "\n  offset : Int\n  limit : Int\n\n" + project(source, console) + "\n" not in lean):
        raise ValueError("review ordered allocation access against AllocationRead.Projection")


if __name__ == "__main__":
    check(TRADER.read_text(), MODEL.read_text())
    print("Allocation scope, ordered reads and transport errors match the Lean projection")
