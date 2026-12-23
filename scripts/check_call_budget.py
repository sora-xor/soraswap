"""Check the reviewed browser simulation, quote and admission branches.

Run alongside check_privacy.py, which covers the signing and submission calls.
The AST patterns below erase rejection messages. Typed input and trustworthy
JSON and quantity decoding remain assumptions of the Lean projection.
"""
from __future__ import annotations

import ast
import re
from textwrap import dedent

from check_privacy import ROOT, assigned, browser_routes, function, only, same, same_target, writes

CONSOLE = ROOT / "scripts/serve_contract_console.py"
TRADER = ROOT / "scripts/serve_trader_ui.py"
MODEL = ROOT / "formal/SoraSwap/CallBudget.lean"
BROWSER = ROOT / "formal/SoraSwap/BrowserSubmission.lean"


class Guards(ast.NodeTransformer):
    def visit_Raise(self, node):
        if (node.cause is not None or not isinstance(node.exc, ast.Call)
                or not same(node.exc.func, "ValueError") or node.exc.keywords
                or len(node.exc.args) != 1 or not isinstance(node.exc.args[0], (ast.Constant, ast.JoinedStr))
                or any(isinstance(n, (ast.Call, ast.NamedExpr)) for n in ast.walk(node.exc.args[0]))):
            raise ValueError("unexpected call validation error path")
        return ast.Raise(exc=None, cause=None)


def formula(expr: ast.expr) -> str:
    """Translate natural budget arithmetic. No evaluation of console code."""
    if isinstance(expr, ast.Constant) and type(expr.value) is int and expr.value > 0:
        return str(expr.value)
    names = {"MAX_BROWSER_GAS_LIMIT": "cap", "DEFAULT_GAS_LIMIT": "minimum",
             "used": "used", "limit": "limit"}
    if isinstance(expr, ast.Name) and expr.id in names:
        return names[expr.id]
    if (isinstance(expr, ast.Call) and not expr.keywords and len(expr.args) == 2
            and isinstance(expr.func, ast.Name) and expr.func.id in ("min", "max")):
        return f"({expr.func.id} {formula(expr.args[0])} {formula(expr.args[1])})"
    ops = {ast.Add: "+", ast.Mult: "*", ast.FloorDiv: "/"}
    if isinstance(expr, ast.BinOp) and type(expr.op) in ops:
        return f"({formula(expr.left)} {ops[type(expr.op)]} {formula(expr.right)})"
    raise ValueError("unreviewed gas arithmetic")


def browser_call(module: ast.Module, *, trader: bool):
    """Check each /api/call branch from gas selection through detached dispatch."""
    fn = function(module, "do_POST")
    start = only((i for i, s in enumerate(fn.body) if same_target(s, "estimate_gas")), "gas selection")
    end = only((i for i, s in enumerate(fn.body) if isinstance(s, ast.If)
                and same(s.test, "parsed.path == '/api/call'")), "call branch")
    for key in ("contract_address", "entrypoint"):
        if (not same(assigned(fn, key), f"str(body.get('{key}') or '').strip()")
                or len(writes(fn, key)) != 1):
            raise ValueError(f"unexpected browser {key}")

    # Keep the success path and require the handlers to stop on rejection.
    # The trader's earlier batch path is checked separately by browser_routes.
    steps = []
    for stmt in fn.body[start:end] + fn.body[end].body[:3]:
        if isinstance(stmt, ast.Try):
            if (stmt.orelse or stmt.finalbody or not stmt.handlers
                    or any(not isinstance(h.body[-1], ast.Return) for h in stmt.handlers)):
                raise ValueError("unexpected browser call error path")
            steps.extend(stmt.body)
        else:
            steps.append(stmt)
    lib = "contract_console." if trader else ""
    request = "request_payload" if trader else "upstream_request"
    timeout = "45" if trader else "timeout"
    expected = ast.parse(f"""
estimate_gas = parsed.path == "/api/call" and body.get("gas_limit") == "auto"
gas_limit = DEFAULT_GAS_LIMIT if estimate_gas else {lib}normalize_browser_gas_limit(body.get("gas_limit"))
{lib}validate_manifest_numeric_arguments(env_record, contract_address=contract_address,
                                        entrypoint_name=entrypoint, payload=body.get("payload"))
{request}: dict[str, Any] = {{"authority": authority, "contract_address": contract_address, "entrypoint": entrypoint}}
if "payload" in body and body["payload"] is not None:
    {request}["payload"] = body["payload"]
{'mode = "view"' if trader else 'timeout = DEFAULT_UPSTREAM_TIMEOUT_SECONDS'}
self.require_mutations_allowed(env_record)
{request}["fee_payment"] = {lib}authority_fee_payment_intent(gas_limit)
payload = {lib}execute_detached_contract_call(self.execute_upstream_request, repo_root=self.state.repo_root,
    estimate_gas=estimate_gas, environment=environment, signer=signer, torii_url=torii_url,
    request_payload={request}, timeout={timeout})
""")
    if list(map(ast.dump, steps)) != list(map(ast.dump, expected.body)):
        raise ValueError("unreviewed estimated browser request")
    browser_routes(module, trader=trader)


def check(source: str, model: str, *, trader: str | None = None, browser: str | None = None):
    def bind(projection, name, expected):
        # Compare complete definitions, including early exits and data flow.
        matches = re.findall(rf"^def {re.escape(name)}\b.*?(?=\n\n)", projection, re.MULTILINE | re.DOTALL)
        actual = only(matches, f"Lean definition {name}")
        if actual.strip() != dedent(expected).strip():
            raise ValueError(f"review the Lean projection of {name}")

    if browser is None:
        browser = BROWSER.read_text()
    for name, definition in BROWSER_BRANCHES.items():
        bind(browser, name, definition)
    for name, definition in MODEL_BRANCHES.items():
        bind(model, name, definition)
    module = ast.parse(source)

    def helper(name):
        f = function(module, name)
        if f not in module.body or f.decorator_list:
            raise ValueError(f"unrecognized implementation of {name}")
        return f

    for key, name in [("DEFAULT_GAS_LIMIT", "minimum"), ("MAX_BROWSER_GAS_LIMIT", "cap"),
                      ("BROWSER_CALL_TTL_MS", "window")]:
        value = ast.literal_eval(assigned(module, key))
        if type(value) is not int or value <= 0 or model.count(f"def {name} : Nat := {value}\n") != 1:
            raise ValueError(f"review the browser constant {key}")

    def match(body, pattern, name):
        projected = [ast.dump(Guards().visit(node)) for node in body]
        if projected != [ast.dump(node) for node in ast.parse(dedent(pattern)).body]:
            raise ValueError(f"unreviewed control flow in {name}")

    initial_fee = helper("authority_fee_payment_intent")
    match(initial_fee.body[int(ast.get_docstring(initial_fee) is not None):],
          """return {"payer": "authority", "value": {"charge_limits": [], "gas_limit": gas_limit}}""",
          initial_fee.name)
    dispatch = helper("execute_detached_contract_call")
    if len(dispatch.body) != 16:
        raise ValueError("unexpected call stages")
    defaults = {arg.arg: value for arg, value in zip(dispatch.args.kwonlyargs, dispatch.args.kw_defaults)}
    alias = dispatch.body[2]
    if (defaults.get("preserve_shell_timing") is None or not same(defaults["preserve_shell_timing"], "False")
            or not isinstance(alias, ast.If) or alias.orelse
            or not same(alias.test, "'contract_alias' in request_payload")):
        raise ValueError("unexpected browser timing or address handling")
    for name, pattern in PATTERNS.items():
        body = dispatch.body[3:9] if name == dispatch.name else helper(name).body
        match(body, pattern, name)
    for k, pattern in HANDOFF.items():
        stage = dispatch.body[k]
        if not isinstance(stage, ast.Try) or stage.finalbody or stage.orelse:
            raise ValueError("unexpected signing or admission stage")
        match(stage.body, pattern, f"detached call stage {k}")

    initial = only(helper("initial_browser_gas_budget").body, "initial budget")
    if not isinstance(initial, ast.Return):
        raise ValueError("unexpected budget calculation")
    retry = only((n.value for n in ast.walk(dispatch.body[4]) if same_target(n, "limit")
                  and isinstance(n.value, ast.Call)), "retry budget")
    for expression, fn, param in ((initial.value, "candidate", "used"), (retry, "grow", "limit")):
        projected = formula(expression)
        if not projected.startswith("(min "):
            raise ValueError("missing gas ceiling")
        line = f"def {fn} ({param} : Nat) := {projected[1:-1]}\n"
        if model.count(line) != 1:
            raise ValueError(f"gas calculation differs for {fn}")

    if not same(assigned(module, "CANONICAL_QUANTITY_RE"),
                r're.compile(r"^(0|[1-9][0-9]*)(?:\.([0-9]*[1-9]))?$")'):
        raise ValueError("unreviewed charge amount grammar")
    if not same(assigned(module, "FEE_CHARGE_KIND_ORDER"), "{'nexus': 0, 'pipeline_gas': 1}"):
        raise ValueError("unreviewed fee charge kinds")
    browser_call(module, trader=False)
    browser_call(ast.parse(TRADER.read_text() if trader is None else trader), trader=True)


# The controller's ordinary success paths. Only ValueError text is omitted.
PATTERNS = {
    "browser_simulation_gas_used": """
if not isinstance(result, dict) or result.get('contract_address') != request['contract_address'] or result.get('entrypoint') != request['entrypoint'] or (type(result.get('gas_limit')) is not int) or (result['gas_limit'] != limit):
    raise
fault = result.get('fault')
if result.get('ok') is False and isinstance(fault, dict):
    if fault.get('kind') == {'kind': 'OutOfGas', 'value': None}:
        return None
if result.get('ok') is not True or result.get('error', True) is not None or result.get('fault', True) is not None:
    raise
used = result.get('gas_used')
if type(used) is not int or not 0 < used <= limit:
    raise
return used
""",
    "validate_authority_fee_payment_intent": """
if not isinstance(value, dict) or set(value) != {'payer', 'value'}:
    raise
if value.get('payer') != 'authority':
    raise
payment = value.get('value')
if not isinstance(payment, dict) or set(payment) != {'charge_limits', 'gas_limit'}:
    raise
charge_limits = payment.get('charge_limits')
if not isinstance(charge_limits, list) or len(charge_limits) > 2:
    raise
if charge_limits and (not allow_quoted_charge_limits):
    raise
previous_kind_order = -1
for index, limit in enumerate(charge_limits):
    limit_context = f'{context}.value.charge_limits[{index}]'
    if not isinstance(limit, dict) or set(limit) != {'kind', 'asset_definition_id', 'max_amount'}:
        raise
    tagged_kind = limit.get('kind')
    if not isinstance(tagged_kind, dict) or set(tagged_kind) != {'kind', 'value'}:
        raise
    kind = tagged_kind.get('kind')
    if kind not in FEE_CHARGE_KIND_ORDER or tagged_kind.get('value') is not None:
        raise
    kind_order = FEE_CHARGE_KIND_ORDER[kind]
    if kind_order <= previous_kind_order:
        raise
    previous_kind_order = kind_order
    asset_definition_id = limit.get('asset_definition_id')
    if not isinstance(asset_definition_id, str) or not asset_definition_id or asset_definition_id != asset_definition_id.strip() or any((char.isspace() or ord(char) < 32 or ord(char) == 127 for char in asset_definition_id)):
        raise
    max_amount = limit.get('max_amount')
    quantity_match = CANONICAL_QUANTITY_RE.fullmatch(max_amount if isinstance(max_amount, str) else '')
    if quantity_match is None:
        raise
    integer, fraction = quantity_match.groups()
    fraction = fraction or ''
    digits = integer + fraction
    if len(fraction) > 28 or len(digits) > 154 or int(digits) == 0 or (int(digits) > (1 << 511) - 1):
        raise
gas_limit = payment.get('gas_limit')
if isinstance(gas_limit, bool) or not isinstance(gas_limit, int) or gas_limit != expected_gas_limit:
    raise
return value
""",
    "validate_contract_call_response": """
context = 'contract call submission' if submitted else 'contract call preparation'
if not isinstance(response_json, dict):
    raise
if set(response_json) != CONTRACT_CALL_RESPONSE_FIELDS:
    raise
if response_json.get('ok') is not True or response_json.get('submitted') is not submitted:
    raise
creation_time_ms = response_json.get('creation_time_ms')
if isinstance(creation_time_ms, bool) or not isinstance(creation_time_ms, int) or creation_time_ms <= 0:
    raise
if response_json['pipeline_status'] is not None:
    raise
ttl_ms = response_json['transaction_ttl_ms']
if ttl_ms != expected_request.get('transaction_ttl_ms') or (ttl_ms is not None and (type(ttl_ms) is not int or ttl_ms <= 0)):
    raise
if creation_time_ms != expected_request.get('creation_time_ms'):
    raise
if response_json.get('contract_address') != expected_request.get('contract_address'):
    raise
if response_json.get('entrypoint') != expected_request.get('entrypoint'):
    raise
dataspace = response_json.get('dataspace')
if not isinstance(dataspace, str) or not dataspace:
    raise
code_hash_hex = _required_lower_hash(response_json.get('code_hash_hex'), 'code_hash_hex')
abi_hash_hex = _required_lower_hash(response_json.get('abi_hash_hex'), 'abi_hash_hex')
receipt = response_json.get('operation_receipt')
if not isinstance(receipt, dict):
    raise
if set(receipt) != CONTRACT_CALL_RECEIPT_FIELDS:
    raise
expected_status = 'submitted' if submitted else 'pending_signature'
if receipt.get('operation_kind') != 'contract_call' or receipt.get('status') != expected_status or receipt.get('transport') != 'torii' or (receipt['contract_alias'] is not None) or (receipt.get('dataspace') != dataspace) or (receipt.get('contract_address') != expected_request.get('contract_address')) or (receipt.get('code_hash_hex') != code_hash_hex) or (receipt.get('abi_hash_hex') != abi_hash_hex) or (receipt.get('entrypoint') != expected_request.get('entrypoint')):
    raise
gas_limit = expected_request['fee_payment']['value']['gas_limit']
if receipt.get('gas_limit') != gas_limit:
    raise
fee_payment = validate_authority_fee_payment_intent(receipt.get('fee_payment'), expected_gas_limit=gas_limit, context=f'{context} operation_receipt.fee_payment', allow_quoted_charge_limits=True)
if receipt.get('gas_used') is not None:
    raise
payload_digest_hex = _required_lower_hash(receipt.get('payload_digest_hex'), 'payload_digest_hex')
stable = {'dataspace': dataspace, 'contract_address': response_json['contract_address'], 'code_hash_hex': code_hash_hex, 'abi_hash_hex': abi_hash_hex, 'creation_time_ms': creation_time_ms, 'transaction_ttl_ms': ttl_ms, 'entrypoint': response_json['entrypoint'], 'contract_alias': receipt.get('contract_alias'), 'gas_limit': gas_limit, 'fee_payment': fee_payment, 'payload_digest_hex': payload_digest_hex}
if expected_preparation is not None and stable != expected_preparation['stable']:
    raise
if not submitted:
    if any((response_json.get(field) is not None for field in ('tx_hash_hex', 'entrypoint_hash_hex', 'pipeline_status'))):
        raise
    if receipt['tx_hash_hex'] is not None or receipt['entrypoint_hash_hex'] is not None:
        raise
    draft = validate_prepared_transaction(response_json, context=context)
    return {**draft, 'creation_time_ms': creation_time_ms, 'stable': stable}
tx_hash_hex = _required_lower_hash(response_json.get('tx_hash_hex'), 'tx_hash_hex')
entrypoint_hash_hex = _required_lower_hash(response_json.get('entrypoint_hash_hex'), 'entrypoint_hash_hex')
if response_json.get('transaction_payload_b64') is not None or response_json.get('signing_message_b64') is not None:
    raise
if receipt.get('tx_hash_hex') != tx_hash_hex or receipt.get('entrypoint_hash_hex') != entrypoint_hash_hex:
    raise
return {'tx_hash_hex': tx_hash_hex, 'entrypoint_hash_hex': entrypoint_hash_hex, 'stable': stable}
""",
    "execute_detached_contract_call": """
simulated_hashes = None
if estimate_gas:
    simulation_request = {key: request_payload[key] for key in ('authority', 'contract_address', 'entrypoint', 'payload') if key in request_payload}
    limit = MAX_BROWSER_GAS_LIMIT
    try:
        while True:
            simulation = execute_upstream_request(environment=environment, signer=signer, torii_url=torii_url, mode='call-simulate', path='/v1/contracts/call/simulate', request_payload={**simulation_request, 'gas_limit': limit}, timeout=timeout)
            if not simulation.get('ok'):
                return simulation
            result = simulation.get('response_json')
            used = browser_simulation_gas_used(result, request_payload, limit)
            hashes = tuple((_required_lower_hash(result.get(field), field) for field in ('code_hash_hex', 'abi_hash_hex')))
            if simulated_hashes is not None and hashes != simulated_hashes:
                raise
            if used is None:
                if limit == MAX_BROWSER_GAS_LIMIT:
                    raise
                limit = min(MAX_BROWSER_GAS_LIMIT, (limit * 5 + 3) // 4)
                continue
            if simulated_hashes is not None:
                break
            simulated_hashes = hashes
            candidate = initial_browser_gas_budget(used)
            if candidate == limit:
                break
            limit = candidate
    except ValueError as exc:
        return {'ok': False, 'error_code': 'contract_call_simulation_failed', 'error': str(exc)}
    request_payload = {**request_payload, 'fee_payment': authority_fee_payment_intent(limit)}
if preserve_shell_timing:
    request_payload = dict(request_payload)
    request_payload.setdefault('creation_time_ms', browser_call_time_ms())
else:
    request_payload = {**request_payload, 'creation_time_ms': browser_call_time_ms(), 'transaction_ttl_ms': BROWSER_CALL_TTL_MS}
expires_at_ms = request_payload['creation_time_ms'] + request_payload.get('transaction_ttl_ms', BROWSER_CALL_TTL_MS)
preparation_payload = execute_upstream_request(environment=environment, signer=signer, torii_url=torii_url, mode='call-prepare', path='/v1/contracts/call', request_payload=request_payload, timeout=timeout)
if not preparation_payload.get('ok'):
    return preparation_payload
""",
}

HANDOFF = {
    9: """
prepared = validate_contract_call_response(preparation_payload.get('response_json'), expected_request=request_payload, submitted=False)
if simulated_hashes and simulated_hashes != (prepared['stable']['code_hash_hex'], prepared['stable']['abi_hash_hex']):
    raise
require_live_browser_call(expires_at_ms)
expected_hash = verify_local_call_intent(repo_root, environment, signer, request_payload, prepared, artifact)
require_bound_payload_signer(signer, environment, request_payload)
require_live_browser_call(expires_at_ms)
signature_b64 = sign_transaction_message_ed25519(str(signer.private_key or ''), signer.public_key, prepared['signing_message'])
public_key_hex = raw_ed25519_public_key_hex(signer.public_key)
submission_request = {**request_payload, 'transaction_payload_b64': prepared['transaction_payload_b64'], 'fee_payment': prepared['stable']['fee_payment'], 'public_key_hex': public_key_hex, 'signature_b64': signature_b64}
require_live_browser_call(expires_at_ms)
""",
    12: """
submitted = validate_contract_call_response(submission_payload.get('response_json'), expected_request=submission_request, submitted=True, expected_preparation=prepared)
if submitted['tx_hash_hex'] != expected_hash or submitted['entrypoint_hash_hex'] != expected_hash:
    raise
""",
}

MODEL_BRANCHES = {
    "quote": """
def quote (target : Target) (code : Code) : Nat → List Reply → Option Nat
  | _, [] => none
  | limit, r :: rs =>
    if r.target = target ∧ r.limit = limit ∧ r.code = code then
      match r.used with
      | none => if limit = cap then none else quote target code (grow limit) rs
      | some used => if 0 < used ∧ used ≤ limit ∧ rs = [] then some limit else none
    else none
""",
    "estimate": """
def estimate (target : Target) : List Reply → Option (Code × Nat)
  | [] => none
  | r :: tail =>
    match r.used with
    | none => none
    | some used =>
      if r.target = target ∧ r.limit = cap ∧ 0 < used ∧ used ≤ cap then
        if candidate used = cap then
          if tail = [] then some (r.code, cap) else none
        else
          (quote target r.code (candidate used) tail).map (r.code, ·)
      else none
""",
    "order": """
def order : Kind → Nat
  | .nexus => 0
  | .pipelineGas => 1
""",
    "validCharge": """
def validCharge (c : Charge) : Bool :=
  decide (c.asset ≠ "" ∧ c.scale ≤ 28 ∧ c.digits ≤ 154 ∧ 0 < c.mantissa ∧ c.mantissa ≤ 2^511 - 1)
""",
    "checkCharges": """
def checkCharges (previous : Int) : List Charge → Bool
  | [] => true
  | c :: cs => decide (previous < (order c.kind : Int)) && validCharge c &&
      checkCharges (order c.kind) cs
""",
    "feeOK": """
def feeOK (limit : Nat) (fee : Fee) : Bool :=
  decide (fee.payer = "authority" ∧ fee.gas = limit ∧ fee.charges.length ≤ 2) &&
    checkCharges (-1) fee.charges
""",
    "checkedDraft": """
def checkedDraft (d : Draft) (target : Target) (rs : List Reply) (created : Nat) (s : Stable) :
    Draft :=
  { d with
    wellFormed := d.wellFormed && decide (s.target = target ∧ s.created = created ∧
      0 < created ∧ s.ttl = window) && feeOK s.gas s.fee
    simulationMatches := decide (estimate target rs = some (s.code, s.gas))
    expires := created + window }
""",
}


# Typed preparation and the handoff into the two existing signing models.
BROWSER_BRANCHES = {
    "Preparation.draft": """
def Preparation.draft (p : Preparation) : Draft :=
  CallBudget.checkedDraft p.raw p.target p.replies p.created p.stable
""",
    "Preparation.gas": """
def Preparation.gas (p : Preparation) :=
  ((CallBudget.estimate p.target p.replies).map Prod.snd).getD 0
""",
    "attempt": """
def attempt (i : Input c) : Attempt (digest c.blake) :=
  ⟨i.norm, i.flags, i.deployment, i.signer, i.prep.draft, i.native⟩
""",
    "original": """
def original (i : Input c) : Submission.Fields
  | "authority" => some i.prep.raw.initialAccount
  | "contract_address" => some i.prep.target.address
  | "entrypoint" => some i.prep.target.entrypoint
  | "payload" => i.prep.payload
  | "creation_time_ms" => some (toString i.prep.created)
  | "transaction_ttl_ms" => some (toString CallBudget.window)
  | "fee_payment" => some (i.writeFee ⟨"authority", i.prep.gas, []⟩)
  | _ => none
""",
    "call": """
def call (i : Input c) : Call :=
  ⟨i.original, i.writeFee i.prep.stable.fee, encode i.prep.raw.payload,
    encode i.prep.raw.signingMessage, i.secret, i.pub, i.prep.raw.scope.network,
    i.timestamp, i.nonce⟩
""",
    "nonceAllowed": """
def nonceAllowed (bs : List UInt8) : Bool :=
  decide (0 < bs.length ∧ bs.length ≤ 256) &&
    bs.all fun b => decide (33 ≤ b.toNat ∧ b.toNat ≤ 126)
""",
    "send": """
def send (i : Input c) : Option (Protocol.Exchange (digest c.blake) × Wire) := do
  let e ← record i.attempt
  if reaches (passed (digest c.blake) e.draft) .send stages ∧ nonceAllowed i.nonce then
    let wire ← submit c.blake c.sha c.json i.tx i.http i.call
    some (e, wire)
  else none
""",
    "checks": """
def checks (d : Delivery c) (expected : String) (r : Response) : Bool :=
  decide (r.stable = d.prep.stable) &&
    !Privacy.Source.denyReceipt r.tx r.entry r.receiptTx r.receiptEntry &&
    !Privacy.Source.denyAdmission r.tx r.entry expected
""",
}


if __name__ == "__main__":
    check(CONSOLE.read_text(), MODEL.read_text())
    print("Browser gas estimation, charge validation, signing and admission match the Lean projection")
