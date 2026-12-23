# SPDX-License-Identifier: Apache-2.0
"""Check browser handoffs between the reviewed resolvers and Torii proxies.

check_mutation_consent and check_credential_route bind the shared resolvers
and proxy methods. Allocation and SSE have their own source checks. Here we
follow the selected binding through the remaining GET, batch and bridge paths.
"""
import ast

from check_mutation_consent import CONSOLE, TRADER, body, match
from check_privacy import calls, forwards, only, same, same_target, writes


def owner(module, name):
    return only((n for n in module.body if isinstance(n, ast.ClassDef) and n.name == name), name)


def guarded(stmts, method, expected):
    lookup = only((s for s in stmts if isinstance(s, ast.Try) and calls(s, method)), method)
    if (lookup.orelse or lookup.finalbody or not lookup.handlers
            or any(not isinstance(h.body[-1], ast.Return) for h in lookup.handlers)):
        raise ValueError(f"failed {method} must stop the request")
    match(lookup.body, expected, method)
    return lookup


def handoff(stmts, *, batch=False, bridge=False):
    block = ast.Module(body=stmts, type_ignores=[])
    if bridge:
        lookup = guarded(stmts, "resolve_contract",
                         "env_record, bridge_contract, signer = self.state.resolve_contract("
                         "environment, BRIDGE_CONTRACT_KEY)")
        endpoint = only((s for s in stmts if same_target(s, "torii_url")), "bridge endpoint")
        if (not same(endpoint.value, "normalize_torii_url(env_record.get('torii_url'))")
                or len(writes(block, "env_record")) != 1 or endpoint.lineno <= lookup.end_lineno):
            raise ValueError("bridge endpoint must come from the resolved contract environment")
        inspections = only((s for s in stmts if isinstance(s, ast.For) and same(s.iter, "inspections")),
                           "bridge inspection loop")
        dispatch = inspections.body
    else:
        record = "env_record" if batch else "_"
        lookup = guarded(stmts, "resolve_proxy_environment",
                         f"{record}, signer, torii_url = self.resolve_proxy_environment(environment)")
        endpoint = lookup
        dispatch = stmts

    # The batch inherits its environment from the enclosing POST method.
    if (len(writes(block, "environment")) != (0 if batch else 1)
            or len(writes(block, "signer")) != 1 or len(writes(block, "torii_url")) != 1):
        raise ValueError("reassigned browser profile or endpoint")
    if not batch:
        env = only((s for s in stmts if same_target(s, "environment")), "environment selector")
        expected = ("body.get('environment', '')" if bridge else
                    "str((query_params.pop('environment', [''])[0]) or '').strip()")
        if env.lineno >= lookup.lineno or not same(env.value, expected):
            raise ValueError("unexpected environment selector before browser lookup")
    call = only(calls(block, "execute_upstream_request"), "browser proxy request")
    send = only((s for s in dispatch if isinstance(s, ast.Try) and len(s.body) == 1
                 and isinstance(s.body[0], ast.Assign) and s.body[0].value is call), "proxy handoff")
    if (send.lineno <= endpoint.end_lineno or call.args
            or not same(call.func, "self.execute_upstream_request")):
        raise ValueError("unexpected browser proxy dispatch")
    forwards(call, environment="environment", signer="signer", torii_url="torii_url")


def handler_routes(module, *, trader):
    handler = owner(module, "TraderUiHandler" if trader else "ContractConsoleHandler")
    reads = ("handle_torii_read_proxy", "handle_pipeline_transaction_status",
             "handle_chain_height" if trader else "handle_transactions_history")
    lib = "contract_console." if trader else ""
    for name in reads:
        args = "self parsed upstream_path" if name == "handle_torii_read_proxy" else "self parsed"
        stmts = body(handler, name, args)
        parse = guarded(stmts, "parse_bounded_query", f"query_params = {lib}parse_bounded_query(parsed.query)")
        if len(stmts) < 2 or parse is not stmts[0] or not same_target(stmts[1], "environment"):
            raise ValueError(f"unexpected query selection in {name}")
        handoff(stmts)

    post = body(handler, "do_POST", "self")
    if trader:
        batch = only((s for s in post if isinstance(s, ast.If)
                      and same(s.test, "parsed.path == '/api/view/batch'")), "batch branch")
        index = post.index(batch)
        if not index or batch.orelse or not isinstance(batch.body[-1], ast.Return):
            raise ValueError("unexpected trader batch branch")
        match(post[index - 1:index], "environment = body.get('environment', '')", "batch environment")
        handoff(batch.body, batch=True)
    else:
        state = owner(module, "ContractConsoleState")
        match(body(state, "resolve_contract", "self environment contract_key"), """
            env_record, signer = self.resolve_environment(environment)
            for contract in env_record.get("contracts") or []:
                if contract.get("contract_key") == contract_key:
                    return env_record, contract, signer
            raise KeyError(f"contract {contract_key} is not deployed in environment {environment}")
        """, "contract resolution")
        handoff(body(handler, "handle_bridge_inspect", "self"), bridge=True)

    # Reject a second direct transport or a new proxy caller pending review.
    callers = {name: 1 for name in reads}
    callers["do_POST"] = 2 if trader else 1
    callers["handle_launchpad_allocation" if trader else "handle_bridge_inspect"] = 1
    for name, count in callers.items():
        fn = only((m for m in handler.body if isinstance(m, ast.FunctionDef) and m.name == name), name)
        if len(calls(fn, "execute_upstream_request")) != count:
            raise ValueError(f"unexpected browser proxy calls in {name}")
    proxy = only(calls(handler, "proxy_torii_request"), "browser transport")
    wrapper = only((m for m in handler.body if isinstance(m, ast.FunctionDef)
                    and m.name == "execute_upstream_request"), "browser proxy")
    if (len(calls(handler, "execute_upstream_request")) != sum(callers.values())
            or proxy not in calls(wrapper, "proxy_torii_request")):
        raise ValueError("unreviewed browser transport")


def check(console: str, trader: str):
    handler_routes(ast.parse(console), trader=False)
    handler_routes(ast.parse(trader), trader=True)


if __name__ == "__main__":
    check(CONSOLE.read_text(), TRADER.read_text())
    print("Checked browser profile forwarding on GET, batch, and bridge requests")
