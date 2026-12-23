#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the estimated browser request path through both upstream adapters."""

import ast
import json
import re
from textwrap import dedent

import check_call_budget as budget
import check_canonical_request as canonical
import check_nested_disclosure as nested
from check_privacy import function, only

CONSOLE, TRADER = budget.CONSOLE, budget.TRADER
MODEL = budget.MODEL.with_name("BrowserPreflight.lean")


def adapter(source: str, module: str):
    fn = function(ast.parse(source), "execute_upstream_request")
    defaults = {key.arg: value for key, value in zip(fn.args.kwonlyargs, fn.args.kw_defaults)}
    if (fn.decorator_list or not isinstance(defaults.get("query"), ast.Constant)
            or defaults["query"].value is not None):
        raise ValueError("unexpected upstream adapter or query")
    canonical.block("browser upstream adapter", fn.body, f"""
        try:
            upstream_status, response_text, upstream_content_type = {module}proxy_torii_request(
                torii_url=torii_url, path=path,
                method="GET" if request_payload is None else "POST",
                payload=request_payload, query=query, basic_auth=signer.basic_auth,
                timeout=timeout, canonical_signer=signer, environment=environment)
        except (OSError, ValueError, HTTPException):
            raise ConnectionError("Torii request failed.") from None
        return {module}build_proxy_result(
            environment=environment, torii_url=torii_url, signer=signer, mode=mode, path=path,
            query=query, request_payload=request_payload, upstream_status=upstream_status,
            upstream_content_type=upstream_content_type, response_text=response_text)
    """)


def check(console: str, trader: str, model: str):
    # Reuse the reviewed recursive gate, simulation and preparation state
    # machine, canonical authentication and transport byte checks.
    nested.check(console, trader, nested.MODEL.read_text())
    budget.check(console, budget.MODEL.read_text(), trader=trader)
    canonical.check(canonical.AUTH.read_text(), console, canonical.LEAN.read_text())
    adapter(console, "")
    adapter(trader, "contract_console.")

    def bind(name, expected):
        matches = re.findall(rf"^def {name}\b.*?(?=\n\n)", model, re.MULTILINE | re.DOTALL)
        if only(matches, name).strip() != dedent(expected).strip():
            raise ValueError(f"review browser preflight projection of {name}")

    template = json.dumps({"payer": "authority", "value": {"charge_limits": [], "gas_limit": 0}},
                          sort_keys=True, separators=(",", ":"))
    before, after = template.rsplit("0", 1)
    bind("fee", f"""
        def fee (gas : Nat) : String :=
          {json.dumps(before)} ++ toString gas ++ {json.dumps(after)}
    """)
    bind("simPath", 'def simPath : Bytes := "/v1/contracts/call/simulate".toUTF8.data.toList')
    bind("path", """
        def path : Phase → Bytes
          | .simulation _ => simPath
          | .preparation .. => Submission.callPath
    """)
    bind("parts", """
        def parts (i : Intent) (gas : Nat) : List (String × String) :=
          [("authority",i.authority), ("contract_address",i.target.address),
           ("entrypoint",i.target.entrypoint), ("gas_limit",toString gas)] ++
          (i.payload.map fun text => ("payload",text)).toList
    """)
    bind("raw", 'def raw (name : String) := name == "gas_limit" || name == "payload"')
    bind("draft", """
        def draft (i : Intent) (gas created : Nat) : Submission.Fields
          | "authority" => some i.authority
          | "contract_address" => some i.target.address
          | "entrypoint" => some i.target.entrypoint
          | "payload" => i.payload
          | "creation_time_ms" => some (toString created)
          | "transaction_ttl_ms" => some (toString window)
          | "fee_payment" => some (fee gas)
          | _ => none
    """)
    bind("traffic", """
        def traffic (lower : Lower) (original : NestedDisclosure.Fields) (i : Intent)
            (created : Nat) (rs : List Reply) : List Packet :=
          if reject (request lower original) then []
          else (phases i.target created rs).map (packet i)
    """)
    bind("targetOf", """
        def targetOf (x : Packet) (timestamp : Nat) (nonce : Bytes) : RequestSigning.Projection.Target :=
          ⟨Submission.post,x.1,[],x.2,timestamp,nonce⟩
    """)


if __name__ == "__main__":
    check(CONSOLE.read_text(), TRADER.read_text(), MODEL.read_text())
    print("Browser simulation and preparation adapters match the reviewed preflight projection.")
