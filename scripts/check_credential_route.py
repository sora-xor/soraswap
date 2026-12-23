# SPDX-License-Identifier: Apache-2.0
"""Bind the catalog, HTTP origins, reply filter and shell failures to CredentialRoute."""
import ast
from pathlib import Path

import check_event_stream as stream
import check_mutation_consent as consent
import check_response_tokens as response
from check_privacy import assigned, function, only

MODEL = Path(consent.MODEL).with_name("CredentialRoute.lean")
CONSOLE, TRADER = consent.CONSOLE, consent.TRADER
SHELL = CONSOLE.with_name("current_torii_contract.py")
COMMON = CONSOLE.with_name("common.sh")


def check_shell(source: str, console: ast.Module, common: str):
    shell = ast.parse(source)
    for stmt in ("import errno", "from http.client import HTTPException", "from urllib.error import URLError"):
        expected = ast.dump(ast.parse(stmt).body[0])
        only((node for node in shell.body if ast.dump(node) == expected), stmt)
    transport = function(shell, "_execute_once")
    if transport.decorator_list or transport not in shell.body:
        raise ValueError("unexpected wrapper around shell transport")
    consent.match(transport.body, '''
        try:
            status, response_text, content_type = proxy_torii_request(
                torii_url, path, method="POST", payload=request_payload, query=None,
                basic_auth=signer.basic_auth, timeout=timeout, canonical_signer=signer,
                environment=environment)
        except (OSError, ValueError, HTTPException) as exc:
            if mode != "call-submit":
                reason = exc.reason if isinstance(exc, URLError) else exc
                if isinstance(reason, TimeoutError):
                    raise ConnectionError("Torii request timed out.") from None
                if isinstance(reason, ConnectionResetError):
                    raise ConnectionError("Connection reset by Torii.") from None
                if isinstance(reason, ConnectionRefusedError):
                    raise ConnectionError("Connection refused by Torii.") from None
                if isinstance(reason, OSError) and reason.errno == errno.EADDRNOTAVAIL:
                    raise ConnectionError("Torii connection failed (EADDRNOTAVAIL).") from None
            raise ConnectionError("Torii request failed.") from None
        return build_proxy_result(environment=environment,torii_url=torii_url,signer=signer,
            mode=mode,path=path,query=None,request_payload=request_payload,
            upstream_status=status,upstream_content_type=content_type,response_text=response_text)
    ''', "shell request")
    submit = function(console, "execute_detached_contract_call")
    consent.match(submit.body[10:11], '''
        try:
            submission_payload = execute_upstream_request(environment=environment, signer=signer,
                torii_url=torii_url, mode="call-submit",path="/v1/contracts/call",
                request_payload=submission_request, timeout=timeout)
        except (ConnectionError, TimeoutError, OSError) as exc:
            return {"ok": False,"error_code":"contract_call_submission_failed",
                    "error":str(exc),"attempted_tx_hash":expected_hash}
    ''', "submission failure")
    branch = function(shell, "_successful_response").body[0]
    if not isinstance(branch, ast.If) or ast.unparse(branch.test) != "not result.get('ok')":
        raise ValueError("unexpected shell reply classification")
    consent.match(branch.body[:1], '''
        if (result.get("error_code") == "contract_call_submission_failed"
                and "attempted_tx_hash" in result and "upstream_status" not in result):
            raise ContractSubmissionError(f"Torii request failed. Check transaction {result['attempted_tx_hash']}.")
    ''', "attempted hash")
    main = function(shell, "main")
    call = only((node for node in main.body if isinstance(node, ast.If)
                 and ast.unparse(node.test) == "args.command == 'call'"), "shell call")
    consent.match(call.body, '''
        result = execute_detached_contract_call(_execute_once, environment=args.environment,
            signer=signer, torii_url=args.torii_url, request_payload=request,
            artifact=args.artifact, preserve_shell_timing=True, timeout=args.timeout)
        response = _successful_response(result, context="contract call submission")
    ''', "shell submission")
    consent.match(shell.body[-1:], '''
        if __name__ == "__main__":
            try:
                raise SystemExit(main())
            except ContractSubmissionError as exc:
                print(f"current Torii contract submission requires reconciliation: {exc}", file=sys.stderr)
                raise SystemExit(75)
            except (ContractTransportError,OSError,ValueError) as exc:
                print(f"current Torii contract request failed: {exc}",file=sys.stderr)
                raise SystemExit(1)
    ''', "shell exit status")
    # Check the decision in submit_contract_call, which owns the retry loop.
    body = common.partition("\nsubmit_contract_call() {")[2].partition("\n}")[0]
    if body.count("invoke_status=$?") != 1 or body.count("continue") != 1 or body.count(
            '''    else
      invoke_status=$?
    fi

    helper_error="$(<"$helper_error_file")"
    redacted_error="$(soraswap_redact_sensitive_text "$helper_error")"
    if (( invoke_status != 75 )) && soraswap_ledger_submit_error_retryable "$helper_error" && (( attempt < retry_count )); then
      echo "contract call submit failed transiently for $contract_id.$entrypoint; retrying the same creation_time_ms=$creation_time_ms ($attempt/$retry_count): $redacted_error" >&2
      sleep "$retry_delay"
      attempt=$(( attempt + 1 ))
      continue
    fi
    rm -f "$helper_error_file"
    echo "current Torii contract call failed for $contract_id.$entrypoint: $redacted_error" >&2
    return "$invoke_status"''') != 1:
        raise ValueError("review shell submission retry decision")


def check(console: str, trader: str, model: str):
    # Includes the exact catalog suffix, signer lookup, both resolution paths
    # and call authorization. The reply checker covers the entire proxy tail.
    consent.check(console, trader, consent.MODEL.read_text())
    response.check(console, response.MODEL.read_text())
    app, ui = ast.parse(console), ast.parse(trader)
    check_shell(SHELL.read_text(), app, COMMON.read_text())
    stream.reviewed(app, stream.ORIGINS)
    consent.match(consent.body(app, "normalize_torii_url", "value"), """
        if not value:
            return None
        return value.rstrip("/")
    """, "URL normalization")
    consent.match(consent.body(app, "resolve_proxy_environment", "self environment"), """
        if not environment:
            raise ValueError("environment is required")
        env_record, signer = self.state.resolve_environment(environment)
        torii_url = normalize_torii_url(env_record.get("torii_url"))
        if not torii_url:
            raise ValueError(f"no Torii URL is known for environment {environment}")
        return env_record, signer, torii_url
    """, "console selection")
    for module, lib in ((app, ""), (ui, "contract_console.")):
        http = ast.parse("from http.client import HTTPException").body[0]
        only((n for n in module.body if ast.dump(n) == ast.dump(http)), "HTTPException import")
        method = function(module, "execute_upstream_request")
        if method.decorator_list:
            raise ValueError("unexpected wrapper around the proxy")
        consent.match(method.body, f"""
            try:
                upstream_status, response_text, upstream_content_type = {lib}proxy_torii_request(
                    torii_url=torii_url, path=path, method="GET" if request_payload is None else "POST",
                    payload=request_payload, query=query, basic_auth=signer.basic_auth, timeout=timeout,
                    canonical_signer=signer, environment=environment)
            except (OSError, ValueError, HTTPException):
                raise ConnectionError("Torii request failed.") from None
            return {lib}build_proxy_result(environment=environment, torii_url=torii_url, signer=signer,
                mode=mode, path=path, query=query, request_payload=request_payload,
                upstream_status=upstream_status, upstream_content_type=upstream_content_type,
                response_text=response_text)
        """, "upstream handoff")
    proxy = function(app, "proxy_torii_request")
    payload = assigned(proxy, "encoded_payload")
    start = only((i for i, s in enumerate(proxy.body) if isinstance(s, ast.Assign)
                  and s.value is payload), "start of checked response handling")
    consent.match(proxy.body[:start], r'''
        configured_origin = url_origin(torii_url, require_https=basic_auth is not None, require_root=True)
        parsed_path = urllib.parse.urlsplit(path)
        if (not path.startswith("/") or path.startswith("//") or parsed_path.scheme or parsed_path.netloc
                or parsed_path.query or parsed_path.fragment or "\\" in path):
            raise ValueError("upstream Torii path must be a root-relative path without query or fragment")
        request_url = f"{torii_url.rstrip('/')}{path}"
        if url_origin(request_url, require_https=basic_auth is not None) != configured_origin:
            raise ValueError("upstream request escaped the configured Torii origin")
        query_string = encoded_query(query)
        if query_string:
            request_url = f"{request_url}?{query_string}"
    ''', "root and request checks")
    consent.match(consent.body(app, "encoded_query", "query"), '''
        if not query:
            return ""
        items: list[tuple[str, str]] = []
        for key, raw_value in query.items():
            values = raw_value if isinstance(raw_value, (list, tuple)) else [raw_value]
            for value in values:
                if value in (None, ""):
                    continue
                items.append((key, str(value)))
        return urllib.parse.urlencode(items, doseq=True)
    ''', "query encoding")
    if model.count("namespace Projection") != 1 or model.count("end Projection") != 1 or (
            model.partition("namespace Projection")[2].partition("end Projection")[0].strip() != PROJECTION):
        raise ValueError("review the CredentialRoute equations")


PROJECTION = '''def checked (dep : Deployment) (cfg : Option Endpoint) (auth : Auth) :=
  if auth.isSome && cfg.isNone then Deployment.invalid else dep

def notice (cfg : Option Endpoint) (auth : Auth) : List String :=
  if auth.isSome && cfg.isNone then
    ["Basic Auth requires a configured signer Torii origin; refusing proxy requests"]
  else []

def catalog (dep : Deployment) (cfg : Option Endpoint) (auth : Auth) :=
  select (checked dep cfg auth) cfg

def header (c : Codecs) (login password : String) :=
  "Basic " ++ c.base64 (login ++ ":" ++ password)

def outgoing (c : Codecs) (r : Request) (a : Auth) : Option (String × String) := do
  let root ← catalog r.deployed r.signer a
  guard (r.accepted && !denyScheme a.isSome r.rootScheme &&
    !denyScheme a.isSome r.requestScheme && !denyOrigin r.target root.origin)
  let (login, password) ← a
  return (r.target, header c login password)

inductive Failure where
  | os | invalid | protocol | timedOut | reset | refused | address

abbrev Reply := Nat × String × Option String
abbrev Upstream := Except (Failure × String) Reply

def handoff (ts : List String) (parse : String → DecodedReply.Json) :
    Upstream → Except String Reply
  | .error _ => .error "Torii request failed."
  | .ok (status,body,mime) =>
    if DecodedReply.wireGate ts body mime (DecodedReply.pairTree (parse body)) = some false then
      .ok (status,body,mime)
    else .error "Torii request failed."

def diagnostic (submit : Bool) (cause : Failure) :=
  if submit then "Torii request failed."
  else match cause with
    | .timedOut => "Torii request timed out."
    | .reset => "Connection reset by Torii."
    | .refused => "Connection refused by Torii."
    | .address => "Torii connection failed (EADDRNOTAVAIL)."
    | _ => "Torii request failed."

def shell (submit : Bool) (ts : List String) (parse : String → DecodedReply.Json) :
    Upstream → Except String Reply
  | .error (cause,_) => .error (diagnostic submit cause)
  | .ok response => handoff ts parse (.ok response)

def dispatch (hash : String) (ts : List String) (parse : String → DecodedReply.Json)
    (input : Upstream) : Except (Nat × String × String) Reply :=
  match shell true ts parse input with
  | .ok response => .ok response
  | .error _ => .error (75, hash, "Torii request failed. Check transaction " ++ hash ++ ".")

def retry (code : Nat) (transient : Bool) (attempt limit : Nat) :=
  code != 75 && transient && decide (attempt < limit)'''


if __name__ == "__main__":
    check(CONSOLE.read_text(), TRADER.read_text(), MODEL.read_text())
    print("Checked signer origins, proxy replies, shell failures and submission retry decision")
