"""Check the reviewed native authorization predicate and its three evidence callers."""

from __future__ import annotations

import ast

from check_privacy import ROOT, assigned, check_key_policy, function, only


def sources():
    scripts = ROOT / "scripts"
    return {name: (scripts / path).read_text() for name, path in {
        "native": "native_authorization.py", "console": "serve_contract_console.py",
        "common": "common.sh", "guards": "release_phase_guards.sh",
    }.items()}


def require_body(module, name, code):
    fn = function(module, name)
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if (fn not in module.body or fn.decorator_list
            or list(map(ast.dump, body)) != list(map(ast.dump, ast.parse(code).body))):
        raise ValueError(f"unreviewed native authorization handling in {name}")


def check(*, native, console, common, guards):
    """Exact AST checks ignore formatting and comments. No shell code is executed."""
    native = ast.parse(native)
    require_body(native, "manifest_policies", r'''
policies = set()
pending = [document]
while pending:
    node = pending.pop()
    if isinstance(node, list):
        pending.extend(node)
        continue
    if not isinstance(node, dict):
        continue
    pending.extend(node.values())
    if not all(isinstance(node.get(key), str) for key in ("code_hash", "abi_hash", "compiler_fingerprint")):
        continue
    if not isinstance(node.get("entrypoints"), list) or not isinstance(node.get("permissions"), list):
        continue
    names = {row["name"] for row in node["permissions"] if isinstance(row, dict)
             and isinstance(row.get("name"), str) and re.fullmatch(r"[A-Za-z_]\w*", row["name"], re.ASCII)}
    for entry in node["entrypoints"]:
        if not isinstance(entry, dict) or not isinstance(entry.get("name"), str):
            continue
        policy = entry.get("authorization")
        if not isinstance(policy, dict) or policy.keys() != {"kind", "value"}:
            continue
        if ((policy["kind"] in ("Anyone", "RuntimeLifecycle") and policy["value"] is None)
                or (policy["kind"] == "Permission" and isinstance(policy["value"], str)
                    and policy["value"] in names)):
            policies.add(id(policy))
return policies
''')
    require_body(native, "is_public_authorization", '''
if key != "authorization" or not isinstance(value, dict):
    return False
if id(value) in policies:
    return True
permission = value.get("manage_alias_permission")
return (value.keys() == {"account_exists", "manage_alias_permission"}
        and isinstance(value["account_exists"], bool)
        and isinstance(permission, dict)
        and permission.keys() == {"name", "payload"}
        and permission["name"] == "CanManageAccountAlias"
        and isinstance(permission["payload"], dict))
''')

    console = ast.parse(console)
    common = common.split("soraswap_redact_sensitive_text() {", 1)[-1]
    evidence = ast.parse(common.split("python3 -c '", 1)[-1].split("\n' ", 1)[0])
    guards = guards.split("release_phase_guard_require_no_sensitive_diagnostic_leaks() {", 1)[-1]
    phase = ast.parse(guards.split("<<'PY'\n", 1)[-1].split("\nPY\n", 1)[0])
    expected = ast.parse("from native_authorization import is_public_authorization, manifest_policies").body[0]
    for module in (console, evidence, phase):
        imports = (n for n in module.body if isinstance(n, ast.ImportFrom) and n.module == "native_authorization")
        if ast.dump(only(imports, "native authorization import")) != ast.dump(expected):
            raise ValueError("changed native authorization import")
    check_key_policy(console, evidence)
    if (ast.literal_eval(assigned(phase, "SENSITIVE_KEYS")) != ast.literal_eval(assigned(evidence, "SENSITIVE_KEYS"))
            or ast.dump(function(phase, "sensitive_key")) != ast.dump(function(evidence, "sensitive_key"))):
        raise ValueError("release guard and redactor use different credential names")
    require_body(console, "contains_sensitive_diagnostic_value", '''
if policies is None:
    policies = manifest_policies(value)
if isinstance(value, str):
    return string_contains_sensitive_key(value)
if isinstance(value, dict):
    for key, entry in value.items():
        native_authorization = is_public_authorization(key, entry, policies)
        if sensitive_request_key(key) and not native_authorization and entry not in (None, ""):
            return True
        if isinstance(key, str) and query_value_contains_sensitive_key(key):
            return True
        if contains_sensitive_diagnostic_value(entry, policies):
            return True
if isinstance(value, list):
    return any(contains_sensitive_diagnostic_value(entry, policies) for entry in value)
return False
''')
    require_body(evidence, "redacted_json", '''
if isinstance(value, JsonNumber):
    return value.literal
if isinstance(value, str):
    return json.dumps(redact_text(value), ensure_ascii=False)
if isinstance(value, list):
    return "[" + ",".join(redacted_json(item) for item in value) + "]"
if isinstance(value, dict):
    redacted = {}
    for raw_key, item in value.items():
        key = json.dumps(redact_text(raw_key), ensure_ascii=False)
        native_authorization = is_public_authorization(raw_key, item, policies)
        redacted[key] = json.dumps("[redacted]") if sensitive_key(raw_key) and not native_authorization else redacted_json(item)
    return "{" + ",".join(key + ":" + item for key, item in redacted.items()) + "}"
return json.dumps(value)
''')
    require_body(phase, "has_sensitive", '''
if isinstance(value, str):
    return sensitive_text(value)
if isinstance(value, list):
    return any(has_sensitive(item) for item in value)
if isinstance(value, dict):
    for key, item in value.items():
        if sensitive_text(key):
            return True
        native_authorization = is_public_authorization(key, item, policies)
        if sensitive_key(key) and not native_authorization and item != "[redacted]":
            return True
        if has_sensitive(item):
            return True
return False
''')
    for module, code in ((evidence, '''
document = json.load(sys.stdin, parse_float=JsonNumber, parse_int=JsonNumber)
policies = manifest_policies(document)
print(redacted_json(document))
'''), (phase, '''
document = json.loads(path.read_text(encoding="utf-8"))
policies = manifest_policies(document)
if has_sensitive(document):
    raise SystemExit(1)
''')):
        if list(map(ast.dump, module.body[-3:])) != list(map(ast.dump, ast.parse(code).body)):
            raise ValueError("changed authorization document or scan")


if __name__ == "__main__":
    check(**sources())
    print("Native authorization and recursive evidence checks match the reviewed source.")
