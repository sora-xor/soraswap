"""Recognize public Iroha authorization fields while scanning JSON for credentials."""

import re


def manifest_policies(document):
    """Identify native entrypoint policies in manifests, including nested snapshots."""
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


def is_public_authorization(key, value, policies):
    if key != "authorization" or not isinstance(value, dict):
        return False
    if id(value) in policies:
        return True
    permission = value.get("manage_alias_permission")
    return (
        value.keys() == {"account_exists", "manage_alias_permission"}
        and isinstance(value["account_exists"], bool)
        and isinstance(permission, dict)
        and permission.keys() == {"name", "payload"}
        and permission["name"] == "CanManageAccountAlias"
        and isinstance(permission["payload"], dict)
    )
