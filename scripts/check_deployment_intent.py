#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Review the local deployment and manifest gates before native verification."""

import ast
import re
from textwrap import dedent

import check_call_budget as budget
from check_canonical_request import function
from check_privacy import ROOT, native_checks, only, same

CONSOLE = budget.CONSOLE
TOOLCHAIN = ROOT / "scripts/contract_toolchain.py"
MODEL = budget.MODEL.with_name("DeploymentIntent.lean")


def block(name, body, expected):
    if list(map(ast.dump, body)) != list(map(ast.dump, ast.parse(dedent(expected)).body)):
        raise ValueError(f"unreviewed {name}")


def check(console, toolchain, model):
    # Includes actual browser dispatch, simulation hashes, use of the
    # selected path in argv, the native code hash check and signing order.
    budget.check(console, budget.MODEL.read_text(), trader=budget.TRADER.read_text())
    module = ast.parse(console)
    native_checks(module, (ROOT / "tools/contract_deploy/src/call_intent.rs").read_text())
    dispatch = only((f for f in module.body if isinstance(f, ast.FunctionDef)
                     and f.name == "execute_detached_contract_call"), "detached dispatch")
    defaults = {k.arg: v for k, v in zip(dispatch.args.kwonlyargs, dispatch.args.kw_defaults)}
    if defaults.get("artifact") is None or not same(defaults["artifact"], "None"):
        raise ValueError("browser calls cannot override the artifact")
    local = function(module, "verify_local_call_intent")
    if len(local) != 14 or not isinstance(local[2], ast.Assign):
        raise ValueError("unexpected verifier handoff")
    block("artifact selection", local[:2], """
        if artifact is None:
            record = local_call_deployment(repo_root, environment, "contract_address", request["contract_address"])
            if (record.get("code_hash_hex"), record.get("abi_hash_hex")) != (
                prepared["stable"]["code_hash_hex"], prepared["stable"]["abi_hash_hex"],
            ):
                raise ValueError("call preparation differs from the local deployment hashes")
            _, contracts = load_project(repo_root.resolve() / "iroha.contracts.toml")
            contract = next((item for item in contracts if item["name"] == record["contract_key"]), None)
            if contract is None or contract["alias"] != record.get("contract_alias"):
                raise ValueError("local deployment differs from the contract project manifest")
            artifact = contract["artifact"]
        helper = os.environ.get("SORASWAP_CONTRACT_DEPLOY_BIN") or (
            selected_iroha_root(repo_root) / "target/debug/soraswap-contract-deploy")
    """)
    block("deployment selection", function(module, "local_call_deployment"), r"""
        matches = []
        for path in (repo_root / "deployments" / environment).glob("*.deploy.json"):
            record = safe_read_json(path)
            if not isinstance(record, dict) or record.get(selector) != value:
                continue
            key = record.get("contract_key")
            if not isinstance(key, str) or not re.fullmatch(r"[a-z0-9_]+(?:\.[a-z0-9_]+)+", key):
                raise ValueError("invalid local contract key for the selected call")
            if path.name != f"{key}.deploy.json" or record.get("environment") != environment:
                raise ValueError("local deployment record differs from its environment or filename")
            matches.append(record)
        if len(matches) != 1:
            raise ValueError(f"call requires one local deployment record matching {selector}")
        return matches[0]
    """)
    block("project manifest", function(ast.parse(toolchain), "load_project"), """
        root = manifest.parent
        data = tomllib.loads(manifest.read_text())
        contracts = data.get("contracts", [])
        if not contracts:
            raise ToolchainError("contract manifest contains no contracts")
        by_name = {}
        outputs = set()
        for contract in contracts:
            name = contract["name"]
            if name in by_name:
                raise ToolchainError(f"duplicate contract name: {name}")
            source = (root / contract["source"]).resolve()
            artifact = (root / contract["artifact"]).resolve()
            if not source.is_file():
                raise ToolchainError(f"missing contract source: {source}")
            if source.suffix != ".ko":
                raise ToolchainError(f"contract source must be Kotodama: {source}")
            if not artifact.is_relative_to(root / "artifacts" / "compiled") or artifact.suffix != ".to":
                raise ToolchainError(f"contract artifact must be under artifacts/compiled/: {artifact}")
            if artifact in outputs:
                raise ToolchainError(f"duplicate contract artifact: {artifact}")
            outputs.add(artifact)
            by_name[name] = {**contract, "source": source, "artifact": artifact}
        ordered = []
        visiting = set()
        visited = set()
        def visit(name):
            if name in visiting:
                raise ToolchainError(f"contract dependency cycle at {name}")
            if name not in by_name:
                raise ToolchainError(f"unknown contract dependency: {name}")
            if name in visited:
                return
            visiting.add(name)
            for dependency in by_name[name].get("depends_on", []):
                visit(dependency)
            visiting.remove(name)
            visited.add(name)
            ordered.append(by_name[name])
        for name in by_name:
            visit(name)
        return data, ordered
    """)

    def projection(name, expected):
        matches = re.findall(rf"^def {name}\b.*?(?=\n\n)", model, re.S | re.M)
        if only(matches, name).strip() != dedent(expected).strip():
            raise ValueError(f"unreviewed Lean projection of {name}")

    projection("query", """
        def query (p : Preparation) : Query :=
          ⟨p.raw.scope.requestedEnv,p.target.address,p.stable.code⟩
    """)
    projection("select", """
        def select (ds : List Deployment) (cs : List Contract) (q : Query) : Option Choice := do
          let [r] := ds.filter (fun d => d.address == q.address) | none
          guard (valid r q.environment && r.code == q.code)
          guard (project cs)
          let c ← cs.find? (fun item => item.name == r.key)
          guard (c.alias == r.alias)
          return ⟨r,c⟩
    """)
    projection("invoke", """
        def invoke (ds : List Deployment) (cs : List Contract) (p : Preparation)
            (hash : List UInt8 → List UInt8) :=
          if reaches (passed hash p.draft) .verify stages then select ds cs (query p) else none
    """)


if __name__ == "__main__":
    check(CONSOLE.read_text(), TOOLCHAIN.read_text(), MODEL.read_text())
    print("Reviewed browser deployment, project and native artifact gates agree.")
