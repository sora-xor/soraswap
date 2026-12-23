#!/usr/bin/env python3
"""Drive the current koto CLI from the SoraSwap contract manifest."""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

from secure_client_config import resolve_account_discriminant


class ToolchainError(ValueError):
    pass


def load_project(manifest: Path):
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


def sample(type_name):
    if type_name in {"int", "quantity", "decimal"}:
        return "0"
    return {"AccountId": "<account-address>", "AssetDefinitionId": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
            "DomainId": "sample.universal", "Name": "sample", "bytes": "0x",
            "bool": False, "Json": {}, "DataSpaceId": "0"}.get(type_name)


def compiler_outputs(artifact):
    """Retain the exact current native build generation, including verification data."""
    record = artifact.parent / ".fingerprints" / f"{artifact.name}.record"
    pairs = [line.split("=", 1) for line in record.read_text().splitlines()]
    if any(len(pair) != 2 for pair in pairs):
        raise ToolchainError(f"invalid native build record: {record}")
    fields = dict(pairs)
    keys = {"schema", "input", "artifact_hash", "artifact", "manifest", "source_map", "budget", "interface"}
    if (len(pairs) != len(keys) or set(fields) != keys
            or fields["schema"] != "kotodama-build-v1" or fields["interface"] != "-"
            or any(not re.fullmatch(r"[0-9a-f]{64}", fields[key])
                   for key in keys - {"schema", "interface"})):
        raise ToolchainError(f"invalid native build record: {record}")
    generation = artifact.parent / ".sidecars" / fields["artifact_hash"] / fields["input"]
    paths = {artifact, artifact.with_suffix(".manifest.json"), record,
             generation / "source-map.json", generation / "budget.json"}
    for path in paths:
        if not path.is_file():
            raise ToolchainError(f"missing native compiler output: {path}")
    return paths


def render_schema(manifest, contracts):
    lines = ["# Contract Interface Schema", "", f"Manifest: `./{manifest.name}`", ""]
    for contract in contracts:
        path = contract["artifact"].with_suffix(".manifest.json")
        interface = json.loads(path.read_text())
        entrypoints = interface["entrypoints"]
        lines.extend([f"## {contract['name']}", "",
                      f"- Manifest: `./{path.relative_to(manifest.parent).as_posix()}`",
                      f"- Public entries: `{len(entrypoints)}`",
                      f"- State keys: `{len(interface['states'])}`", ""])
        for entry in entrypoints:
            kind = entry["kind"]["kind"].lower()
            lines.extend([f"### {entry['name']}", "", f"- Kind: `{kind}`",
                          f"- Return: `{entry.get('return_type') or '()'}`", "- Sample payload:", "",
                          "```json", json.dumps({p["name"]: sample(p["type_name"])
                                                for p in entry["params"]}, indent=2, sort_keys=True),
                          "```", ""])
    return "\n".join(lines)


def client_discriminant(config):
    account = tomllib.loads(config.read_text()).get("account", {})
    if not isinstance(account, dict):
        raise ToolchainError("selected client config requires an account table")
    try:
        value = resolve_account_discriminant(account)
    except ValueError as exc:
        raise ToolchainError(f"selected client config requires a valid account network: {exc}") from exc
    if value is None:
        raise ToolchainError("selected client config requires an account profile or explicit account chain discriminant")
    return value


def run(args):
    manifest = args.manifest.resolve()
    root = manifest.parent
    data, contracts = load_project(manifest)
    profile = data.get("profiles", {}).get(args.profile)
    if profile is None:
        raise ToolchainError(f"unknown profile: {args.profile}")
    discriminant = profile.get("chain_discriminant")
    selected_config = getattr(args, "client_config", None)
    if selected_config is not None:
        config = selected_config if selected_config.is_absolute() else root / selected_config
        configured = client_discriminant(config)
        if discriminant is not None and configured != discriminant:
            raise ToolchainError(f"client config discriminant does not match profile {args.profile}")
        discriminant = configured
    if not isinstance(discriminant, int) or isinstance(discriminant, bool) or not 1 <= discriminant <= 65535:
        config_path = profile.get("client_config")
        config = root / config_path if config_path else None
        if config and config.is_file():
            discriminant = client_discriminant(config)
        if not isinstance(discriminant, int) or isinstance(discriminant, bool) or not 1 <= discriminant <= 65535:
            raise ToolchainError(f"profile {args.profile} requires an explicit account chain discriminant")
    if args.profile == "testnet" and discriminant != 369:
        raise ToolchainError("Taira requires account chain discriminant 369")
    flags = ["--source-root", str(root), "--chain-discriminant", str(discriminant)]

    def koto(command, *arguments):
        target = ["--host-profile", "iroha.ivm.c10.v1"] if command in {"build", "test"} else []
        subprocess.run([str(args.koto), command, *map(str, arguments), *target, *flags], cwd=root, check=True)

    def build(contract, verify=False):
        output = contract["artifact"]
        if not verify:
            output.parent.mkdir(parents=True, exist_ok=True)
        koto("build", contract["source"], "--out", output,
             "--manifest-out", output.with_suffix(".manifest.json"), *(["--verify"] if verify else []))
        if not output.is_file() or not output.with_suffix(".manifest.json").is_file():
            raise ToolchainError(f"compiler did not produce required artifacts for {contract['name']}")

    test_paths = []
    if args.command == "test":
        for test in data.get("tests", []):
            path = test.get("path")
            if not isinstance(path, str):
                raise ToolchainError("manifest test path must be a string")
            path = root / path
            if not path.is_file():
                raise ToolchainError(f"missing manifest test path: {path}")
            test_paths.append(path)
        if not test_paths:
            raise ToolchainError("contract manifest contains no tests")

    dependencies = {dependency for c in contracts for dependency in c.get("depends_on", [])}
    if args.command == "check":
        for contract in contracts:
            koto("check", contract["source"])
            if contract["name"] in dependencies:
                build(contract)
    elif args.command in {"build", "test"}:
        for contract in contracts:
            build(contract)
        expected = set().union(*(compiler_outputs(c["artifact"]) for c in contracts))
        for path in (root / "artifacts" / "compiled").rglob("*"):
            if path.is_file() and path not in expected:
                path.unlink()
        for path in test_paths:
            koto("test", path)
    elif args.command == "schema":
        for contract in contracts:
            build(contract, verify=True)
        output = args.out if args.out.is_absolute() else root / args.out
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(render_schema(manifest, contracts))
        print(f"wrote {output.relative_to(root) if output.is_relative_to(root) else output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("check", "build", "test", "schema"))
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--profile", default="local")
    parser.add_argument("--client-config", type=Path,
                        help="bind compilation to the selected deployment client discriminant")
    parser.add_argument("--koto", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=Path("docs/interface_specs/generated.md"))
    args = parser.parse_args()
    try:
        run(args)
    except subprocess.CalledProcessError as error:
        return error.returncode
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"contract toolchain failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
