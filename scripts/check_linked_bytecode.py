#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare the linked proofs and the direct TWAMM payments to the local build."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

import check_pool_postconditions as checks
import check_twamm_payments as payments
import pool_balance_clauses as pool
from verify_contract_proofs import (
    ROOT, Images, check_exports, check_obligations, inspect_replay,
)


@dataclass(frozen=True)
class Target:
    name: str
    source: Path
    dependencies: tuple[Path, ...]
    policy: dict


def prepare(linked: pool.Inputs) -> tuple[dict[Path, bytes], list[Target], Images]:
    snapshot = linked.snapshot
    ordinary = tomllib.loads(snapshot.policy.decode())
    factory, tick = checks.factory, checks.tick
    files = linked.files()
    for module, path in ((factory, factory.FACTORY), (tick, tick.HOOK)):
        files[path] = module.annotated(snapshot.sources[ROOT / path].decode()).encode()
    for module, path in ((pool, pool.POOL), (checks.router, pool.ROUTER),
                         (checks.executor, pool.EXECUTOR), (factory, factory.FACTORY), (tick, tick.HOOK)):
        module.check_program(snapshot.sources[ROOT / path].decode(), files[path].decode())

    def target(name: str, source: Path, deps: tuple[Path, ...], policy: dict) -> Target:
        return Target(name, source, deps, {
            **policy, "bytecode_obligations_sha256": ordinary[name]["bytecode_obligations_sha256"]
        })

    targets = [
        target(checks.CONTRACT, pool.POOL, (), checks.policy(snapshot)),
        target(checks.router.CONTRACT, pool.ROUTER, (pool.POOL,), checks.router.POLICY),
        target(checks.executor.CONTRACT, pool.EXECUTOR, (pool.POOL,), checks.executor.POLICY),
        target(factory.CONTRACT, factory.FACTORY, (pool.POOL, pool.EXECUTOR), factory.policy(snapshot)),
        target(tick.CONTRACT, tick.HOOK, (pool.POOL, pool.ROUTER), tick.policy(snapshot)),
    ]
    # Preserve manifest order. Only this closed subgraph belongs in the
    # generated comparison theorem, including both intermediate contracts.
    names = {target.name for target in targets}
    contracts = [item for item in tomllib.loads(snapshot.manifest.decode())["contracts"]
                 if item["name"] in names]
    if len(contracts) != len(targets) or {item["name"] for item in contracts} != names:
        raise ValueError("linked comparison requires all five contract images")
    root = linked.staged[0] if linked.staged is not None else ROOT
    images = Images.read(contracts, root)
    if linked.staged is not None:
        # Compare the five-node subgraph to the complete C10 snapshot.
        # The two extra roots below are never taken from the normal build.
        bundle = linked.staged[1]
        if any(images.files[name] != bundle.files[name] or
               images.dependencies[name] != bundle.dependencies[name] for name in names):
            raise ValueError("C10 images changed before linked bytecode verification")
    for item in targets:
        if item.source in pool.CALLEES:
            artifact = pool.artifact(item.source)
            if files[artifact].hex() != images.files[item.name]["artifact_hex"]:
                raise ValueError(f"{item.name}: staged and local artifacts differ")
    return files, targets, images


def payment_target(linked: pool.Inputs) -> tuple[Target, bytes]:
    """Use the same hook image, without importing pool or router guarantees."""
    tick = checks.tick
    original = linked.snapshot.sources[ROOT / tick.HOOK].decode()
    source = payments.annotated(original)
    payments.check_program(original, source)
    return Target(tick.CONTRACT, tick.HOOK, (), payments.policy(linked.snapshot)), source.encode()


def check_result(linked: pool.Inputs, images: Images, target: Target, source: bytes,
                 directory: Path, version: str) -> dict:
    report = json.loads((directory / f"{target.name}.json").read_bytes())
    linked.check_bindings(report, *target.dependencies)
    compared = "its instances were deployed with that code or upgraded by a proved kaizen"
    if any(a.startswith("calls enter ") and not a.endswith(compared) for a in report["assumptions"]):
        raise ValueError(f"{target.name}: missing callee bytecode comparison")
    images.check(target.name, report["subject"])
    replay = inspect_replay(report, target.source, target.policy, version, source=source, bytecode=True)
    replay.require_complete()
    digests = check_exports(report, directory / target.name)
    check_obligations(target.source, digests, target.policy, bytecode=True)
    tick = checks.tick
    if target.source == tick.HOOK:
        effects = target.policy["effects"]
        if target.dependencies:
            calls = tick.check_exclusion(source.decode(), effects)
            tick.proof_clauses.check(target.name, target.source, source.decode(),
                                     report["units"], calls, effects)
        else:
            payments.check_coverage(source.decode(), report["units"], effects)
    print(f"{target.name} matched {replay.source} source and {replay.bytecode} production "
          f"bytecode obligations across {replay.validated} public functions.", flush=True)
    return report["subject"]


def verify(koto: Path, checker: Path, build_root: Path | None = None) -> None:
    checks.check_model(checks.MODEL.read_text())
    linked = pool.Inputs.read(build_root)
    files, targets, images = prepare(linked)
    local = tomllib.loads(linked.snapshot.manifest.decode())["profiles"]["local"]
    version = (checker / "lean-toolchain").read_text().strip().split(":v")[-1]
    (ROOT / "tmp").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="linked-images-", dir=ROOT / "tmp") as temp:
        directory, direct = Path(temp), Path(temp) / "payments"
        payment, source = payment_target(linked)
        for root, inputs in ((directory, files), (direct, {**linked.files(), payment.source: source})):
            for name, data in inputs.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_bytes(data)

        def prove(target: Target, directory: Path, expected: bytes) -> dict:
            output = directory / f"{target.name}.json"
            exports = directory / target.name
            exports.mkdir()
            command = [koto.resolve(), "verify", target.source, "--source-root", directory,
                       "--queued-ledger", "--chain-discriminant", str(local["chain_discriminant"]),
                       "--report", output, "--bytecode", "--include-artifacts",
                       "--lean", checker.resolve(), "--emit-lean", exports]
            for dependency in target.dependencies:
                command.extend(["--callee", dependency])
            subprocess.run(command, cwd=directory, check=True)
            return check_result(linked, images, target, expected, directory, version)

        # Callees are checked in Rust during each import. Replay every
        # node as a root so Lean also checks its own source and bytecode.
        with ThreadPoolExecutor(max_workers=len(targets)) as workers:
            results = [workers.submit(prove, target, directory, files[target.source]) for target in targets]
            paid = workers.submit(prove, payment, direct, source)
            subjects = {target.name: result.result() for target, result in zip(targets, results, strict=True)}
        images.verify(subjects, directory)
        # Check closure again with the independent report at the hook node.
        images.verify({**subjects, payment.name: paid.result()}, direct)
    linked.verify_current()
    if prepare(linked)[2] != images:
        raise ValueError("compiled images changed during linked bytecode verification")
    checks.check_model(checks.MODEL.read_text())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--build-root", type=Path,
                        help="use the complete copied C10 build printed by make verify-lean-c10")
    args = parser.parse_args()
    verify(args.koto, args.checker, args.build_root)
    print("Lean checked the linked contract images and every imported artifact.")
