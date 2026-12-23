#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run isolated bridge mutations against the unchanged queued-ledger postconditions."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

import bridge_clauses as g
import check_bridge_postconditions as bridge
import proof_clauses
import verify_contract_proofs as proofs


@dataclass(frozen=True)
class Change:
    method: str
    field: str
    before: str
    after: str

    def apply(self, source: str) -> str:
        if self.before == self.after or source.count(self.before) != 1:
            raise ValueError(f"review bridge mutation for {self.method}.{self.field}")
        changed = source.replace(self.before, self.after)
        if proof_clauses.annotations(changed) != proof_clauses.annotations(source):
            raise ValueError("bridge mutation must preserve the annotations and their locations")
        return changed

    def target(self, source: str) -> tuple[tuple[int, int], proof_clauses.Clause]:
        # Use the same field order as the translation to BridgeClauses.lean.
        labels = list(g.INITIAL) if self.method == "hajimari" else [
            *bridge.translation.ORIGINAL.get(self.method, "").split(), *g.additions(self.method)]
        sites = [(loc, clause) for loc, clause in proof_clauses.annotations(source).items()
                 if clause.owner == self.method and clause.kind == "ensures"]
        return dict(zip(labels, sites, strict=True))[self.field]


OUTBOUND = "destination: vault,\n                asset: local_asset,\n                amount: amount,"
INBOUND = "destination: recipient,\n                    asset: local_asset,\n                    amount: amount,"
CASES = (
    Change("hajimari", "owner", "BridgeGuardian = guardian;", "BridgeGuardian = treasury;"),
    Change(g.ROTATE, "authority", "assert_owner();\n        BridgeProofAuthority = proof_authority;",
           "assert_proof_authority();\n        BridgeProofAuthority = proof_authority;"),
    Change(g.LIFT, "operator", "assert_owner();\n        GuardianPausedAsset",
           "assert_proof_authority();\n        GuardianPausedAsset"),
    Change(g.SEND, "safe", "assert_route_asset_not_paused(route);\n        require(!OutboundRoute",
           "\n        require(!OutboundRoute"),
    Change(g.SEND, "issuer", "OutboundSender[transfer] = sender;", "OutboundSender[transfer] = TreasuryAccount;"),
    Change(g.SEND, "nextNonce", "NextOutboundNonce[route] = next_nonce + 1;", "NextOutboundNonce[route] = next_nonce;"),
    Change(g.SEND, "balances", OUTBOUND, OUTBOUND.replace("amount: amount,", "amount: amount + amount,")),
    Change(g.RECEIVE, "balances", INBOUND, INBOUND.replace("amount: amount,", "amount: amount + amount,")),
    Change(g.RECEIVE, "authorized", "assert_proof_authority();\n        assert_route_exists(route);",
           "assert_owner();\n        assert_route_exists(route);"),
    Change(g.RECEIVE, "consumed", "ConsumedInbound[message_id] = 1;", ""),
)


def check_result(report: dict, policy: dict, source: str, change: Change | None) -> str:
    proofs.check_subject(report, g.BRIDGE, policy, source.encode())
    units = report["units"]
    if report["assumptions"] != list(proofs.QUEUED_ASSUMPTIONS):
        raise ValueError("bridge controls require the queued ledger without imported guarantees")
    if (len(units) != len(policy["units"]) or
            {u["name"]: len(u["obligations"]) for u in units} != policy["units"] or
            proofs.specification_hash(units) != policy["specification_sha256"]):
        raise ValueError("bridge mutation changed the reviewed specification")
    totals = Counter(proved=0, refuted=0, unknown=0, unsupported=0)
    failures = []
    for unit in units:
        for claim in unit["obligations"]:
            totals[claim["status"]] += 1
            if claim["status"] != "proved":
                failures.append((unit["name"], claim))
    if dict(totals) != report["totals"]:
        raise ValueError("unexpected bridge verification totals")
    if change is None:
        bridge.check_coverage(source, units, policy["effects"])
        return "proved"
    if len(failures) != 1:
        raise ValueError(f"expected exactly one unproved postcondition for {change.method}.{change.field}")
    method, failed = failures[0]
    (line, col), expected = change.target(source)
    if (method != change.method or failed["kind"] != "ensures" or failed["status"] not in {"unknown", "refuted"}
            or failed["location"] != {"file": str(g.BRIDGE), "line": line, "column": col}
            or tuple(t[0] for t in proof_clauses.tokens(failed["title"])) != expected.body):
        raise ValueError(f"expected rejection of {change.method}.{change.field}")
    return failed["status"]


def check(koto: Path) -> dict[str, str]:
    snapshot = proofs.Snapshot.read(proofs.ROOT)
    policy = bridge.policy(snapshot)
    original = snapshot.sources[proofs.ROOT / g.BRIDGE].decode()
    source = g.annotated(original)
    bridge.check_program(original, source)
    profile = tomllib.loads(snapshot.manifest.decode())["profiles"]["local"]
    results = {}
    for change in (None, *CASES):
        name = f"{change.method}.{change.field}" if change else "baseline"
        staged = change.apply(source) if change else source
        with tempfile.TemporaryDirectory(prefix="bridge-mutation-") as directory:
            root = Path(directory).resolve()
            (root / g.BRIDGE).parent.mkdir(parents=True)
            (root / g.BRIDGE).write_bytes(staged.encode())
            output = root / "report.json"
            result = subprocess.run(
                [koto.resolve(), "verify", g.BRIDGE, "--source-root", root, "--queued-ledger",
                 "--chain-discriminant", str(profile["chain_discriminant"]), "--report", output],
                cwd=root, capture_output=True)
            if result.returncode != (8 if change else 0) or not output.is_file():
                raise ValueError(f"{name}: expected verification report, got exit {result.returncode}")
            status = check_result(json.loads(output.read_bytes()), policy, staged, change)
            if change:
                results[name] = status
    snapshot.verify_current(proofs.ROOT)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    results = check(parser.parse_args().koto)
    for field, status in results.items():
        print(f"Bridge mutation {field} returned {status} on that postcondition only.")
