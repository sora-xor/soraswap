# SPDX-License-Identifier: Apache-2.0
"""Ledger-only consequences of the pool summaries that cross a contract boundary.

The caller cannot name the pool's private vault or pair. For a single row,
cancel the caller's own transfers and restrict what remains to a possible
change from the two pool legs. See SoraSwap.PoolChanges for the arithmetic.
"""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import re
from types import MappingProxyType
from typing import Mapping

from contract_projection import separate
from verify_contract_proofs import ROOT, Images, Snapshot, permission_tokens, source_hash

POOL = Path("contracts/dlmm/dlmm_pool.ko")
ROUTER = Path("contracts/dlmm/dlmm_router.ko")
EXECUTOR = Path("contracts/launchpad/liquidity_executor.ko")
CALLEES = {POOL: "DlmmPool", ROUTER: "DlmmRouter", EXECUTOR: "LaunchpadLiquidityExecutor"}
QUEUED_RULE = ("public method proofs allow arbitrary queued balances and totals at entry; "
               "executable reads use the nonnegative invocation snapshot")
SELECT = "input_is_base == 1 ? BaseAsset : QuoteAsset"
INPUTS = {"route_swap": SELECT,
          "route_exact_in_base": "BaseAsset", "route_exact_in_quote": "QuoteAsset"}
SUPPLY = """        ensures(forall(AssetDefinitionId coin:
            ledger::asset::total_supply(asset_definition: coin) ==
                old(ledger::asset::total_supply(asset_definition: coin))))
"""
SWAPS = ("swap_exact_in_base", "swap_exact_in_quote")
SEED = "seed_launchpad_liquidity"
BALANCE = "ledger::asset::balance(account: who, asset_definition: coin)"
DELTA = f"{BALANCE} - old({BALANCE})"


def row(account: str, asset: str, amount: str) -> str:
    return f"(who == {account} && coin == ({asset}) ? {amount} : 0)"


def swap_changes(delta: str) -> list[str]:
    # The nonnegative magnitudes are 0, the smaller leg, the difference
    # and the larger leg. Sort them, then exclude each open interval on
    # both sides of zero. Separate certificates keep proof search bounded.
    large = "(amount_in >= result ? amount_in : result)"
    small = "(amount_in >= result ? result : amount_in)"
    high = f"({large} - {small} >= {small} ? {large} - {small} : {small})"
    low = f"({large} - {high})"
    ends = ["0", low, high, large]
    gaps = list(zip(ends, ends[1:]))
    return [
        f"{delta} + {large} >= 0 && {delta} <= {large}",
        *(f"({delta} <= {a} || {delta} >= {b})" for a, b in gaps),
        *(f"({delta} + {a} >= 0 || {delta} + {b} <= 0)" for a, b in gaps),
    ]


def seed_changes(delta: str) -> list[str]:
    # Both deposits flow in the same direction. A row touched by both
    # moves by the sum, even if the pool has coincident asset definitions.
    legs = ("amount_in", "min_out", "amount_in + min_out")
    pos = " || ".join([f"{delta} <= 0", *(f"{delta} == {n}" for n in legs)])
    neg = " || ".join([f"{delta} >= 0", *(f"{delta} + ({n}) == 0" for n in legs)])
    return [f"({pos}) && ({neg})"]


def attach(source: str, name: str, claims: list[str]) -> str:
    at = source.index("    {", source.index(f"    kotoage fn {name}("))
    clauses = []
    for claim in claims:
        clauses.append("        ensures(\n            forall(AccountId who, AssetDefinitionId coin:\n"
                       f"                {claim}))\n")
    return source[:at] + "".join(clauses) + source[at:]


def annotated(source: str) -> str:
    for name in SWAPS:
        source = attach(source, name, swap_changes(DELTA))
    return attach(source, SEED, seed_changes(DELTA))


def check_program(original: str, extended: str) -> None:
    functions = {*SWAPS, SEED}
    before, _ = separate(permission_tokens(original), functions)
    after, _ = separate(permission_tokens(extended), functions)
    if before != after or extended != annotated(original):
        raise ValueError("pool proof changed the program or expected annotations")


def proof_source(snapshot: Snapshot) -> bytes:
    original = snapshot.sources[ROOT / POOL].decode()
    extended = annotated(original)
    check_program(original, extended)
    return extended.encode()


def insert(source: str, name: str, claims: str) -> str:
    at = source.index("    {", source.index(f"    kotoage fn {name}("))
    return source[:at] + claims + source[at:]


def bounded(delta: str, x: str, y: str) -> str:
    # The pool and its caller each move x and y. The next contract
    # cannot see their identifiers, so allow both contributions at a row.
    limit = f"({x} + {y} + {x} + {y})"
    return f"{delta} + {limit} >= 0 && {delta} <= {limit}"


def unfold(source: str, helper: str) -> str:
    # The ordinary proofs retain these helper summaries. For the linked
    # proofs use the actual ledger effects at every call to the helper.
    start = source.index("        ensures(", source.index(f"    fn {helper}("))
    return source[:start] + source[source.index("    {", start):]


def router_source(source: str) -> str:
    source = unfold(source, "route_swap_impl")
    for name, asset in INPUTS.items():
        output = "input_is_base == 1 ? QuoteAsset : BaseAsset" if asset == SELECT else (
            "QuoteAsset" if asset == "BaseAsset" else "BaseAsset")
        source = insert(source, name, "        ensures(result >= min_out)\n" + SUPPLY)
        trader, router = "context::authority()", "RouterContractAccount"
        residual = (f"{DELTA} + {row(trader, asset, 'amount_in')} - {row(router, asset, 'amount_in')}"
                    f" + {row(router, output, 'result')} - {row(trader, output, 'result')}")
        claims = swap_changes(residual) + [bounded(DELTA, "amount_in", "result")]
        source = attach(source, name, claims)
    return source


def executor_source(source: str) -> str:
    source = insert(unfold(source, "move_seed"), "seed_liquidity", SUPPLY)
    factory, executor = "SaleFactoryContractAccount", "ExecutorContractAccount"
    residual = DELTA
    for asset, amount in (("BaseAsset", "amount_in"), ("QuoteAsset", "min_out")):
        residual += f" + {row(factory, asset, amount)} - {row(executor, asset, amount)}"
    claims = seed_changes(residual) + [bounded(DELTA, "amount_in", "min_out")]
    return attach(source, "seed_liquidity", claims)


def artifact(source: Path) -> Path:
    return Path("artifacts/compiled") / source.parent.name / source.with_suffix(".to").name


def check_queued(report: dict) -> None:
    if report["assumptions"].count(QUEUED_RULE) != 1:
        raise ValueError("missing or duplicate queued ledger entry rule")


@dataclass(frozen=True)
class Inputs:
    """One immutable set of sources and artifacts for every node in both call chains."""

    snapshot: Snapshot
    sources: Mapping[Path, bytes]
    compiled: Mapping[Path, bytes]
    staged: tuple[Path, Images] | None = None

    @classmethod
    def read(cls, build_root: Path | None = None) -> Inputs:
        snapshot = Snapshot.read(ROOT)
        root, staged = ROOT, None
        if build_root is not None:
            from check_c10 import read_build

            root = build_root.resolve()
            staged = (root, read_build(snapshot, root))
        sources = {POOL: proof_source(snapshot),
                   ROUTER: router_source(snapshot.sources[ROOT / ROUTER].decode()).encode(),
                   EXECUTOR: executor_source(snapshot.sources[ROOT / EXECUTOR].decode()).encode()}
        compiled = {}
        for callee in CALLEES:
            binary = artifact(callee)
            for path in (binary, binary.with_suffix(".manifest.json")):
                if staged is not None and (root / path).resolve() != root / path:
                    raise ValueError(f"{path}: linked input outside the staged build")
                compiled[path] = (root / path).read_bytes()
        return cls(snapshot, MappingProxyType(sources), MappingProxyType(compiled), staged)

    def files(self) -> dict[Path, bytes]:
        return {**self.sources, **self.compiled}

    def check_bindings(self, report: dict, *dependencies: Path) -> None:
        """Require the complete ordered import chain, including the pool."""
        check_queued(report)
        calls = [s for s in report["assumptions"] if s.startswith("calls enter ")]
        for callee, call in zip(dependencies, calls, strict=True):
            name = CALLEES[callee]
            binary = artifact(callee)
            digest = source_hash(b"iroha:ivm:contract-artifact:v1\0" + self.compiled[binary])
            manifest = json.loads(self.compiled[binary.with_suffix(".manifest.json")])
            if manifest["seiyaku_name"] != name or not re.fullmatch(
                    rf"hash:{digest.upper()}#[A-F0-9]{{4}}", manifest["code_hash"]):
                raise ValueError(f"{callee}: compiled artifact and manifest disagree")
            expected = (f"calls enter `{name}` only as the artifact {digest} "
                        "that its proved source compiles to;")
            if not call.startswith(expected):
                raise ValueError(f"{callee}: proof used an unexpected artifact or dependency order")

    def verify_current(self) -> None:
        self.snapshot.verify_current(ROOT)
        root = ROOT
        if self.staged is not None:
            from check_c10 import read_build

            root, images = self.staged
            if read_build(self.snapshot, root) != images:
                raise ValueError("C10 artifacts changed during the linked proofs")
        for path, data in self.compiled.items():
            if ((self.staged is not None and (root / path).resolve() != root / path)
                    or data != (root / path).read_bytes()):
                raise ValueError(f"{path}: artifact changed during the linked proofs")
