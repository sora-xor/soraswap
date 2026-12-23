#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the six DLMM request selectors against the reviewed swap projections.

Token and declaration comparisons only. Deployment identity, snapshot contents,
nested caller propagation, numeric execution and host admission are external.
The Lean review also requires separate accounts and ignores non-swap approvals.
"""
from __future__ import annotations

from hashlib import sha256

import asset_abi
import check_swap_arithmetic as arithmetic
import check_swap_router as router
from check_asset_access import declarations
from check_exact_pips import single
from check_native_quantities import definitions, statements
from verify_contract_proofs import ROOT, permission_tokens as tokens

FORMAL = ROOT / "formal/SoraSwap"
FILES = {
    "pool": arithmetic.POOL, "router": router.ROUTER,
    "arithmetic": arithmetic.MODEL, "fees": arithmetic.FEE_MODEL,
    "execution": arithmetic.EXECUTION_MODEL, "flows": router.MODEL,
    "indexed": FORMAL / "IndexedSwap.lean", "model": FORMAL / "SwapIntent.lean",
    "signatures": asset_abi.OUTPUT,
}

PAIR = "quantity amount_in, quantity min_out,"
# One table for the public ABI and the Lean selector names.
SELECTORS = (
    ("pool", "pool", "swap_exact_in", "AssetDefinitionId input_asset, " + PAIR),
    ("pool", "poolBase", "swap_exact_in_base", PAIR),
    ("pool", "poolQuote", "swap_exact_in_quote", PAIR),
    ("router", "router", "route_swap", "quantity amount_in, int input_is_base, quantity min_out,"),
    ("router", "routerBase", "route_exact_in_base", PAIR),
    ("router", "routerQuote", "route_exact_in_quote", PAIR),
)


def sources() -> dict[str, str]:
    return {key: path.read_text() for key, path in FILES.items()}


def once(words: list[str], fragment: str) -> int:
    expected = tokens(fragment)
    hits = [i for i, t in enumerate(words)
            if t == expected[0] and words[i:i + len(expected)] == expected]
    if len(hits) != 1:
        raise ValueError(f"review DLMM swap binding: {fragment}")
    return hits[0]


def assignments(words: list[str], field: str) -> int:
    return sum(words[i+1] == "=" or (words[i+1] in "+-*/%" and words[i+2] == "=")
               for i, t in enumerate(words[:-2]) if t == field)


def bindings(words: list[str], name: str) -> None:
    """Fix the stored asset pair, vault or external target used by the legs."""
    table = declarations(words)
    if "hajimari" not in table:
        raise ValueError(f"missing DLMM {name} constructor")
    init = table["hajimari"][2]
    fields = {"BaseAsset": ("AssetDefinitionId", "base_asset"),
              "QuoteAsset": ("AssetDefinitionId", "quote_asset")}
    if name == "pool":
        fields["VaultAccount"] = ("AccountId", "vault_account")
        once(words, "hajimari(AssetDefinitionId base_asset, AssetDefinitionId quote_asset, "
                    "AccountId vault_account, AccountId launchpad_executor,")
    else:
        fields["RouterContractAccount"] = ("AccountId", "context::seiyaku_subject()")
        fields["PoolContract"] = ("bytes", "pool_contract")
        once(words, "hajimari(AssetDefinitionId base_asset, AssetDefinitionId quote_asset, "
                    "int default_fee_pips, bytes pool_contract, AccountId guardian,)")
    guard = tokens(f"require(base_asset != quote_asset, Dlmm{name.title()}Error::IdenticalAssets);")
    if init[:len(guard)] != guard:
        raise ValueError(f"review distinct assets in {name}")
    for field, (kind, value) in fields.items():
        once(words, f"state {kind} {field};")
        before = init[:once(init, f"{field} = {value};")]
        if before.count("{") != before.count("}") or "return" in before or before[-1] not in {";", "}"}:
            raise ValueError(f"conditional initialization of {field}")
        if assignments(words, field) != 1 or assignments(init, value):
            raise ValueError(f"reassignment in binding of {field}")
    if name == "pool":
        # The arithmetic projector permits coordinated edits to the selected
        # ticks and source. Here we also need the specific Venue.asset sides.
        if "swap_direction" not in table:
            raise ValueError("missing DLMM swap_direction")
        once(table["swap_direction"][2],
             "let input_asset = base_input == 1 ? BaseAsset : QuoteAsset; "
             "let output_asset = base_input == 1 ? QuoteAsset : BaseAsset;")


def check_contracts(s: dict[str, str]) -> None:
    words = {k: tokens(s[k]) for k in ("pool", "router")}
    for contract, data in words.items():
        bindings(data, contract)
    for contract, _, method, args in SELECTORS:
        once(words[contract], f"kotoage fn {method}({args}) authorize(AssetOps) -> quantity ensures")
        root = f"dlmm.dlmm_{contract}.{method}"
        row = asset_abi.render({root: asset_abi._parameters(root, tokens(args))})
        entry = row.split("def all : List Signature := [\n")[1].split("\n]")[0]
        if s["signatures"].count(entry) != 1 or s["signatures"].count(f'"{root}"') != 1:
            raise ValueError(f"review generated signature for {root}")

    once(words["pool"], "fn swap_exact_in_impl(AccountId trader, AccountId recipient, "
         "AssetDefinitionId input_asset, quantity amount_in, quantity min_out, int require_full_fill,) "
         "-> quantity {")
    once(words["pool"], "fn move_asset_if_needed(AccountId source, AccountId destination, "
         "AssetDefinitionId asset, quantity amount,) {")

    # The arithmetic projection checks both exact-in dispatch paths through
    # swap_direction, the actual amount used, and the two ordered vault moves.
    # The router projection checks both outer transfers around each typed
    # DlmmPool::at(PoolContract) call and the corresponding four-leg route.
    try:
        arithmetic.check(s["pool"], s["arithmetic"], s["fees"], s["execution"])
        router.check(s["router"], s["flows"])
    except KeyError as err:
        raise ValueError(f"missing swap helper {err}") from err


def reviewed(s: dict[str, str]) -> dict[str, str]:
    model = s["model"]
    return {
        "intent": "\n".join((
            single(model, r"^inductive Route\n(?: [^\n]+\n)+"),
            definitions(model, "routes route Route.via Route.full Venue Venue.base Venue.input "
                        "Venue.output direction Quote separate price instructions review Priced Settlement"),
            single(model, r"^theorem named [^\n]+ := by"),
            statements(model, "coverage Venue.different checked priced Priced.fills Priced.settled committed"),
        )),
        "execution": "\n".join((
            definitions(s["execution"], "Pool Pool.start difference impact Pool.allowed scan keys execute"),
            definitions(s["indexed"], "transfers"),
        )),
    }


REVIEWED = {
    "intent": "3ad4a5aa96332a134d78ef046cb4becb37cae8029d4452ada405271b5a0fe527",
    "execution": "3d7fd6e9be3d5fcb723a36c3aefcc90e8200e5edbf372eba920e40bba53f52b4",
}


def check(s: dict[str, str]) -> None:
    check_contracts(s)
    expected = ["def Route.name : Route → String"]
    for contract, tag, method, _ in SELECTORS:
        expected.append(f'  | .{tag} => "dlmm.dlmm_{contract}.{method}"')
    if definitions(s["model"], "Route.name") != "\n".join(expected):
        raise ValueError("review SwapIntent.Route.name against public DLMM methods")
    for key, body in reviewed(s).items():
        if sha256(body.encode()).hexdigest() != REVIEWED[key]:
            raise ValueError(f"review DLMM swap {key} declarations")


if __name__ == "__main__":
    check(sources())
    print("Six DLMM swap ABIs, fill selectors, vault and router legs match reviewed Lean projections")
