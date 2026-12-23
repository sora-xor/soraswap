#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the supply test in front of n3x and vault deposits to IssuedSupply.

The hub and the vaults redeem their token from any holder. Each deposit must
compare the token's ledger supply with the contract's own count before any
transfer or mint. Assume the asset definition query returns the ledger supply.
"""
from __future__ import annotations

import re

import check_n3x_execution as hub
import check_vault_execution as vault
from check_asset_access import declarations
from verify_contract_proofs import permission_tokens as tokens

MODEL = hub.MODEL.with_name("IssuedSupply.lean")

HELPER = """let definition = ledger::query::asset_definition({asset}).expect({error});
    require(definition.total_quantity <= issued, {refusal});"""

PROJECTION = """namespace Projection


def exclusive (l : Ledger.State n) (token : Ledger.Asset) (issued : Nat) : Bool :=
  decide (l.supply token ≤ issued)

def hub (c : N3xExecution.Projection.Config n) (ctx : N3xExecution.Projection.Context n)
    (s : N3xExecution.Projection.Book) (l : Ledger.State n) :
    N3xExecution.Projection.Input n → Option (N3xExecution.Projection.Plan n × Ledger.State n)
  | .deposit x y z => if exclusive l c.hub.token s.basket.total then
      N3xExecution.Projection.execute c ctx s l (.deposit x y z) else none
  | k => N3xExecution.Projection.execute c ctx s l k

def vault {k : Nat} (c : Vault.Config n) (auth : Ledger.Admit n) (s : Vault.State n k) (a : Fin n) :
    VaultExecution.Call k → Option (Vault.Event n k × Vault.State n k)
  | .deposit q => if exclusive s.ledger c.share s.shares then
      VaultExecution.Projection.execute c auth s a (.deposit q) else none
  | call => VaultExecution.Projection.execute c auth s a call

end Projection"""


def calls(source: str, helper: str, asset: str, error: str, refusal: str, sites: dict[str, str]) -> None:
    """The helper has this body and is called only at the listed sites, before any ledger call."""
    table = declarations(tokens(source))
    if helper not in table or table[helper][0] != "private" or table[helper][2] != tokens(
            HELPER.format(asset=asset, error=error, refusal=refusal)):
        raise ValueError(f"review supply test {helper}")
    for name, (_, _, body) in table.items():
        if body.count(helper) != int(name in sites):
            raise ValueError(f"unexpected supply test in {name}")
    for name, arguments in sites.items():
        body, call = table[name][2], tokens(f"{helper}({arguments});")
        at = body.index(helper)
        if body[at:at+len(call)] != call:
            raise ValueError(f"review the supply compared in {name}")
        if body[:at].count("{") != body[:at].count("}") or "return" in body[:at]:
            raise ValueError(f"conditional supply test in {name}")
        if any(body[i:i+3] == ["ledger", "::", "asset"] for i in range(at)):
            raise ValueError(f"payment before the supply test in {name}")


def check(n3x: str, manager: str, model: str) -> None:
    calls(n3x, "assert_supply_issued_by_hub", "n3x_asset", "N3xHubError::AssetDefinitionMissing",
          "N3xHubError::UnbackedSupply",
          {"hajimari": "n3x_asset, 0", "deposit_and_mint": "N3xAsset, TotalN3x"})
    calls(manager, "assert_shares_issued_by_vault", "share_asset", "VaultError::IncompleteVaultConfiguration",
          "VaultError::UnbackedShareSupply",
          {"deposit": "share_asset, VaultTotalShares.get(key: vault_id).unwrap_or(default: 0)"})
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if code.count("namespace Projection") != 1 or "\n" + PROJECTION + "\n" not in code:
        raise ValueError("review the deposit supply test in IssuedSupply.lean")


if __name__ == "__main__":
    check(hub.CONTRACT.read_text(), vault.CONTRACT.read_text(), MODEL.read_text())
    print("N3x and vault deposits refuse tokens issued outside their contract, as in IssuedSupply")
