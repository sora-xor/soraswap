#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Negative controls for recipient and amount claims, using isolated contract copies."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

from verify_contract_proofs import ROOT, Snapshot, check_subject


# Alter a caller's payment or duplicate it after a local check. The transfer
# primitive and its specification remain intact in each modified copy.
CASES = (
    ("n3x.n3x_hub", "claim_fees", "return total_claimed;",
     "if usdt_amount > 0 { ledger::asset::transfer(source: VaultAccount, destination: recipient, "
     "asset_definition: UsdtAsset, amount: usdt_amount,); }\n        return total_claimed;"),
    ("vaults.manager", "claim_redeem", "RequestStatus[request_id] = 2;",
     "ledger::asset::transfer(source: custody_account, destination: context::authority(), "
     "asset_definition: underlying_asset, amount: shares,);\n        RequestStatus[request_id] = 2;"),
    ("rwa.market", "settle_redemption", "RedemptionStatus[redemption_id] = 2;",
     "ledger::asset::transfer(source: context::authority(), destination: owner, "
     "asset_definition: nav_asset, amount: payout,);\n        RedemptionStatus[redemption_id] = 2;"),
    ("escrow.conditional_escrow", "open_escrow", "destination: EscrowContractId,", "destination: taker,"),
    ("dlmm_hooks.hook_manager", "schedule_twamm", "amount: total_in,", "amount: slice_in,"),
    ("batch_amm.epoch_auction", "submit_order", "asset: asset,\n            amount: amount,",
     "asset: AuctionBaseAsset,\n            amount: amount,"),
    ("cover.policy_manager", "register_policy", "amount: premium_paid);", "amount: payout_amount);"),
    ("options.factory", "withdraw_surplus", "destination: recipient, amount: amount);",
     "destination: context::authority(), amount: amount);"),
    ("launchpad.sale_factory", "contribute_recorded", "amount: payment_amount,", "amount: sale_amount,"),
    ("farms.farm", "claim", "amount: reward,", "amount: reward + reward,"),
    ("operators.registry", "bond", "asset: bond_asset,\n                    amount: amount,",
     "asset: bond_asset,\n                    amount: amount + amount,"),
    ("intents.settlement_router", "fill_intent", "destination: RouterFeeAccount,", "destination: solver,"),
    ("intents.settlement_router", "fill_intent", "amount: solver_input,", "amount: amount_in,"),
    ("margin.portfolio_margin", "liquidate_account", "amount: seized,", "amount: seized + seized,"),
    ("bridge.sccp_bridge", "lock_to_remote", "destination: vault,", "destination: TreasuryAccount,"),
    ("bridge.sccp_bridge", "finalize_inbound", "destination: recipient,", "destination: TreasuryAccount,"),
    ("launchpad.sale_factory", "create_token_sale",
     "amount: initial_supply - claim_inventory - seed_inventory,", "amount: initial_supply - seed_inventory,"),
    ("cover.policy_manager", "pay_claim",
     "destination: CoverPolicyOwner.get(policy_id).expect(PolicyManagerError::PolicyMissing),",
     "destination: context::authority(),"),
    ("cover.policy_manager", "pay_claim", "amount: payout,", "amount: payout + payout,"),
    ("escrow.conditional_escrow", "accept_impl", "destination: taker,",
     "destination: context::authority(),"),
    ("batch_amm.epoch_auction", "settle_order", "amount: base_out,", "amount: quote_refund,"),
    ("referral.registry", "claim",
     "destination: claimant,\n            asset: RewardAsset,\n            amount: amount,",
     "destination: claimant,\n            asset: RewardAsset,\n            amount: amount + amount,"),
)


# These two cases can take much longer to exhaust proof search.
# The extra deposit only applies when collateral and token coincide.
N3X_OVERLAP = (
    "n3x.n3x_hub", "deposit_and_mint", "return minted;",
    "if usdt_in > 0 && N3xAsset == UsdtAsset { ledger::asset::transfer(source: user, "
    "destination: VaultAccount, asset_definition: UsdtAsset, amount: usdt_in,); }\n        return minted;",
)

MARGIN_RECIPIENT = (
    "perps.perps_engine", "modify_position",
    "recipient: context::authority(),\n                amount: released_margin,",
    "recipient: PerpsOwner,\n                amount: released_margin,",
)


def check(koto: Path, *, include_perps: bool = False, include_n3x_overlap: bool = False) -> int:
    snapshot = Snapshot.read(ROOT)
    policy = tomllib.loads(snapshot.policy.decode())
    project = tomllib.loads(snapshot.manifest.decode())
    paths = {entry["name"]: Path(entry["source"]) for entry in project["contracts"]}
    discriminant = str(project["profiles"]["local"]["chain_discriminant"])
    cases = (*CASES, MARGIN_RECIPIENT) if include_perps else CASES
    if include_n3x_overlap:
        cases = (*cases, N3X_OVERLAP)
    for contract, caller, before, after in cases:
        path = paths[contract]
        source = snapshot.sources[ROOT / path].decode()
        if source.count(before) != 1:
            raise ValueError(f"review negative control for {contract}.{caller}")
        changed = source.replace(before, after).encode()
        with tempfile.TemporaryDirectory(prefix="asset-mutation-") as directory:
            root = Path(directory)
            (root / path).parent.mkdir(parents=True)
            (root / path).write_bytes(changed)
            imports = {
                "launchpad.sale_factory": "launchpad/liquidity_executor.to",
                "dlmm_hooks.hook_manager": "dlmm/dlmm_router.to",
            }
            if contract in imports:
                imported = Path("artifacts/compiled") / imports[contract]
                (root / imported).parent.mkdir(parents=True)
                (root / imported).write_bytes((ROOT / imported).read_bytes())
            output = root / "report.json"
            result = subprocess.run(
                [koto.resolve(), "verify", path, "--source-root", root, "--report", output,
                 "--chain-discriminant", discriminant], cwd=root, capture_output=True,
            )
            if result.returncode != 8 or not output.is_file():
                raise ValueError(f"{contract}.{caller} did not give a verification rejection")
            report = json.loads(output.read_bytes())
            check_subject(report, path, policy[contract], changed)
            failures = [(unit["name"], claim) for unit in report["units"]
                        for claim in unit["obligations"] if claim["status"] != "proved"]
            if not any(fn == caller and c["kind"] == "ensures"
                       and c["status"] in {"unknown", "refuted"}
                       and "ledger::asset::balance" in c["title"] for fn, c in failures):
                raise ValueError(f"{contract}.{caller} did not reject the altered payment")
            if (contract, caller) == N3X_OVERLAP[:2]:
                vault = "ledger::asset::balance(account: VaultAccount, asset_definition: N3xAsset)"
                if not any(fn == caller and c["kind"] == "ensures"
                           and c["status"] in {"unknown", "refuted"}
                           and c["title"].startswith(vault) for fn, c in failures):
                    raise ValueError("expected the overlapping N3X vault credit to fail")
            if contract == "perps.perps_engine":
                expected = sum(policy[contract]["units"].values())
                if (len(failures) != 1 or report["totals"]["proved"] != expected - 1
                        or "balance(account: context::authority()" not in failures[0][1]["title"]):
                    raise ValueError("expected only the position owner's balance claim to fail")
    snapshot.verify_current(ROOT)
    return len(cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    parser.add_argument("--include-perps", action="store_true",
                        help="also redirect a margin withdrawal (slow)")
    parser.add_argument("--include-n3x-overlap", action="store_true",
                        help="also duplicate an overlapping N3X deposit (slow)")
    args = parser.parse_args()
    count = check(args.koto, include_perps=args.include_perps, include_n3x_overlap=args.include_n3x_overlap)
    print(f"Rejected {count} changed payments at caller balance postconditions.")
