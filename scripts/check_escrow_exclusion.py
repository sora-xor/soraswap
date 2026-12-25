#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Detect drift in Iroha's ordinary numeric asset checks for SCCP route escrows.

The pins cover selected Rust and Lean fragments. They assume faithful dispatch,
execution and projection of the route registry at each guard. Queueing alone
does not imply admission. This check does not prove Rust-to-Lean refinement.

They also cover which asset each native route locks and releases. SoraSwap's
bridge proofs take that asset from the model and reject a route that does not
pay the registry's XOR.
"""
import argparse
from hashlib import sha256
from pathlib import Path

from check_exact_pips import functions, single
from check_native_quantities import definitions

REVIEWED = {
    "registry": "ff22299bdc375ab423d248a3b45d711082fef4e1a8651cdfac352e6a2db8f663",
    "host": "6e137708d52d9a4985f4e0df9ff62ec387e491cfdbe8e787623da89b3e78cc80",
    "scope": "13e2fb1885818b63baba8f4a32a34bc8abf82d42e4ea527898f61266b1c22751",
    "transfer": "5121c65da62c41fb533c15fefffcef2106ea178d294933e505dc4b4c1054ff00",
    "controls": "d17cfd9fad222d3d914964e3e35198680ae3906d31a7108341544f4e1b1bc765",
    "policy": "0d64f2e78b678cfac262e18ea38a55807c5b35e1b7d358e76f1b148e1f237560",
    "supply": "7c2534d0f5dfbe1d81980414c943fa580025becf6f014dbcc3858db6c4bbb7fe",
    "model": "f5cb0a21109065cee1228a8548aac2393ce3449fb91c57978f237f2da0d87cf8",
    "route asset": "e8f779eb9c9dea6c822321f81895e98af648c7d98af77133a57f3a877be3386a",
}


def sources(iroha: Path) -> dict[str, str]:
    core = iroha / "crates/iroha_core/src"
    isi = core / "smartcontracts/isi"
    lean = iroha / "formal/lean/Iroha/Isi/Asset"
    sccp = iroha / "formal/lean/Iroha/Isi/Governance"
    return {
        "store": (isi / "sccp/store.rs").read_text(),
        "escrow": (isi / "sccp/escrow.rs").read_text(),
        "asset": (isi / "asset.rs").read_text(),
        "state": (core / "state.rs").read_text(),
        "id": (iroha / "crates/iroha_data_model/src/asset/id.rs").read_text(),
        "control": (iroha / "crates/iroha_data_model/src/asset/transfer_control.rs").read_text(),
        "host": (core / "smartcontracts/ivm/host.rs").read_text(),
        **{name: (lean / f"{name}.lean").read_text() for name in (
            "Routing", "NumericGuards", "NumericPrepare", "NumericTransfer", "NumericMint", "NumericBurn"
        )},
        "route": (iroha / "crates/iroha_data_model/src/sccp/escrow.rs").read_text(),
        **{name: (sccp / f"{name}.lean").read_text() for name in ("SccpState", "SccpSettle", "SccpSettleSpec")},
    }


def reviewed(s: dict[str, str]) -> dict[str, str]:
    asset = s["asset"]
    movement = single(asset, r"^    impl PreparedNumericAssetMovement \{.*?^    \}$")
    plan = single(asset, r"^    impl PreparedNumericTransferPlan \{.*?^    \}$")
    asset_id = single(s["id"], r"^impl AssetId \{.*?^\}$")
    return {
        # Membership includes every registered route, even a paused one.
        "registry": "\n".join([
            single(s["store"], r"^storage_map! \{\n    /// [^\n]+\n    routes => .*?^\}$"),
            single(s["store"], r"^macro_rules! storage_map \{.*?^\}$"),
            *functions(s["escrow"], "is_escrow"),
            *functions(asset, "is_sccp_escrow_account ensure_not_sccp_escrow_source "
                       "ensure_not_sccp_escrow_destination", methods=True),
        ]),
        "host": "\n".join(
            single(s["host"], rf"^                ivm::syscalls::SYSCALL_{call} => \{{.*?^                \}}$")
            for call in ("TRANSFER_ASSET_SCOPED", "MINT_ASSET", "BURN_ASSET")
        ),
        "scope": "\n".join([
            *functions(asset_id, "new of with_scope", methods=True),
            *functions(s["state"], "resolve_asset_id_for_scope_hint resolve_asset_id_for_current_scope",
                       methods=True),
            *functions(asset, "resolve_numeric_asset_transfer_scope", methods=True),
        ]),
        "transfer": "\n".join([
            single(asset, r"^    impl Execute for Transfer<Asset, Quantity, Account> \{.*?^    \}$"),
            *functions(asset, "execute_user_numeric_asset_transfer execute_numeric_asset_movement",
                       methods=True),
            single(asset, r"^        fn transaction_user\(.*?^        \}$"),
            single(movement, r"^        fn prepare\(.*?^        \}$"),
            single(movement, r"^        fn prepare_with_scope\(.*?^        \}$"),
            single(plan, r"^        fn prepare\(.*?^        \}$"),
            *functions(asset, "ensure_numeric_asset_transfer_policies_with_scope", methods=True),
        ]),
        # An account without stored controls skips the cap check, never the policies above.
        "controls": "\n".join([
            *functions(asset, "load_asset_transfer_control_store_with_world load_asset_transfer_control_store "
                       "active_control_record prepare_outbound_asset_transfer_control_update", methods=True),
            single(s["control"], r"^impl AssetTransferControlStoreV1 \{.*?^\}$"),
        ]),
        # Cover early returns, protocol custody prechecks and direction-specific exemptions.
        "policy": "\n".join([
            single(asset, r"^    #\[derive\([^\n]+\)\]\n"
                          r"    pub\(super\) enum NumericAssetTransferSourcePolicy \{.*?^    \}$"),
            single(asset, r"^        const fn uses_protocol_custody_precheck\(.*?^        \}$"),
            *functions(asset, "ensure_resolved_numeric_asset_transfer_policies", methods=True),
        ]),
        "supply": "\n".join(
            single(asset, rf"^    impl Execute for {kind}<Quantity, Asset> \{{.*?^    \}}$")
            for kind in ("Mint", "Burn")
        ),
        "model": "\n".join([
            definitions(s["Routing"], "resolve transferKeys"),
            definitions(s["NumericGuards"], "Custody"),
            definitions(s["NumericPrepare"], "checkMovement prepare"),
            definitions(s["NumericTransfer"], "Transfer.exec"),
            definitions(s["NumericMint"], "mintPre Mint.exec"),
            definitions(s["NumericBurn"], "ordinaryBurnPre Burn.exec"),
        ]),
        # The network alone fixes the asset. Most routes pay XOR and one pays KUSD.
        "route asset": "\n".join([
            *(single(s["route"], rf"^pub const {name}: &str = [^\n]+;$") for name in (
                "SCCP_TAIRA_XOR_ASSET_DEFINITION_ID_V1", "SCCP_TAIRA_KUSD_ASSET_DEFINITION_ID_V1")),
            *functions(s["route"], "sccp_route_asset_definition_id sccp_taira_xor_asset_definition_id "
                       "sccp_taira_kusd_asset_definition_id"),
            single(s["escrow"], r"^pub\(super\) fn route_asset\(.*?^\}$"),
            *functions(s["escrow"], "escrow_asset lock release"),
            single(s["SccpState"], r"^  asset : [^\n]+$"),
            definitions(s["SccpState"], "escrowKey"),
            single(s["SccpSettle"], r"^def payAll .*?(?=\n\n)"),
            single(s["SccpSettleSpec"], r"^def PaidAll .*?(?=\n\n)"),
        ]),
    }


def check(s: dict[str, str]) -> None:
    fragments = reviewed(s)
    if fragments.keys() != REVIEWED.keys():
        raise ValueError("review the set of SCCP exclusion fragments")
    for name, body in fragments.items():
        if sha256(body.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review SCCP escrow exclusion changes in {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    args = parser.parse_args()
    try:
        check(sources(args.iroha))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print("SCCP escrow exclusion source pins passed for ordinary transfer, mint and burn, "
          "and for the asset of each native route")


if __name__ == "__main__":
    main()
