#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind PublisherToken to the publisher and Iroha's config-set file route."""

from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]

# Review these slices together. A digest marks reviewed text, not a proof
# of source-language semantics. Do not refresh it just to pass the gate.
REVIEWED = {
    "production": "2107b4092636c956c0f2fdb9c92cc68726b2e78a657a3ebf4697928b284531ca",
    "startup": "981ee15b7076b066064e54a408e9374ec433c452a8645523011d764ce30e9986",
    "publisher": "11ce90448e3ce2c5f79d1a7e76ebe502ba7c96ebbcca5f91be95a75e0fee50f4",
    "staging": "9bc8f0c079e0628e907ae8f02866dca381050d3ce35d05f560fbda507193c9e8",
    "argv": "783ab769151f35968c7bc035e37ea48488db5bfaeef73084f62a1e9086c913a6",
    "options": "ad595565e536eaf76c9aa52235b16197d82fbeca10fc267029a12eda39bbfe79",
    "config-set": "bb859ed8030a56afd15fe16bbe54c831819a9ababebdddc4444b11c66b92d1aa",
    "post": "3ca487811f2ebe1d40646cb62488f4bd221ecef00556669d0f181d4d6953a960",
    "model": "d98fb9db43d9967ea06930599813d8e34ea73d60c5ca58b8bd007cf7e3c98d55",
}


def sources(iroha: Path) -> tuple[str, ...]:
    return (
        (ROOT / "scripts/publish_trader_api_bundle.sh").read_text(),
        (ROOT / "scripts/common.sh").read_text(),
        (iroha / "crates/iroha_cli/src/soracloud.rs").read_text(),
        (ROOT / "formal/SoraSwap/PublisherToken.lean").read_text(),
        (ROOT / "scripts/publish_production_trader_api_bundle.sh").read_text(),
    )


def span(source: str, start: str, end: str) -> str:
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError(f"review token projection boundaries starting at {start!r}")
    first, last = source.index(start), source.index(end)
    if first >= last:
        raise ValueError("token projection boundary order changed")
    return source[first:last]


def sections(publisher: str, common: str, cli: str, model: str, production: str) -> dict[str, str]:
    # Check the first commands before even a command substitution can inherit
    # the input. Track other references, including those outside this block.
    before = publisher.partition('\nsource "')[0]
    uses = "\n".join(line for line in publisher.splitlines() if re.search(
        r'api_token_|SORASWAP_TORII_API_TOKEN|--api-token|config_set_\w+_raw|xtrace|allexport', line
    ))
    if "api_token_value" in common or "SORASWAP_TORII_API_TOKEN" in common:
        raise ValueError("review inherited token handling in common.sh")
    return {
        "production": production,
        "startup": before + "\n" + uses,
        "publisher": (
            span(publisher, '\ncleanup_trader_api_report_tmp_dir() {', '\ncontracts_snapshot_json=')
            + span(publisher, "config_set_json='null'", '\ncid_probe_body_path=')
        ),
        "staging": span(common, '\nsoraswap_secure_temp_file() {', '\nsoraswap_secure_unlink_owned_files() {'),
        "argv": span(common, '\niroha_cli() {', '\n# Return the data channel on success'),
        "options": span(cli, 'macro_rules! define_live_mutation_args {', 'macro_rules! post_live_mutation {'),
        "config-set": span(cli, '    pub struct ConfigSetArgs {', '    pub struct ConfigDeleteArgs {'),
        "post": span(cli, '\nfn request_torii_soracloud_mutation_draft<T>(', '\nfn merge_submission_metadata('),
        "model": span(model, 'structure Public where', '\nend Projection'),
    }


def check(*inputs: str) -> None:
    for key, text in sections(*inputs).items():
        if sha256(text.encode()).hexdigest() != REVIEWED.get(key):
            raise ValueError(f"review {key} against PublisherToken.lean")


if __name__ == "__main__":
    check(*sources(Path(sys.argv[1])))
    print("Publisher and SoraCloud config-set token file route match the reviewed projection")
