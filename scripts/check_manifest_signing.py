#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the reviewed publisher, SoraFS manifest submit and fee-signing source."""

import argparse
from hashlib import sha256
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]

# Review each changed slice against the proofs. These hashes detect source
# drift. They do not authenticate the installed executable or the live files.
REVIEWED = {
    "publisher": "ac0e505ae202a0ee89a504a0656d2f2413f179a63d205a3fc660b83639e30da1",
    "helpers": "7f80fe119b9753468b4ffba7668ed1b7cb7a277340cea30fc79365e08d0af49f",
    "identity": "8fdb3737dfd1ea7ab699d10de48a40cc68139c9ad4cb6bca161d969742290c47",
    "file": "f7e320af2aed0af38073e1b92b0aab5c24e926967b8e69722d620bd6976bc7a5",
    "dispatch": "eae96fd22b3e31b474fec901b221d1f62211177b555e7109a80ff75a0f3f6a6d",
    "submit": "e6de18f048aed7e66bfa7cef2174692064264524c4d50501024ebcdbef4950c9",
    "load-key": "29a8ef6a050baa5169d325c6f3d3b22b620b0c5b3d7f723b5e3327046e8e0752",
    "draft": "e904369ebfc0e7a9509705354388787a132b70c1c4db43048c39d36a97004859",
    "register": "36b4c4cc3872b0e5645782a9fcd00bc875df22e2fe7d106961486f640339a77e",
    "fee-request": "f630acae3f389f311b0248a5840c8886021578ee745e2c4c98531ef3b54f6619",
    "fee-shape": "df00f411e028210fd8cec1f64c4b40856d9aaa54729c92bba0f66cccc368e131",
    "fee-check": "96a16bb7a8e648a1100bcdd7de283669f0c03b956c42aecc1c162f4e598b92fa",
    "construct": "99ff3032a0ab767e6aae6a5d7db505e53b71432e2c51feab4a9c19aa9d53af75",
    "sign": "ffa1d9c98c5e06e5ad5c79205557a0f990319d366884f24f5cb366ac77e419c3",
}


def sources(iroha: Path) -> dict[str, str]:
    scripts = ROOT / "scripts"
    crates = iroha / "crates"
    binary = crates / "sorafs_orchestrator/src/bin"
    model = crates / "iroha_data_model/src"
    paths = {
        "publisher": scripts / "publish_trader_api_bundle.sh",
        "common": scripts / "common.sh",
        "client": scripts / "secure_client_config.py",
        "cli": binary / "sorafs_cli.rs",
        "publication": binary / "sorafs_cli/deploy_publication.rs",
        "quote": crates / "iroha_torii_shared/src/lib.rs",
        "signed": model / "transaction/signed.rs",
        "builder": model / "transaction/signed/builder_construction.rs",
        "binding": model / "account/signer_binding.rs",
        "witness": model / "account/witness.rs",
    }
    return {name: path.read_text() for name, path in paths.items()}


def start(text: str, anchor: str) -> int:
    marker = "\n" + anchor
    if text.count(marker) != 1:
        raise ValueError(f"review manifest signing boundary {anchor!r}")
    return text.index(marker) + 1


def span(text: str, first: str, stop: str) -> str:
    left, right = start(text, first), start(text, stop)
    if right <= left:
        raise ValueError(f"review order of {first!r} and {stop!r}")
    return text[left:right]


def item(text: str, anchor: str) -> str:
    """For reviewed Rust items with their final brace at declaration indent."""
    left = start(text, anchor)
    end = "\n" + anchor[:len(anchor) - len(anchor.lstrip())] + "}\n"
    return text[left:text.index(end, left) + len(end)]


def sections(src: dict[str, str]) -> dict[str, str]:
    publisher, common, client = src["publisher"], src["common"], src["client"]
    cli, publication, signed = src["cli"], src["publication"], src["signed"]
    witness = item(src["witness"], "impl<'a> AuthorityWitnessRef<'a> {")
    return {
        # Keep the entire submit region in order, including the exit trap,
        # checked command, wait loop, and response and summary assertions.
        "publisher": publisher[:start(publisher, 'content_cid="$(content_cid_from_hex')],
        "helpers": (
            span(common, "soraswap_secure_client_config_tool() {", "soraswap_release_curl_output() {")
            + span(common, "soraswap_redact_runtime_paths_text() {", "soraswap_print_preflight_report_reasons() {")
        ),
        "identity": (
            span(common, "client_config_or_default() {", "public_mutation_gate_var_for_env() {")
            + span(common, "network_id_from_config() {", "deploy_report_latest_path_for_env() {")
            + span(common, "authority_from_config() {", "soraswap_prepare_local_treasury() {")
        ),
        # The detailed file and echo policy guards run separately.
        "file": (
            span(client, "def create_owned_file(", "def create_owned_directory(")
            + client[start(client, "def build_parser("):]
        ),
        "dispatch": (
            cli[:start(cli, "const SORAFS_CLI_VERSION:")]
            + span(cli, "const REPUTATION_HEADER_ACCOUNT:", "fn main()")
            + item(cli, "fn main()") + item(cli, "fn run()")
        ),
        "submit": item(cli, "fn manifest_submit(") + item(cli, "struct ManifestSubmitRequest<"),
        "load-key": span(cli, "fn parse_private_key_inline(", "fn alias_inputs_from_flags("),
        "draft": item(cli, "fn alias_inputs_from_flags(") + item(cli, "fn build_pin_register_transaction("),
        "register": span(cli, "fn submit_pin_register(", "fn discover_publish_peers("),
        "fee-request": (
            publication[:start(publication, "pub(super) const PUBLICATION_TIMEOUT:")]
            + span(publication, "pub(super) fn endpoint(", "fn post(")
            + item(publication, "fn read_response(")
            + span(cli, "fn reputation_request_timestamp_ms_at(", "fn reputation_request_headers_with_rng_at<")
        ),
        "fee-shape": (
            span(signed, '    #[norito_schema(name = "iroha_data_model::transaction::signed::model::FeeChargeKind")]',
                 "    pub enum FeePaymentIntent {")
            + item(signed, "    pub enum FeePaymentIntent {")
            + item(signed, "impl FeeChargeLimit {")
            + item(src["quote"], "pub struct FeeQuoteComponent {")
            + item(src["quote"], "pub enum FeeQuoteDecision {")
            + item(src["quote"], "pub struct FeeQuoteResponse {")
        ),
        "fee-check": item(src["quote"], "impl FeeQuoteResponse {") + item(signed, "impl FeePaymentIntent {"),
        "construct": (
            span(signed, "    fn new_with_time(", "    pub fn new_genesis(")
            + item(signed, "    pub fn with_instructions<")
            + item(signed, "    pub fn with_metadata(")
            + item(signed, "        pub(super) fn validate_payload_state(")
            + item(signed, "    pub fn validate_fee_payment_intent(")
            + item(src["builder"], "    fn validate_payload(")
            + item(src["builder"], "    pub fn from_payload(")
        ),
        "sign": (
            item(signed, "    pub fn try_sign(\n        self,")
            + item(signed, "    fn sign_single(")
            + item(signed, "fn single_key_witness(")
            + item(src["binding"], "    pub fn bind_signer_key<")
            + item(witness, "    pub fn binds(")
            + item(witness, "    pub fn commitment_id_bytes(")
        ),
    }


def check(src: dict[str, str]) -> None:
    blocks = sections(src)
    if blocks.keys() != REVIEWED.keys():
        raise ValueError("review manifest signing coverage")
    for name, block in blocks.items():
        if sha256(block.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review manifest signing in {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path, help="Iroha workspace root")
    check(sources(parser.parse_args().iroha))
    print("Manifest key handoff, quote, signing, submission and visibility source checks passed")
