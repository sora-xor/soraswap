#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare reviewed Rust sources for ordinary external contract transactions.

The checks synchronize source projections. They do not execute Iroha, establish
consensus or turn an accepted submission into evidence of a committed payment.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re


FILES = {
    "signed": "crates/iroha_data_model/src/transaction/signed.rs",
    "routing": "crates/iroha_torii/src/routing.rs",
    "torii": "crates/iroha_torii/src/lib.rs",
    "history": "crates/iroha_torii/src/ordinary_transaction_ingress.rs",
    "queue": "crates/iroha_core/src/queue.rs",
    "tx": "crates/iroha_core/src/tx.rs",
    "block": "crates/iroha_core/src/block.rs",
    "state": "crates/iroha_core/src/state.rs",
    "carrier": "crates/iroha_core/src/state/carrier_source_admission.rs",
    "seal": "crates/iroha_core/src/state/output_seal.rs",
    "producer": "crates/iroha_core/src/state/output_producer.rs",
    "network": "crates/iroha_core/src/state/output_network.rs",
    "metadata": "crates/iroha_core/src/state/carrier_metadata_preparation.rs",
    "membership": "crates/iroha_core/src/state/storage_transactions.rs",
    "detached": "crates/iroha_core/src/state/storage_transactions/block/detached_publication.rs",
    "publication": "crates/iroha_core/src/state/publication.rs",
    "driver": "crates/iroha_core/src/sumeragi/driver/exec.rs",
    "proposal": "crates/iroha_data_model/src/block/output_proposal.rs",
    "model": "crates/iroha_data_model/src/block/mod.rs",
    "bank": "crates/iroha_core/src/sumeragi/amx/native/retry.rs",
}


def sources(root: Path) -> dict[str, str]:
    return {key: (root / path).read_text(encoding="utf-8") for key, path in FILES.items()}


# Select whole items at their original Rust indentation. Disambiguate inherent
# methods of the same name by their impl, including the two hash domains.
def impl(text: str, name: str, member: str = "") -> str:
    header = "impl" + ("" if name.startswith("<") else " ") + name
    pattern = rf"^(?P<pad> *){re.escape(header)} \{{.*?^(?P=pad)\}}$"
    blocks = [match[0] for match in re.finditer(pattern, text, re.M | re.S)
              if not member or f"fn {member}(" in match[0]]
    if len(blocks) != 1:
        raise ValueError(f"review carrier impl {name} {member}")
    return blocks[0]


def functions(text: str, names: str) -> str:
    selected = names.split()
    pattern = (r"^(?P<pad> *)(?:pub(?:\([^\n)]*\))? )?(?:async |const )?fn "
               rf"(?P<name>{'|'.join(selected)})(?=[(<]).*?^(?P=pad)\}}$")
    items = {}
    for match in re.finditer(pattern, text, re.M | re.S):
        name = match["name"]
        if name in items:
            raise ValueError(f"review duplicate carrier function {name}")
        items[name] = match[0]
    for name in selected:
        if name not in items:
            raise ValueError(f"review missing carrier function {name}")
    return "\n".join(items[name] for name in selected)


def reviewed(src: dict[str, str]) -> dict[str, str]:
    signed = src["signed"]
    tx = src["tx"]
    return {
        # The typed signing prehash covers the bare payload. Both external
        # identifiers cover tag zero and the length-prefixed payload.
        "external identity": "\n".join([
            impl(signed, "norito::core::SerializePayload for ExternalEntrypointRef<'_>"),
            impl(signed, "norito::core::SerializePayload for EncodedField<'_>"),
            impl(signed, "norito::core::SerializePayload for EncodedExternalEntrypoint<'_>"),
            functions(impl(signed, "TransactionBuilder", "payload_hash_bytes"),
                      "encode_payload payload_hash_bytes hash_as_entrypoint"),
            functions(impl(signed, "SignedTransaction", "compute_entrypoint_hash"),
                      "hash hash_as_entrypoint expect_entrypoint_hash try_hash_as_entrypoint "
                      "memoized_entrypoint_hash compute_entrypoint_hash prepare_entrypoint_identity "
                      "canonical_identities"),
            functions(impl(signed, "TransactionEntrypoint", "execution_call_hash"),
                      "hash execution_call_hash"),
        ]),
        "detached contract call": functions(src["routing"], "prepare_contract_call_request"),
        "submission acknowledgment": functions(
            src["torii"], "handler_post_contract_call submit_prepared_contract_call "
            "contract_call_response_after_admission submit_signed_transaction_for_ingress "
            "admit_signed_transaction_for_ingress signed_transaction_hash_for_entrypoint "
            "transaction_submission_response transaction_submission_receipt_response"),
        # Acknowledging an exact retry can use pending custody or an authenticated
        # history lookup. Block validation independently checks replay membership.
        "exact retry": functions(
            src["torii"], "prepare_fresh_transaction_ingress finish_fresh_transaction_preflight "
            "submit_prepared_transaction_ingress") + "\n" + functions(
                src["history"], "contains_exact_committed_input validate_retry_route checked_retry_route"),
        "queue membership": "\n".join([
            functions(src["queue"], "contains_exact_pending_input admit_in_view enqueue_prepared_admission"),
            functions(impl(tx, "<'tx> CheckedTransaction<'tx>"), "new is_in_blockchain"),
            functions(tx, "into_checked has_committed_replay_identity"),
        ]),
        "gated owners": functions(
            tx, "derive from_entrypoint_hash identities_of block_input_identities covers matches_inputs"),
        "input order": functions(
            src["block"], "validate_execution_context_alignment validate_execution_context_with_state "
            "signed_transaction_from_entrypoint "
            "collect_external_signed_transactions gate_inputs_before_validation prepare_external_transactions"),
        # Membership at a strictly earlier height and a repeated signed identity
        # in this candidate are distinct refusals. Replacement uses the tip height.
        "height and duplicates": functions(
            src["block"], "validate_static_state_dependent committed_transaction_heights "
            "validate_static_with_snapshot"),
        "validation before effects": functions(
            src["block"], "validate_sumeragi_block validate_with_profile state_block_for_execution "
            "execute_and_record_canonical_outputs_in_context"),
        # Membership is sourced from the signed carrier before execution outcomes.
        "carrier source": "\n".join([
            functions(tx, "for_each_canonical_carrier_membership_hash carrier_outer_identity"),
            functions(src["state"], "block_with_owned_start_stages_with_carrier"),
            functions(src["carrier"], "fill_from_preblock matches"),
        ]),
        # A row is retained once, at the position of its own input. The State
        # child and its witness are discarded or applied as one owner.
        "output ownership": "\n".join([
            functions(src["producer"], "execute_ordinary_output_plan_with_amx "
                      "produce_ordinary_execution_outputs_with_amx finish"),
            impl(src["producer"], "<'a> NetworkRowSlot<'a>"),
            impl(src["producer"], "<'block, 'state> OutputTransaction<'block, 'state>"),
        ]),
        # Only reveal positions can be permuted. The ordinary external slots
        # stay fixed even when work is prepared in parallel.
        "network order": functions(
            src["network"], "execution_runs execute_network_sources prepare_network_admission "
            "freeze_network_sources freeze_network_order "
            "execute_ordered_network execute_payment_windows execute_payment_pass"),
        "source binding": functions(
            src["network"], "execute_network_source execute_network_attempt_with_amx bind_source require_source"),
        # A worker prepares the ordered digest and compares the original wire
        # during execution. Neither result may outlive the exclusive proposal
        # or answer for another allocation, registry or codec profile.
        "execution seal": "\n".join([
            functions(src["seal"], "execute_and_seal_ordinary_outputs_with_amx attach_execution_outputs "
                      "verify_execution_output_publication"),
            impl(src["proposal"], "OrderedDigest"),
            impl(src["proposal"], "<'wire> PreparedProposal<'wire>"),
            impl(src["proposal"], "<'block> OutputProposal<'block>"),
            functions(src["model"], "compared_proposal_payload install_checked_outputs"),
            functions(src["bank"], "proposal_wire proposal_wire_owner"),
        ]),
        "membership staging": "\n".join([
            functions(src["state"], "apply_without_execution_with_sumeragi_commit apply_without_execution_inner "
                      "stage_canonical_carrier_membership_from_slice"),
            functions(src["metadata"], "prepare_deterministic_carrier_metadata"),
            functions(src["carrier"], "stage_prepaid_ordinary_carrier_membership"),
        ]),
        "membership cut": "\n".join([
            functions(src["membership"], "membership_at_cut try_stage_block admit_publication "
                      "try_prepare_physical publish_in_place"),
            impl(src["membership"], "TransactionsReadOnly for TransactionsView<'_>"),
            functions(src["detached"], "try_prepare"),
        ]),
        "publication generation": functions(
            src["publication"], "try_publish_with_queue_fees attempt_original_publication"),
        "commit queue": functions(src["driver"], "commit commit_step done"),
    }


REVIEWED = {
    "external identity": "fa9efeb541c95cbe848aa1ea09a783a4dcc5ed0bac62ec43f1ab4c9c1ce3d05c",
    "detached contract call": "e5ee92c1488b10a854fed19e0476a8a454744a01b23771cdc996c4abec820205",
    "submission acknowledgment": "0c10ad61c415e9713d5d9a964fed76f584bb076ca45337e0b01203f3ffa76c83",
    "exact retry": "511c186536b1eba307dbf9c31bceeaba9c2ddca59758dcead52a3bc06e6f5269",
    "queue membership": "e505a2ed9e129ba94efb4ebf4987e45b2a3398f04ab94dcbf559889296203920",
    "gated owners": "39192763c6558d603b990782098cc78be0328601bbeb00dbd6df8cabeb932e74",
    "input order": "aa45a87fceddb550d91ef11ecbd09848e0c4724848aac0f0c323e619f55b7137",
    "height and duplicates": "b74695b08b20b7ab447aaf6f7e9536589891adc0ae05ab80669913d9f67b59df",
    "validation before effects": "d2d58e94a4862a6cac6a19b350ef63e5dce559031bfe74261243ed2aa0d52413",
    "carrier source": "58b42e17642f73094160b46dd2557475faa9d34316f66eea0dc859f48872d238",
    "output ownership": "8fda68dd1adee912af0c34d85de72056c32d6c2c30be7a29385cd79ed48136ff",
    "network order": "fb05253130543564063a19b961e7b060ee421f547c64ffe8fe747ae1824514a5",
    "source binding": "c3b145271b1019312af4e1d9fcba138143be7c6e5a581eb6d3c4c924cab66ef7",
    "execution seal": "e7c6baaf81b23fa4e91b9e14281f71f6fee839e323d777974c364f48596993c4",
    "membership staging": "59e7306b756cd0b85c9f598cd11f49ce201fda00427b195c38e130f8bff27fae",
    "membership cut": "6f896628b85602087bc354d2d604227141a274685c84a89f5180a8112eaae689",
    "publication generation": "a742fb6adedf4cb1f84e073364f4029fadc168835f3a96ddca1f2e1293f69ae2",
    "commit queue": "aecf06da37484557165129c0c1dd553d6529ce6b6e2f7768cd234b179e8a8c0e",
}


def check(src: dict[str, str]) -> None:
    items = reviewed(src)
    if items.keys() != REVIEWED.keys():
        raise ValueError("review carrier admission projection inventory")
    for label, projection in items.items():
        if sha256(projection.encode()).hexdigest() != REVIEWED[label]:
            raise ValueError(f"review carrier admission source for {label}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    args = parser.parse_args()
    try:
        check(sources(args.iroha))
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"{exc}\n")
    print("Checked ordinary external transaction identity, replay, execution order and publication sources.")


if __name__ == "__main__":
    main()
