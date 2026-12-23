#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Guard ordinary Network rejection fees from retained work through row selection.

Reuse the direct signed source, pricing, metering and balance-effect checks.
These source hashes detect changes to reviewed Rust paths. Consensus replay,
the VM, actual policy inputs, capacity owners and durable storage are external.
"""
from hashlib import sha256
from pathlib import Path
import sys

import check_fee_execution as fees
from check_fee_execution import declaration, item, items
from check_manifest_signing import span


# Reassess the rejection projection when its underlying source changes.
REVIEWED = {
    "identity": "b735f995762e28197a0045a2ab32eee6f19d6443f3bfe206fc72c5a2db4698a6",
    "attempt": "0b0623775c8aae4f0d3d85cd78a4ea242cc4b890a1e9a8c8a2d72e996d5958f0",
    "preflight": "96e1080292b0a2b49b4496bfdb33e79dd73766305154ec63ea7ca0be6abf7067",
    "effects": "a97c1174364b964d9770690b38dcf6153ae1bb6c2315a3fde325e8efd4f90ee6",
    "source": "020916f37fab40cc8303cb808058d36c0a7821adb8ab83b995c895500bab8202",
    "rollback": "154eeaa0c23c99f4e56fc016e22f86f52c055477199c7c6e25758a9a94d7b345",
    "eligibility": "6c069c025a4930a0a63766e8817c3ed33b72ba4befd904cc70da3fb5860beb1f",
    "settlement": "9605446c0896d72d64f576839754606c9aa6e8f63bdfd35c2ede742989632f8f",
    "fragment": "565cb639e2849d4ecc27ce81816fae3a00b74244c013e9f4b6a30ff4a0b318a9",
    "overlay": "b4a0b6e4de0c225dcd0fe9ea7bf9a74f7330f30dfcf91338ce1adefe91ed001f",
    "scratch": "f9da1fd0459c3bfd1fbef45d7e7caca1429b8f2221a2fd5f4fac8c4c5aa53b93",
    "receipt": "98b366f6be26df427da14ac30fe9e5aa21973134a8a197a75f1beef1891d2856",
    "reservation": "a61bd6fc5fa1dce1578e1a0be2649150ee12c42b32738e104f8ada6ff05b98d9",
    "terminal": "2984135189d39a888153763d3b66fd754b5fb506aea739923149166ba4c37771",
}


def sources(iroha: Path) -> dict[str, str]:
    core = iroha / "crates/iroha_core/src"
    state = core / "state"
    model = iroha / "crates/iroha_data_model/src/block"
    paths = {
        "network": state / "output_network.rs",
        "producer": state / "output_producer.rs",
        "capacity": state / "output_capacity.rs",
        "lifecycle": state / "output_lifecycle.rs",
        "callbacks": state / "callback_journal.rs",
        "events": state / "contract_event_journal.rs",
        "profile": state / "c10_execution.rs",
        "storage": state / "local_storage_refusal.rs",
        "tail_state": state / "fastpq_rejection_tail.rs",
        "tail": core / "executor_fastpq_rejection_tail.rs",
        "quota": core / "fastpq/source_reservation/admission.rs",
        "attempt": core / "execution_attempt.rs",
        "effects": core / "executor_execution_effects.rs",
        "config": state / "transaction_config.rs",
        "captures": state / "prepared_transfer_transcript.rs",
        "replacements": iroha / "crates/mv/src/storage/value_transaction.rs",
        "overlay": core / "exec_witness.rs",
        "budget": model / "output_budget.rs",
        "row": model / "execution_output.rs",
        "c10": model / "execution_output/c10.rs",
        "evidence": model / "nexus_fee_receipt.rs",
        "consensus": model / "consensus.rs",
    }
    return {**fees.sources(iroha), **{name: path.read_text() for name, path in paths.items()}}


def external_identity(signed: str) -> str:
    """Scope overloaded Rust hash methods to their respective owners."""
    tx = span(signed, "impl core::fmt::Debug for SignedTransaction {", "    pub fn canonical_identities(")
    entry = span(signed, "    pub fn authority_opt(", "impl TransactionResult {")
    builder = span(signed, "    pub fn payload_hash(&self)", "    pub(crate) fn build_with_witness_of(")
    encoded = "impl norito::core::SerializePayload for EncodedExternalEntrypoint<"
    return (
        items(signed, "    pub struct SignedTransaction {", "    pub enum TransactionEntrypoint {",
              "    fn sign_single(", "    pub(crate) fn build_with_witness(")
        + item(builder, "    pub fn hash_as_entrypoint(")
        + items(tx, "    pub fn payload(&self)", "    pub fn authority(&self)",
                "    pub fn fee_payment_intent(", "    pub fn with_authority(",
                "    pub fn hash(&self)", "    pub fn hash_as_entrypoint(",
                "    fn expect_entrypoint_hash(", "    pub fn try_hash_as_entrypoint(",
                "    fn memoized_entrypoint_hash(", "    pub fn prepare_entrypoint_identity(",
                "    fn compute_entrypoint_hash(")
        + items(entry, "    pub fn hash(&self)", "    pub fn execution_call_hash(")
        # The warmed memo may come from a separately prepared payload.
        + declaration(signed, "struct EntrypointHashMemo(")
        + items(signed, "impl EntrypointHashMemo {", "impl Clone for EntrypointHashMemo {",
                "pub struct PreparedEntrypointIdentity<", "impl PreparedEntrypointIdentity<",
                "    pub fn canonical_identities(")
        + span(signed, "struct ExternalEntrypointRef<", encoded)
        + item(signed, encoded)
    )


def sections(src: dict[str, str]) -> dict[str, str]:
    net, state, meter = src["network"], src["state"], src["meter"]
    row, budget = src["row"], src["budget"]
    return {
        # External intent identity covers the tagged payload. The shared
        # metering group independently includes the controller witness.
        "identity": external_identity(src["signed"]),
        # A local refusal keeps its original retry owner even if an instruction
        # returns a deterministic-looking error. It cannot produce a fee row.
        # An exhausted encoding allowance counts as one, a refused source not.
        "attempt": (
            items(src["attempt"], "pub(crate) enum ExecutionAttemptState {", "impl ExecutionAttemptState {",
                  "pub enum ExecutionAttemptError<", "impl<E> ExecutionAttemptError<",
                  "impl<E> From<E> for ExecutionAttemptError<", "impl crate::state::WorldTransaction<",
                  "impl crate::state::StateTransaction<")
            + item(src["storage"], "impl StateTransaction<")
        ),
        # The bound includes one possible gas transfer after any ballot penalty.
        # It reserves no transfer for the Nexus burn.
        "preflight": (
            item(src["executor"], "    fn into_rejection_tail_quote(")
            + items(src["tail"], "fn construction(", "fn widest_quantity(", "fn classify(",
                    "fn measure_tail(", "fn check(", "pub(super) fn preflight(")
            + items(src["tail_state"], "    pub(crate) fn fastpq_rejection_tail_context(",
                    "    pub(crate) fn fail_fastpq_rejection_tail(")
            + items(src["quota"], "    pub(crate) fn require_empty_ordinary_entry(",
                    "    pub(crate) fn fail_preparation(", "    pub(crate) fn intrinsic_rejected(",
                    "    pub(crate) fn allows_apply(")
        ),
        "effects": items(src["effects"], "    fn matches(&self, state: &StateTransaction",
                         "    pub(crate) fn begin_execution_effect_budget(",
                         "    fn admit_execution_effect_group<",
                         "    pub(crate) fn finish_execution_effect_budget(",
                         "    pub(crate) fn execution_effect_limit_exceeded(",
                         "    pub(crate) fn require_completed_execution_effect_owner(",
                         "    pub(crate) fn execution_effects_allow_apply("),
        # The original authenticated entry, source index and route are bound
        # again after the rejected transaction has gone out of scope.
        "source": (
            item(src["tx"], "    pub(crate) fn execute_accepted_transaction_in_overlay(")
            + items(net, "    pub(super) fn execute_network_source(", "fn same_entrypoint(",
                    "fn signed_source(", "fn bind_source(", "fn require_source(")
            + items(src["capacity"], "    pub(in crate::state) fn bind_original_fastpq_invocation_source(",
                    "    pub(in crate::state) fn require_original_fastpq_invocation_source(")
        ),
        "rollback": (
            items(net, "pub(super) fn execute_network_attempt_with_amx<",
                  "pub(super) fn completed_network_result_gate(")
            + items(src["callbacks"], "    pub(super) fn discard_rejected(", "    pub(super) fn allows_apply(")
            + items(src["events"], "    pub(super) fn discard_rejected(", "    pub(super) fn allows_apply(")
        ),
        # Completed work and fee eligibility have different predicates. The
        # meter is consumed once and the penalty owner runs before settlement.
        "eligibility": (
            item(src["tx"], "pub(crate) fn rejected_transaction_gas_is_accountable(")
            + item(src["producer"], "impl CompletedOutputWork {")
            + item(state, "    pub(crate) fn take_deferred_governance_ballot_penalties_v1(")
            + items(net, "fn settle_rejection_penalties(", "fn complete_network_rejection<")
        ),
        "settlement": (
            items(meter, "pub enum ExecutionFeeExemption {", "pub struct ExecutionFeeMeter {",
                  "struct ExecutionFeeWork {", "pub struct ExecutionFeeSettlement {",
                  "    pub(crate) fn take_execution_fee_settlement(", "impl ExecutionFeeSettlement {")
            + item(state, "    pub(crate) fn record_account_controller(")
        ),
        "fragment": (
            item(net, "fn require_rejection_fragment(")
            + items(src["lifecycle"], "pub(super) fn arm(", "pub(super) fn output_limit(",
                    "pub(super) fn empty(", "pub(super) fn cover(", "pub(super) fn require_empty_native_policy(")
        ),
        # Fee-only application requires receipt extraction, a prepared State
        # child and the matching witness overlay. Dropping the pair discards
        # it, so configuration and proof reuse must stay staged until apply.
        "overlay": (
            items(src["producer"], "struct OutputTransaction<", "impl<'block, 'state> OutputTransaction<")
            + items(src["config"], "pub struct TransactionConfig<", "impl<'block, T> TransactionConfig<",
                    "impl<T> Deref for TransactionConfig<", "impl<T: Clone> DerefMut for TransactionConfig<",
                    "pub(crate) enum ProofDedup<", "impl Deref for ProofDedup<", "impl DerefMut for ProofDedup<")
            + items(src["overlay"], "pub(crate) fn begin_exec_witness_overlay(",
                    "impl ExecWitnessOverlay {", "impl Drop for ExecWitnessOverlay {",
                    "struct BlockWitness {", "struct TranscriptSuffix {", "impl TranscriptSuffix {",
                    "impl BlockWitness {", "fn merge_witness_records(", "fn merge_overlay_frame(",
                    "fn merge_overlay_into_witness(", "pub fn record_fastpq_transcript(")
            + items(src["captures"], "pub(super) enum PendingSources {", "impl PendingSources {")
            + items(state, "    fn initialize_transaction<", "    fn prepare_apply(",
                    "    fn apply_prepared(")
        ),
        # Successive children reuse the buffers behind balance and supply edits.
        # A child must start from an empty buffer and leave no row behind.
        "scratch": (
            items(state, "macro_rules! world_field_transaction {", "struct QuantityJournalScratch {")
            + declaration(src["replacements"], "const INITIAL:") + declaration(src["replacements"], "const LIMIT:")
            + declaration(src["replacements"], "pub struct ValueScratch<")
            + items(src["replacements"], "impl<K, V> Default for ValueScratch<", "pub struct ValueTransaction<",
                    "impl<'store, K: Key, V: Value> Block<", "impl<K: Key, V: Value> Drop for ValueTransaction<",
                    "impl<'block, 'store, K: Key, V: Value> ValueTransaction<",
                    "impl<K: Key, V: Value> StorageWriters<", "fn substitute<",
                    "impl<'block, K: Key, V: Value> StorageReadOnly<K, V> for ValueTransaction<")
        ),
        "receipt": (
            item(net, "fn network_result_row(")
            + items(src["profile"], "impl C10Execution {", "fn shared_validation(", "fn shared_admission(")
            + items(src["signed"], "    pub fn nexus_fee_receipt(", "    pub fn set_nexus_fee_receipt(")
            + items(src["c10"], "impl<'a> TransactionResultRef<", "    pub fn into_c10_output_limit(",
                    "    pub(in crate::block) fn into_c10_sizing_terminal(")
            + items(row, "fn network_input<", "    pub fn result(&self)", "    pub fn validate_structure<",
                    "    pub fn completions(", "    pub fn trigger_lifecycle(")
            + items(src["consensus"], "pub struct NexusFeeScheduleInputs {", "pub enum NexusFeeSettlementV1 {",
                    "pub struct NexusFeeReceipt {", "impl NexusFeeReceipt {")
            + declaration(src["evidence"], "pub const MAX_NEXUS_FEE_RECEIPT_BYTES:")
            + items(src["evidence"], "fn measured_len(", "impl NexusFeeReceipt {", "impl ExecutionOutputV1 {")
        ),
        "reservation": (
            items(budget, "    pub fn validate(&self)", "    pub fn of(output:",
                  "    pub fn new(", "    fn check_phase(", "    pub fn begin(",
                  "    pub fn finish(self) -> Result<(u32, u64)", "    pub fn select_c10(",
                  "impl Drop for ExecutionOutputReservation<")
            + items(row, "    pub fn network_output_limit_rejection(", "    pub fn is_output_limit_rejection(",
                    "fn output_limit_result(")
        ),
        # A bounded diagnostic must retain the actual Nexus receipt and leave
        # every later terminal funded. An unfunded charge aborts the carrier.
        # The row slot admits one resolved result per original source index.
        "terminal": (
            items(src["producer"], "struct NetworkRowSlot<", "impl<'a> NetworkRowSlot<")
            + declaration(row, "pub const NETWORK_REJECTION_DIAGNOSTIC_OMITTED:")
            + item(row, "    pub fn network_index(")
            + items(budget, "    pub fn finish_network_rejection(", "    pub fn finish(mut self, actual:",
                    "    fn commit_retained_output(", "fn output_bytes(", "fn same_origin(")
        ),
    }


def check(src: dict[str, str]) -> None:
    fees.check(src)
    blocks = sections(src)
    if blocks.keys() != REVIEWED.keys():
        raise ValueError("review Network rejection source coverage")
    for name, block in blocks.items():
        if sha256(block.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review Iroha rejection fees in {name}")


if __name__ == "__main__":
    check(sources(Path(sys.argv[1])))
    print("Reviewed authority-paid Network rejection settlement sources match")
