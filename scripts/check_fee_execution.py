#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the authority-paid fee model to reviewed Iroha execution paths.

The selected Rust bodies cover a Torii draft quote and a successful direct
pin or contract call through scoped quantity assignments. Their hashes detect
source drift. Actual routing, policy and state inputs, runtime selection,
signatures, commit, sponsor budgets and rejected execution require separate
evidence.
"""
from hashlib import sha256
from pathlib import Path
import sys

from check_manifest_signing import item, span, start


# Reassess the corresponding proof when a reviewed region changes.
REVIEWED = {
    "owner": "f56cc69f49d5749278580977cfe320269200f46f59b9973ade4af3807d386565",
    "exemptions": "86e51f44aa3338a5b281c944df32d0ca7fcf8441d10adfcf53c11cfbe9500390",
    "projection": "097aa3a98b33f61b466ed5cbd6b3628b55a3f02a651328bcee77b4dc2f695d6c",
    "policy": "b43b48ec9d9f3ba11d7dec19e9bf49be5ec4f6e5bd6e61cfe0d0baa4c575d823",
    "bytes": "7cc1779d3ec3ee09602e9537daf41c6630a32291bd6df427ea1d69e45d5a8f1a",
    "meter": "519a949775793486635da3760af69aeac0a96e4a9d1f8330b584cada3f1095fe",
    "gas": "faa4e2a3416bcab3dd0f10d6a1543292619ba7b76701ff5f0615bbdbaf2f0077",
    "quote": "9971564a55c1b02e2c509cb8caca59583d44743b322a479f40fccd8406bba16e",
    "admission": "cea2811c1e191e1ae23639c2101de5efce071fb42a543b34879a743365bf9323",
    "funding": "d191c88d6a05df30915a5f6f7c805bdaf773dcf35f6e1c6d590d88ac9b1b1719",
    "limits": "a3a0de04f6817ac0de180281c222d714405586307262e0c7cb6074a0b96a135e",
    "amount": "673c65cb387ce1a47a05b7982ce780f46a20d3c6aef509ddb5190af87007df4c",
    "settle": "c64733f16409605b08acb1907b4dafcfd64564348c957a5c3b2f5d59615dd27b",
    "pipeline": "c8ccc9e655fc45399be8fcd2025ba3bbd0a54bec52c9661e6c1d039988f660e5",
    "nexus": "ec190da6e69ea859c8af500ad6814eee56cdcee425d40937e5378f6b1e4f5684",
    "effects": "bc813e247ba4bdb798e4f5d6a04286fe9a6a7af9db742376113f47093221ffc6",
    "scope": "e6e6d174bf678dc69594f1ae643823cf431abdaf28685cd686c2e83045dfbbea",
    "delivery": "967cc8a0cc876902269b750863ff180411db68e5628c531dc5a39b7709a968eb",
    "supply": "f0b31955493b734b6055402f0c32ab21d8a557dd8424956a7aed7f0e653d6e9a",
    "pin": "2cc3af7c03b6eea8890a9e81544d3b3ab1d96d91ff8b3ee2c3c155e5b8ef3192",
    "selection": "ae616061750c6cc9a10f52fd9359b6abb677ef63806ff8549b245f85071a8915",
    "pricing": "60e01d9c3e0989da572a2cd880d0cd413971553056afe14825dfebc16cb1bd40",
    "pin-gas": "67f8f72941c73fb64dde7992a188f62c223aca0c3eb133a420fdb6967f369cea",
    "compare": "d6f1e06b8cc6d83615fc8b2fe27f6d1e0112873ec2c7600f595ddc26bf6a33f5",
    "decimal": "8a69ca545948226fd6a517d5e67cf913963de057827b47f3aeda1b3a1b07d74c",
    "rounding": "b0d6e4182742b3ae75dffd60d525360c9299738dc464effe78dbd9dd87957fa6",
}


def sources(iroha: Path) -> dict[str, str]:
    crates = iroha / "crates"
    core = crates / "iroha_core/src"
    isi = core / "smartcontracts/isi"
    model = crates / "iroha_data_model/src"
    paths = {
        "torii": crates / "iroha_torii/src/lib.rs",
        "executor": core / "executor.rs",
        "body": core / "executor/executable_source.rs",
        "generic": core / "executor/generic_carrier.rs",
        "carrier": core / "runtime/generic_carriers/admission.rs",
        "root": core / "executor/root_fees.rs",
        "pipeline": core / "pipeline_gas_policy.rs",
        "retained": core / "pipeline_gas_policy/retained.rs",
        "routing": core / "sumeragi/lanes/routing.rs",
        "ironwood": core / "runtime/ironwood/admission.rs",
        "custom": crates / "iroha_executor_data_model/src/isi.rs",
        "refcount": crates / "iroha_allocation/src/shared.rs",
        "charged": crates / "iroha_allocation/src/allocation/shared.rs",
        "codec": crates / "norito/src/core.rs",
        "codec_work": crates / "norito/src/core/encode_work.rs",
        "parameters": model / "parameter/system.rs",
        "control": model / "asset/transfer_control.rs",
        "meter": core / "executor_execution_fee.rs",
        "controller": core / "executor_controller_record.rs",
        "tx": core / "tx.rs",
        "gas": core / "gas.rs",
        "state": core / "state.rs",
        "capture": core / "state/fastpq_quantity_capture.rs",
        "scope": core / "read_scope.rs",
        "receipt": core / "state/nexus_fee_receipt.rs",
        "rewards": core / "validation_fee_rewards.rs",
        "staking": isi / "staking.rs",
        "reserves": isi / "staking_rewards.rs",
        "sccp": isi / "sccp/fees.rs",
        "shape": isi / "sccp/admission.rs",
        "keepalive": isi / "sccp/keepalive.rs",
        "asset": isi / "asset.rs",
        "routes": isi / "asset/public_balance_scope.rs",
        "sorafs": isi / "sorafs.rs",
        "reliability": isi / "sorafs/reliability.rs",
        "runtime": core / "runtime/sorafs_reliability.rs",
        "limits": crates / "sorafs_manifest/src/orderbook.rs",
        "validation": crates / "sorafs_manifest/src/validation.rs",
        "settings": crates / "iroha_config/src/parameters/user.rs",
        "defaults": crates / "iroha_config/src/parameters/defaults.rs",
        "pin": model / "sorafs/pin_registry.rs",
        "pricing": model / "sorafs/pricing.rs",
        "ids": model / "asset/id.rs",
        "transfer": model / "isi/transfer.rs",
        "burn": model / "isi/mint_burn.rs",
        "witness": model / "account/witness.rs",
        "signed": model / "transaction/signed.rs",
        "length": model / "transaction/signed/transfer_fee_length.rs",
        "numeric": crates / "iroha_primitives/src/numeric.rs",
        "bigint": crates / "iroha_primitives/src/bigint.rs",
    }
    return {name: path.read_text() for name, path in paths.items()}


def items(text: str, *anchors: str) -> str:
    return "".join(item(text, anchor) for anchor in anchors)


def declaration(text: str, anchor: str) -> str:
    index = start(text, anchor)
    return text[index:text.index("\n", index)]


def sections(src: dict[str, str]) -> dict[str, str]:
    ex, root = src["executor"], src["root"]
    meter, ctr = src["meter"], src["controller"]
    gas, asset = src["gas"], src["asset"]
    state, capture = src["state"], src["capture"]
    pin, price, num = src["sorafs"], src["pricing"], src["numeric"]
    signed_numeric, quantity = num[:start(num, "impl Quantity {")], num[start(num, "impl Quantity {"):]
    return {
        # Signed input, selected authority, exemption and one route dispatch.
        "owner": (
            items(src["tx"], "    fn execute_signed_transaction_in_overlay(",
                  "    fn validate_transaction_with_runtime_executor(")
            + item(src["body"], "    pub(super) fn original(")
            + items(ex, "    pub(crate) fn execute_transaction_with_fee_input(",
                    "    fn execute_transaction_body(")
        ),
        "exemptions": (
            span(ex, "fn should_charge_pipeline_gas_asset(", "fn transaction_fee_exemption(")
            + items(ex, "fn transaction_fee_exemption(", "pub(crate) fn is_initial_genesis_context(")
            + item(meter, "impl ExecutionFeeExemption {")
            + item(src["sccp"], "pub fn exempt_class_in_block(")
            + item(src["shape"], "pub fn exempt_shape(")
            + item(src["keepalive"], "pub fn valid_shape(")
        ),
        # One execution may reuse a Global scope read and one whole fee. The
        # scope holds only for the same retained parameters allocation, the fee
        # only for the same bytes, instructions and gas.
        "projection": (
            item(ex, "pub(crate) struct ExecutionFeeInput<")
            + items(root, "pub(super) struct GlobalFeeRead {", "impl ExecutionFeeInput<'_> {",
                    "pub(super) struct EffectiveRootFees<", "pub(super) fn effective_for_input<")
            + item(src["pipeline"], "    pub fn root_fees(&self)")
            + declaration(src["retained"], "pub struct RetainedStateParameters(")
            + items(src["retained"], "struct ParameterGraph {",
                    "impl core::ops::Deref for RetainedStateParameters {",
                    "impl Clone for RetainedStateParameters {",
                    "    pub(crate) fn get(&self) -> &StateParameters", "    pub(crate) fn same_version(")
            + items(src["charged"], "    pub fn ptr_eq(left:", "impl<T> Clone for ChargedShared<T> {",
                    "impl<T> Deref for ChargedShared<T> {")
            + item(src["refcount"], "impl<T, Charge> Clone for Shared<T, Charge> {")
            + items(src["refcount"][start(src["refcount"], "impl<T, Charge> Shared<T, Charge> {"):],
                    "    pub fn ptr_eq(left:")
            + items(src["routing"], "pub fn read_routing_root_scope(", "pub(crate) fn read_committed_root_scope(")
            + span(src["parameters"], "    static HANDSHAKE_META_ID:", "    /// Owned identifier for constructing")
            + items(src["codec"], "pub fn decode_limits_active()", "pub fn at_encode_value_root()",
                    "pub fn unmetered_encode_root()")
            + item(src["codec_work"], "pub fn thread_accounting_active()")
            + item(num, "impl From<u64> for Quantity {")
            + "".join(items(part, "    pub fn mantissa(&self)", "    pub const fn scale(&self)")
                      for part in (signed_numeric, quantity))
            + item(src["bigint"], "    pub fn try_to_u64(")
        ),
        "policy": (
            items(root, "fn scope(", "pub(super) fn effective<", "pub(super) fn execution_parameters<",
                  "pub(super) fn execution_policy<", "pub(super) fn captured_execution_policy<",
                  "pub(super) fn quote_policy(", "impl<W: WorldReadOnly> EffectiveRootFees<",
                  "pub(super) fn permits_public_exemption(")
            + item(src["pipeline"], "pub fn receiver_id(")
            + items(ex, "    fn validate_root_fee_policy(", "fn authority_fee_asset_id(",
                    "    fn resolve_pipeline_gas_asset_definition(")
        ),
        "bytes": (
            items(ex, "impl<'a> ExecutionFeeInput<", "impl<'a> FeeQuoteSubject<")
            + items(src["signed"], "pub fn fee_metered_bytes(", "pub fn fee_metered_draft_bytes(")
            + item(src["witness"], "    pub fn try_encoded_len(")
            + items(src["length"], "fn classify(", "pub(super) fn measure(")
        ),
        "meter": (
            items(ex, "pub(crate) fn transaction_gas_limit(", "const fn cap_gas_limit(",
                  "pub(crate) fn prices_declared_gas_limit(", "fn fee_bound_for_admission_payload(")
            + item(src["generic"], "pub(super) fn fee_bound(")
            + item(src["carrier"], "pub(crate) fn original_candidate<")
            + declaration(gas, "pub(crate) const BASE_ACCOUNT_CONTROLLER_RECORD:")
            + declaration(gas, "pub(crate) const PER_BYTE_ACCOUNT_CONTROLLER_RECORD:")
            + item(gas, "pub(crate) fn account_controller_record_gas(")
            + items(ctr, "pub(super) fn authority_record_step(", "pub(super) fn quoted_controller_record_gas(",
                    "impl<'world, W: WorldReadOnly> QuotedRecords<", "fn quoted_authority_record_gas(",
                    "pub(super) fn ensure_authority_controller_record(")
            + items(meter, "fn instruction_record_gas_cap(", "    pub(crate) fn begin_execution_fee_meter(",
                    "    pub(crate) fn reserve_execution_fee_authority_controller(",
                    "    pub(crate) fn reserve_controller_record_gas(",
                    "fn checked_record_gas(",
                    "    pub(crate) fn execution_fee_controller_record_gas(",
                    "    pub(crate) fn record_execution_fee_instructions(",
                    "    pub(crate) fn record_execution_fee_vm_work(",
                    "    pub(crate) fn close_execution_fee_meter(")
            # The controller record walk skips what the multisig decoder refuses.
            + items(src["ironwood"], "pub(crate) fn multisig_for_selection(",
                    "pub(crate) fn multisig_instruction(")
            + items(src["custom"], "    enum MultisigCarrier<", "    impl MultisigInstructionBox {",
                    "    impl TryFrom<&InstructionBox> for MultisigInstructionBox {")
        ),
        # The quoted contract bound and the actual VM outcome use different gas inputs.
        "gas": (
            declaration(src["tx"], "pub(crate) const QUARANTINE_METADATA_KEY:")
            + item(src["tx"], "pub(crate) fn is_quarantine_transaction(")
            + item(gas, "pub(crate) fn gas_components_fit_block_limit(")
            + declaration(meter, "const CONTROLLER_RECORD_GAS_COUNTS_TOWARD_BLOCK:")
            + items(meter, "const fn controller_record_gas_toward_block(",
                    "    pub(crate) fn block_controller_record_gas(",
                    "    pub(crate) fn block_gas_remaining_for_work(",
                    "    fn ensure_controller_record_gas_fits_block(")
            + items(ex, "fn quarantine_gas_cap(", "    fn enforce_transaction_gas_fits_block(",
                    "    pub(crate) fn execute_contract_invocation(",
                    "    pub(crate) fn execute_resolved_contract_invocation(")
        ),
        # Torii sends the draft's own witness and one route, then exports the
        # recommendation and validated components. Execution checks again.
        "quote": (
            items(src["torii"], "fn fee_quote_routing_decision(", "fn fee_quote_routing_decision_from_parts(",
                  "async fn handler_fee_quote(")
            + items(ex, "    fn into_quote(self) -> FeeAdmissionQuote", "fn fee_exempt_admission_quote(",
                    "pub fn quote_nexus_fee_admission_payload(", "fn quote_nexus_fee_admission_subject(",
                    "pub fn quote_nexus_fee_admission(", "pub(crate) fn quote_external_nexus_fee_admission(",
                    "pub(crate) fn validate_transaction_fee_admission(")
        ),
        "admission": items(ex, "fn checked_quantity_add(", "fn resolve_pipeline_gas_quote_asset(",
                           "fn pipeline_gas_component_enabled(", "fn evaluate_nexus_fee_admission_payload(",
                           "fn fee_intent_with_exact_bounds(", "pub fn quote_nexus_fee_admission_draft("),
        # One custody floor per exact AssetId, with checked canonical subtraction.
        "funding": (
            items(src["reserves"], "pub fn public_lane_reserve_floor(",
                  "pub fn ensure_public_lane_reserves_after_debit(")
            + item(src["staking"], "fn quantity_add(")
            + items(src["rewards"], "pub(crate) fn quantity(", "pub(crate) fn reserved_fee_custody(")
            + items(num, "    pub fn checked_sub(&self, other: &Self)", "    pub fn try_sub(&self, other: &Self)",
                    "    pub fn try_decimal_sub(", "    pub fn try_decimal_sub_observed<")
        ),
        "limits": items(ex, "fn fee_exceeds_signed_limit(", "fn validate_signed_charge_limits("),
        "amount": items(ex, "fn compact_fee_units(", "fn compact_nexus_fee_amount(",
                        "pub(crate) fn compute_nexus_fee_amount("),
        # The runtime charges pipeline gas first. Receipt staging follows a
        # successful Nexus burn. The quote's sorted order is different.
        "settle": items(ex, "    fn execute_metered_instructions(", "    fn settle_live_transaction_fees("),
        "pipeline": items(ex, "fn execute_system_fee_instruction(", "fn execute_gas_fee_transfer_instruction(",
                          "    fn charge_pipeline_gas_asset_fee("),
        "nexus": (
            items(ex, "    fn charge_nexus_fees(", "    fn charge_nexus_fee_input(")
            + item(src["receipt"], "    pub(crate) fn prepare_actual_nexus_fee_receipt(")
        ),
        "effects": (
            item(src["transfer"], "impl Transfer<Asset, Quantity, Account> {")
            + item(src["burn"], "impl Burn<Quantity, Asset> {")
            + items(asset, "    impl Execute for Transfer<Asset, Quantity, Account> {",
                    "    pub(crate) fn execute_user_numeric_asset_transfer(",
                    "    fn execute_numeric_asset_movement(", "    impl Execute for Burn<Quantity, Asset> {")
        ),
        # A bare pin asset can require a scope hint. Pipeline payers carry
        # explicit scopes. The destination may have a distinct binding.
        "scope": (
            span(src["ids"], "    /// Balance partition used for a concrete asset ownership bucket.",
                 "/// Archived Norito representation of [`AssetId`].")
            + items(src["ids"], "    pub fn new(definition:", "    pub fn with_scope(")
            + items(src["scope"], "pub fn home_dataspace(", "pub fn confined_home(", "fn catalog_dataspace_id(")
            + items(state, "    fn confined_asset_home(", "    fn ensure_confined_asset_route(",
                    "    pub fn resolve_asset_id_for_scope_hint(", "    pub(crate) fn resolve_asset_scope_for_hint(",
                    "    pub fn resolve_asset_id_for_current_scope(")
            + items(src["routes"], "fn asset_definition_home_dataspace_id(", "fn coherent_execution_dataspace(",
                    "fn bare_restricted_asset_home_dataspace_hint(", "fn ensure_global_asset_write_on_authoritative_route(")
            + items(asset, "    pub(crate) fn unique_account_dataspace_hint(", "    fn transfer_source_dataspace_hint(",
                    "    fn transfer_destination_dataspace_hint(", "    fn transfer_destination_dataspace_for_source(",
                    "    fn resolve_numeric_asset_transfer_scope(")
        ),
        # Include same-bucket transfers in the owner projection. The key
        # comparison is on the resolved source and destination identifiers.
        "delivery": (
            items(asset, "        fn transaction_user(", "        fn authority_policy(",
                  "    pub(in crate::smartcontracts::isi) fn ensure_user_numeric_asset_source_authority(",
                  "    impl PreparedNumericAssetMovement {", "    impl PreparedNumericTransferPlan {",
                  "        fn precheck_numeric_asset_transfer_delta_exact_with_control_policy(",
                  "        fn apply_prechecked_numeric_asset_transfer_delta_exact(",
                  "        fn resolve_transcript_identity(",
                  # An empty control store must mean absent metadata.
                  "    fn load_asset_transfer_control_store_with_world(",
                  "    fn load_asset_transfer_control_store(", "    fn active_control_record(",
                  "    fn bucket_start_ms(", "    pub(crate) fn prepare_outbound_asset_transfer_control_update(")
            + item(src["control"], "impl AssetTransferControlStoreV1 {")
            + items(capture, "    pub(crate) fn precheck_quantity_balance_assignment(",
                    "    pub(crate) fn assign_prechecked_quantity_balance(",
                    "    pub(crate) fn assign_quantity_balance_exact(")
        ),
        "supply": (
            items(asset, "    fn apply_with_supply_quantity_candidate<", "    impl PreparedNumericSupplyChange {",
                  "    impl PreparedNumericSupplyTotal {", "        fn precheck_numeric_asset_debit(",
                  "        fn apply_prechecked_numeric_asset_debit_exact(")
            + items(state, "    pub(crate) fn precheck_asset_total_amount_change(",
                    "    pub(crate) fn apply_prechecked_asset_total_amount_change(")
            + item(capture, "    pub(super) fn assign_quantity_supply(")
        ),
        # Pin storage is a separate operation inside the submitted instruction.
        "pin": (
            items(pin, "fn pin_consensus_epoch(", "pub fn manifest_pin_policy_constraints_from_config(",
                  "impl Execute for iroha_data_model::isi::sorafs::RegisterPinManifest {",
                  "fn ensure_pin_policy(", "fn convert_storage_class(",
                  "pub fn quote_public_pin_fee(", "fn collect_public_pin_fee(")
            + item(src["validation"], "pub fn validate_pin_policy(")
            + item(src["pin"], "    pub fn record_pin_fee_payment(")
        ),
        "selection": (
            item(src["reliability"], "pub(in crate::smartcontracts::isi) fn enabled(")
            + item(src["runtime"], "pub fn sorafs_reliability_enabled(")
            + span(src["settings"], "            sorafs_pin_policy: self.sorafs_pin_policy.parse(),",
                   "            sorafs_penalty: self.sorafs_penalty.parse(),")
            + item(src["defaults"], "    pub mod sorafs_pin_fee {")
        ),
        "pricing": (
            declaration(src["limits"], "pub const BYTES_PER_GIB:")
            + span(price, "pub const PRICING_SCHEDULE_VERSION_V1:", "pub struct TierRate {")
            + items(price, "    fn tier_rate_validated(", "    pub fn validate(&self) -> Result<(), PricingValidationError>",
                    "    fn storage_charge_validated(", "    pub fn public_pin_fee(",
                    "    pub fn public_pin_byte_fee(", "fn multiply_ratio(")
        ),
        "pin-gas": (
            declaration(gas, "const BASE_REGISTER:")
            + declaration(gas, "const BASE_REGISTER_PIN_MANIFEST:")
            + declaration(gas, "const PER_BYTE_PIN_MANIFEST:")
            + items(gas, "fn gas_for_register_pin_manifest(", "pub fn meter_instruction(",
                    "fn meter_instruction_without_proof_attachment(", "pub fn meter_instructions(")
        ),
        "compare": (
            span(num, "pub const MAX_MANTISSA_BITS:", "const MAX_QUANTITY_MANTISSA_DECIMAL_DIGITS:")
            + declaration(num, "const QUANTITY_SUM_RELATION_LIMBS:")
            + items(num, "fn aligned_quantity_sum_limbs(", "    pub fn cmp_mul_u64(",
                    "impl PartialOrd for Quantity {", "impl Ord for Quantity {")
        ),
        "decimal": (
            items(num, "    pub fn new<T:", "    pub fn try_new<T:", "    pub(crate) fn try_new_raw<T:",
                  "impl From<u128> for Quantity {", "impl From<u64> for Numeric {",
                  "    pub fn from_canonical_numeric(",
                  "    pub fn try_add(&self, other: &Self)", "    pub fn checked_add(&self, other: &Self)",
                  "    pub fn try_mul_decimal(", "    pub fn try_decimal_mul(",
                  "    pub fn try_decimal_mul_observed<", "    pub fn try_decimal_add(",
                  "    pub fn try_decimal_add_observed<")
            + span(num, "const SMALL_DECIMAL_POWERS:", "fn decimal_division_operands_observed<")
            + items(num, "fn scale_unbounded_observed<", "fn scale_unbounded(", "fn decimal_power_unbounded(")
        ),
        "rounding": items(num, "    pub fn try_mul_div_decimal_round(",
                          "    pub fn try_decimal_mul_div_round(", "    pub fn try_decimal_mul_div_round_observed<",
                          "fn decimal_product_division_operands_observed<", "fn rounded_quotient("),
    }


def check(src: dict[str, str]) -> None:
    blocks = sections(src)
    if blocks.keys() != REVIEWED.keys():
        raise ValueError("review fee execution coverage")
    for name, block in blocks.items():
        if sha256(block.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review Iroha fee execution in {name}")


if __name__ == "__main__":
    check(sources(Path(sys.argv[1])))
    print("Reviewed pin pricing and authority-paid execution fee sources match")
