#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Guard the reviewed direct signed sponsor-program paths in Iroha.

Reuse ordinary admission, successful settlement, rejection, transfer, supply
and receipt checks. Include the native vault's funding and withdrawal
handlers. These hashes detect changes to the selected source.
World consistency, initial custody backing, persistence, indirect multisig
authorization and relay execution remain separate obligations.
"""
from hashlib import sha256
from pathlib import Path
import sys

import check_rejection_fees as rejection
from check_fee_execution import declaration, item, items
from check_manifest_signing import span


REVIEWED = {
    "intent": "855787ae77d36a2ca9442719e4caaf643bdd54ba16b364d84c46c3d6468ed1b4",
    "model": "9251d5fca20c925873427f75470f2eccb1b0e9784c440ae0049912ec5815cd1a",
    "policy": "0a3922593639a4ddb8215887cfe31dd831d7707455cdcc224d2119ec55a6c2ed",
    "staging": "3ce88a50eb8ac87b613a5fd1650bd0b3bd776649f0359451bf9abd525b2d824a",
    "lifecycle": "e9b4ffbca925a3cd50528503ea8a8fa235a49ad50290dc008f0618ba83a18736",
    "activation": "637f98791d6cea05b061474fdfd5521b4761c6d6515293ff94330a38c55a97bd",
    "eligibility": "041c21c0b0f6c2fe46c6d475a4ee72160774a51923a8d4bde3761bea8ce6ac13",
    "registration": "c09bc90e3fcb734b43aba019be6b1fe170b47e7fb04ac4788818b7ac1fda418c",
    "operations": "2a294f70f0fbe93007dc070807184e8b473b51583625e93339f7a599b7fb95e9",
    "capacity": "74bbab6e03893d57b5bd32bea10a2dfccf55d95264854b3c8f5c5d665878ec24",
    "queue": "74027ce86eab49d97b61b8d5725dfc38f749a18953e212c3ae9b5b09613d3a14",
    "debit": "95329f96f84fb2a764853b8725e37553182933da911a89bd780b3e0261d428da",
    "custody": "757b9abafb1733809f9dbc0dfdb1f8db75bb0cb2222999fba3695b8f816501f3",
    "physical": "03bd2b493a9d8caba613ed0bb6a2b29f36c6860550ff3cb864c1dfd965005e96",
    "backing": "2aabbec2cd4922326cce5d4d532723dc97c0b2c4ccc0715bc9f7d8ca361c5086",
    "vault-dispatch": "b993f07156862ba0a6ea5d28581f770510eae8e931a2583cd6a4ae9e276146a4",
    "vault-grants": "3d5d161063b4e4b0eb58e88774bc0a63a1b2f088505693d9db501ca1a929c84b",
    "vault-genesis": "e692f3198164514d2792c0b4529045a7ccd04b62bd331a68060cfb2c4cfee2dd",
    "vault-allocations": "2c4e80f3364dce59f8365d415a21b048e440f7b67b8b835424551fcf73263f84",
    "vault-controls": "ebe3e617ee4ac11ddcc62a37fa11449ef218f971909ea09a2d691decd27673a6",
}


def sources(iroha: Path) -> dict[str, str]:
    crates = iroha / "crates"
    core = crates / "iroha_core/src"
    model = crates / "iroha_data_model/src"
    paths = {
        "program": model / "nexus/fee_sponsor_program.rs",
        "relay": model / "nexus/relay.rs",
        "isi": model / "isi/mod.rs",
        "wire": model / "isi/registry/wire_ids.rs",
        "recognition": core / "tx/authority_admission.rs",
        "multisig": core / "executor/fee_sponsor_multisig.rs",
        "queue": core / "queue.rs",
        "world": core / "smartcontracts/isi/world.rs",
        "publication": core / "state/parameter_publication.rs",
        "nexus_isi": model / "isi/nexus.rs",
        "header": model / "block/header.rs",
        "account": model / "account.rs",
        "role": model / "role.rs",
        "permission": crates / "iroha_executor_data_model/src/permission.rs",
        "initial": core / "executor_initial_permission_authority.rs",
        "native": core / "smartcontracts/isi/mod.rs",
        "range": core / "state/range_bounds.rs",
        "uid": core / "smartcontracts/isi/asset/uid_enrollment_movement.rs",
    }
    return {**rejection.sources(iroha), **{name: path.read_text() for name, path in paths.items()}}


def vault_sections(src: dict[str, str]) -> dict[str, str]:
    native, initial, state = src["native"], src["initial"], src["state"]
    asset, world = src["asset"], src["world"]
    root = item(initial, "fn initial_permission_capability_root_authority(")
    return {
        # Both operations carry the exact program, asset and quantity. Their
        # native handlers receive the caller. The program owns its payout id.
        "vault-dispatch": (
            span(src["nexus_isi"], "    /// Transfer assets into a program-isolated fee vault allocation.",
                 "impl PartialOrd for RegisterVerifiedFeeSponsorVaultAllocation {")
            + span(src["nexus_isi"], "impl_aos_decode_from_slice!(FundFeeSponsorProgram {",
                   "#[cfg(test)]\nmod tests {")
            + span(src["isi"], "macro_rules! impl_nexus_program_instruction_box {",
                   "impl_direct_instruction_box!(crate::isi::identifier::RegisterIdentifierPolicy);")
            + declaration(src["wire"], "    built_in_wire_id!(nexus::FundFeeSponsorProgram =>")
            + declaration(src["wire"], "    built_in_wire_id!(nexus::WithdrawFeeSponsorProgram =>")
            + span(initial, "fn initial_native_instruction_is_explicitly_admitted(",
                   "    // Smart-contract deployment and instance lifecycle enforce immutable subject,")
            + items(native, "fn dispatch_instruction<", "impl NativeRegistration {", "impl NativeInstructionTable {",
                    "macro_rules! optional_initial_admission {", "macro_rules! define_instruction_handlers {",
                    "fn native_handler(", "pub(crate) fn execute_borrowed_instruction(",
                    "impl Execute for InstructionBox {")
            + span(native, "    dispatch_instruction::<iroha_data_model::isi::nexus::CreateFeeSponsorProgram>",
                   "    dispatch_instruction::<iroha_data_model::isi::staking::RegisterPublicLaneCandidate>")
            + span(native, "static ADDITION_HANDLERS:", "fn native_handler(")
        ),
        # Program management and ordinary transfer permissions are distinct.
        # Pin the capability scopes and the lookups for both direct and role grants.
        "vault-grants": (
            items(src["permission"], "        pub struct CanManageFeeSponsorProgram {",
                  "        pub struct CanTransferAsset {", "        pub struct CanTransferAssetWithDefinition {")
            + item(src["account"], "    pub fn subject_id(")
            + item(src["role"], "    pub fn permissions(")
            + items(state, "    fn account_roles_iter<", "    fn account_permissions_iter<",
                    "    fn account_inherent_permissions<")
            + span(src["range"], "pub struct RoleIdByAccount<", "pub struct NftIdDomainCompare<")
            + item(initial, "fn initial_permission_delegation_allowed(")
            + items(root, '        "CanManageFeeSponsorProgram" => {', '        "CanTransferAsset" => {',
                    '        "CanTransferAssetWithDefinition" => {')
        ),
        # The shared exemptions and delivery groups check initial block history
        # and the bootstrap debit. This is the funding-specific handoff.
        "vault-genesis": (
            item(src["header"], "    pub const fn is_genesis(")
            + items(asset, "    enum NumericMovementDebitAuthorization {", "        fn embedded_user(",
                    "    pub(crate) fn execute_initial_genesis_fee_sponsor_funding_transfer(")
        ),
        # Capture the ledger rules that create the rows summed by the locked
        # capacity check. The test-only substitute for verification is excluded.
        "vault-allocations": (
            items(src["relay"], "struct FeeSponsorVaultSourceStateCommitment {",
                  "pub fn fee_sponsor_vault_source_state_root(")
            + items(world, "    fn verified_fee_sponsor_vault_allocation_state_key(",
                    "    fn encode_verified_fee_sponsor_vault_allocation_state(",
                    "    fn fee_sponsor_vault_allocation_conflicts_on_live_route(",
                    "    impl Execute for nexus::RegisterVerifiedFeeSponsorVaultAllocation {",
                    "    impl FeeSponsorVaultProofStatement {",
                    "    fn same_fee_sponsor_vault_allocation_apart_from_verifier_digests(",
                    "    fn fee_sponsor_vault_allocation_admission(",
                    "    fn store_fee_sponsor_vault_allocation(")
        ),
        # These preconditions can still refuse a movement after program
        # authorization, including a retained withdrawal from common custody.
        "vault-controls": (
            item(src["uid"], "fn ensure_uid_enrollment_movement(")
            + items(asset, "        fn ensure_admits_bond_units(",
                    "        const fn uses_protocol_custody_precheck(",
                    "    pub(crate) fn assert_numeric_spec_with(",
                    "    fn ensure_transparent_allowed(", "    fn ensure_not_native_escrow_source(",
                    "    fn ensure_privacy_public_reserve_source_policy(",
                    "    fn ensure_privacy_public_reserve_source_policy_for_owner(",
                    "    fn ensure_subject_usage_policy(", "    fn ensure_usage_policy_for_accounts<",
                    "        fn ensure_numeric_asset_holding_limit(",
                    "        pub(crate) fn ensure_numeric_asset_transfer_availability(",
                    # The shared fee guard owns loading and checking these records.
                    "    pub(crate) fn update_control_record(")
        ),
    }


def sections(src: dict[str, str]) -> dict[str, str]:
    ex, world, state = src["executor"], src["world"], src["state"]
    signed, model, asset = src["signed"], src["program"], src["asset"]
    return {
        # Explicit signed selection. Neither metadata nor a route default
        # changes an authority intent into a sponsored intent.
        "intent": (
            items(signed, "    pub enum FeeChargeKind {", "    pub struct FeeChargeLimit {",
                  "    pub struct AuthorityFeePayment {", "    pub struct SponsorFeePayment {",
                  "    pub enum FeePaymentIntent {", "impl FeePaymentIntent {",
                  "    pub fn validate_fee_payment_intent(")
            + item(model, "pub enum FeeDebitSource {")
            + item(ex, "pub struct FeeChargeBound {")
        ),
        # Revision keys, lifecycle, rule selectors, budget shape, vault and
        # window keys. Revision is absent from both vault and counter keys.
        "model": span(model, "pub struct FeeSponsorProgramId {", "pub enum FeeDebitSource {"),
        "policy": (
            items(src["settings"], "    pub fn parse(self, emitter: &mut Emitter<ParseError>) -> Option<actual::Nexus> {",
                  "    fn build_dataspace_catalog(")
            + items(src["root"], "pub fn execution_custody_policy<", "pub fn sponsor_vault_custody<")
            + item(src["pipeline"], "    pub fn set_parameter_for_root(")
            + item(src["publication"], "    fn prepare_parameter_change_with_events(")
        ),
        "staging": items(world, "    fn ensure_global_fee_sponsor_asset(",
                         "    fn ensure_fee_sponsor_program_owner(",
                         "    fn validate_fee_sponsor_revision(",
                         "    impl Execute for nexus::CreateFeeSponsorProgram {",
                         "    impl Execute for nexus::StageFeeSponsorProgramRevision {"),
        "lifecycle": items(world, "    fn ensure_fee_sponsor_enrollment_authority(",
                           "    impl Execute for nexus::EnrollFeeSponsorBeneficiary {",
                           "    impl Execute for nexus::UnenrollFeeSponsorBeneficiary {",
                           "    impl Execute for nexus::PauseFeeSponsorProgram {",
                           "    impl Execute for nexus::BeginCloseFeeSponsorProgram {",
                           "    impl Execute for nexus::CloseFeeSponsorProgram {",
                           "    fn fee_sponsor_program_has_unsettled_relay_usage("),
        # A requested height is a lower bound. The same safe-height rule
        # runs during scheduling, block start and live program resolution.
        "activation": (
            span(src["relay"], "pub const VERIFIED_FEE_SPONSOR_VAULT_ALLOCATION_STATE_KEY_PREFIX:",
                 "const FEE_SPONSOR_VAULT_SOURCE_STATE_ROOT_DOMAIN_V1:")
            + items(src["relay"], "pub struct VerifiedFeeSponsorVaultAllocation {",
                    "impl VerifiedFeeSponsorVaultAllocation {")
            + items(state, "pub(crate) fn verified_fee_sponsor_vault_allocation_rows(",
                    "pub(crate) fn fee_sponsor_revision_safe_activation_height(")
            + item(world, "    impl Execute for nexus::ActivateFeeSponsorProgramRevision {")
            + declaration(state, "        let now_h = sb._curr_block.height().get();")
            + span(state, "        let due_fee_sponsor_programs: Vec<_> = wtx",
                   "        let _expired_manifests =")
        ),
        # Resolve the signed program, revision, and exact beneficiary/route
        # again against the current world when charging each component.
        "eligibility": items(ex, "struct ResolvedSponsorProgram {", "fn resolve_fee_sponsor_program("),
        # A direct manifest registration is a native instruction. It carries
        # its registry wire id and no transfer-asset selector.
        "registration": (
            items(src["isi"], "macro_rules! impl_direct_instruction_box {",
                  "pub fn instruction_wire_id(", "fn instruction_encoding_entry(")
            + declaration(src["isi"], "impl_direct_instruction_box!(crate::isi::sorafs::RegisterPinManifest);")
            + items(src["wire"], "macro_rules! built_in_wire_id_with_scope {",
                    "macro_rules! built_in_wire_id {", "pub(super) fn register_all(")
            + declaration(src["wire"], "    built_in_wire_id!(sorafs::RegisterPinManifest =>")
            + item(src["recognition"], "pub(crate) fn multisig_instruction_attempt(")
        ),
        "operations": (
            items(ex, "enum FeeSponsorOperation {", "fn fee_sponsor_asset_transfer_definition_id(",
                  "fn fee_sponsor_instruction_operation(", "fn fee_sponsor_operations(",
                  "fn fee_sponsor_selector_matches_operation(", "fn validate_fee_sponsor_rules(")
            + items(src["multisig"], "impl RuleContext {", "fn instruction_at(",
                    "fn decode_multisig(", "pub(super) fn selector_matches(")
        ),
        # Admission aggregates the quoted charges per asset. Settlement
        # passes a singleton and increments the shared windows immediately.
        "capacity": items(ex, "pub struct FeeSponsorCapacity {", "fn counter_spent(",
                          "fn remaining_capacity(", "fn evaluate_fee_sponsor_capacity("),
        # A queue hold uses the quote's remaining capacities. It does not
        # change the ledger or replace live settlement checks.
        "queue": items(src["queue"], "enum FeeReservationAssetSource {", "struct FeeAdmissionReservation {",
                       "fn sponsored_charge_totals(", "fn relay_lease_reservation_maps(",
                       "impl<K: Ord + Clone> LiveFeeTotals<K> {", "struct FeeAdmissionReservationStore {",
                       "struct LiveFeeHold {", "impl LiveFeeHold {", "impl FeeAdmissionReservationStore {",
                       "    fn recheck_external_nexus_fee_admission(\n        &self,\n        tx: &AcceptedTransaction<'static>,\n        world:",
                       "    fn fee_admission_reservation_from_quote("),
        "debit": (
            items(ex, "    fn increment_fee_sponsor_counter(", "    fn debit_fee_sponsor_program(")
            + span(state, "        self.fee_sponsor_programs.apply();", "        self.ram_lfe_program_policies.apply();")
        ),
        # Pin the test-only gates separately from the retained charge path.
        # A test constructor or local relay exercise cannot authorize a fee.
        "custody": (
            items(ex, "pub(crate) struct VerifiedFeeSponsorCharge {", "impl VerifiedFeeSponsorCharge {")
            + span(ex, "    #[cfg(test)]\n    fn consume_fee_sponsor_relay_lease(",
                   "    fn increment_fee_sponsor_counter(")
            + items(asset, "    fn canonical_numeric_movement_binding<",
                    "    pub(crate) fn execute_verified_fee_sponsor_charge(")
        ),
        "physical": items(asset, "        fn retained(", "    fn ensure_resolved_numeric_asset_transfer_policies(",
                          "    struct FeeSponsorBurnQuantityOwner {", "    fn execute_checked_numeric_asset_burn("),
        # Ordinary funding and withdrawal are distinct from settlement.
        # A withdrawal also checks live relay allocations against the remainder.
        "backing": (
            items(world, "    fn fee_sponsor_asset_scope(",
                  "    impl Execute for nexus::FundFeeSponsorProgram {",
                  "    fn ensure_fee_sponsor_withdrawal_authority(",
                  "    fn decode_verified_fee_sponsor_vault_allocation_state(",
                  "    fn fee_sponsor_vault_allocation_usage(",
                  "    fn locked_fee_sponsor_vault_capacity(",
                  "    impl Execute for nexus::WithdrawFeeSponsorProgram {",
                  "    pub(in crate::smartcontracts::isi) struct VerifiedFeeSponsorVaultWithdrawal {",
                  "    impl VerifiedFeeSponsorVaultWithdrawal {")
            + item(asset, "    pub(in crate::smartcontracts::isi) fn execute_verified_fee_sponsor_vault_withdrawal(")
        ),
        **vault_sections(src),
    }


def check(src: dict[str, str]) -> None:
    rejection.check(src)
    blocks = sections(src)
    if blocks.keys() != REVIEWED.keys():
        raise ValueError("review sponsor fee source coverage")
    for name, block in blocks.items():
        if sha256(block.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review Iroha sponsor fees in {name}")


if __name__ == "__main__":
    check(sources(Path(sys.argv[1])))
    print("Reviewed direct sponsor-program admission and settlement sources match")
