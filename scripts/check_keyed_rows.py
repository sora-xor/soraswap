#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pin the native keyed State witness readers and their execution identities.

A certified Global block and independently selected schema are trusted inputs.
These source checks detect drift, without authenticating an endpoint, granting
row access, or equating the execution tree to the published tree.
"""

import argparse
import re
from hashlib import sha256
from pathlib import Path

import check_emission
from check_exact_pips import functions, single

MODEL = "iroha_data_model/src"
STATE = "iroha_core/src/state"
REGISTRY = f"{STATE}/authority_registry"
CHAIN = "iroha_core/src/sumeragi/certified_chain"
FILES = {
    "rows": f"{MODEL}/sumeragi_finality/keyed_rows.rs",
    "point": f"{MODEL}/sumeragi_finality/keyed_state.rs",
    "range": f"{MODEL}/sumeragi_finality/keyed_state/range.rs",
    "schema": f"{MODEL}/sumeragi_finality/keyed_schema.rs",
    "block": f"{MODEL}/sumeragi_finality.rs",
    "query": f"{MODEL}/query/mod.rs",
    "payload": f"{MODEL}/block/payload.rs",
    "outputs": f"{MODEL}/block/execution_output.rs",
    "c10": f"{MODEL}/block/execution_output/c10.rs",
    "world": f"{REGISTRY}/world.rs",
    "stream": f"{REGISTRY}/complete/original_stream.rs",
    "image": f"{REGISTRY}/complete/original_stream/keyed.rs",
    "provider": f"{STATE}/keyed_state.rs",
    "recovery": f"{STATE}/keyed_state/recovery.rs",
    "chain": f"{CHAIN}.rs",
    "certificate": f"{CHAIN}/state_certificate.rs",
    "resume": f"{CHAIN}/taira_resume.rs",
    "journal_pins": "iroha_core/src/kura/taira_history.rs",
    "boundary": f"{MODEL}/sumeragi_finality/taira_history/boundary.rs",
    "path": "iroha_model_base/src/state_path.rs",
    "codec": "norito/src/lib.rs",
    "norito": "norito/src/core.rs",
    "frames": "norito/src/core/encode_frames.rs",
    "prepaid": "norito/src/core/prepaid_validation.rs",
    "numeric": "iroha_primitives/src/numeric.rs",
    "owned": f"{MODEL}/common/mod.rs",
    "asset": f"{MODEL}/asset/value.rs",
    "definition": f"{MODEL}/asset/definition.rs",
    "signed": f"{MODEL}/transaction/signed.rs",
    "execution": f"{MODEL}/sumeragi_finality/commitment.rs",
    "merkle": "iroha_crypto/src/merkle.rs",
    "hash": "iroha_crypto/src/hash.rs",
    "events": f"{MODEL}/events/mod.rs",
    "data": f"{MODEL}/events/data/events.rs",
    "time": f"{MODEL}/events/time.rs",
    "ids": f"{MODEL}/asset/id.rs",
    "account": f"{MODEL}/account.rs",
    "account_id": f"{MODEL}/account/commitment.rs",
    "protocol_domains": f"{MODEL}/account/protocol_domains.rs",
    "contract": f"{MODEL}/smart_contract.rs",
    "host": "iroha_core/src/smartcontracts/ivm/host.rs",
    "domain": "iroha_model_base/src/domain.rs",
    "commitment": "iroha_core/src/sumeragi/commitment.rs",
    "state": f"{STATE}.rs",
    "quantity": f"{STATE}/fastpq_quantity_capture.rs",
    "movement": "iroha_core/src/smartcontracts/isi/asset.rs",
    "registration": "iroha_core/src/smartcontracts/isi/domain/asset_alias_scope.rs",
    "axt": f"{MODEL}/nexus/axt.rs",
    "network": f"{MODEL}/id.rs",
    "address": f"{MODEL}/account/address.rs",
    "topology": "iroha_model_base/src/topology.rs",
    "statements": f"{MODEL}/fastpq/source_statement.rs",
    "archive": f"{MODEL}/fastpq/source_archive.rs",
    "effects": f"{MODEL}/fastpq/execution_effect.rs",
    "effect_digest": f"{MODEL}/fastpq/execution_effect/commitment.rs",
    "witness_key": f"{MODEL}/execution_witness.rs",
    "inventory": f"{STATE}/fastpq_source_inventory.rs",
    "seal": f"{STATE}/output_seal.rs",
    "call": f"{STATE}/output_network.rs",
    "quantity_storage": f"{STATE}/fastpq_quantity_storage.rs",
    "write_plan": f"{STATE}/fastpq_quantity_write_plan.rs",
    "quantity_archive": f"{STATE}/fastpq_quantity_archive.rs",
    "ordered": f"{STATE}/fastpq_quantity_capture/ordered.rs",
    "journal": f"{STATE}/fastpq_quantity_capture/commitment_journal.rs",
    "finalized": f"{STATE}/fastpq_quantity_capture/commitment_journal/finalized_source.rs",
    "witness": f"{STATE}/fastpq_quantity_capture/commitment_journal/finalized_source/witness.rs",
    "lifecycle": "iroha_core/src/smartcontracts/code.rs",
    "lifecycle_world": "iroha_core/src/smartcontracts/isi/world.rs",
    "source_context": "iroha_core/src/fastpq/source_context.rs",
    "digests": "iroha_core/src/fastpq/mod.rs",
    "accounts": "iroha_core/src/fastpq/transfer_digest_plan/accounts.rs",
    "authority": f"{MODEL}/block/proofs.rs",
    "authorization": "iroha_core/src/smartcontracts/isi/asset/quantity_authorization.rs",
    "executable": f"{MODEL}/transaction/executable.rs",
    "roles": f"{MODEL}/role.rs",
    "permission": f"{MODEL}/permission.rs",
    "manifest": f"{MODEL}/ivm_c10/manifest.rs",
    "publisher": f"{MODEL}/ivm_c10/manifest/signing.rs",
    "catalog": "iroha_core/src/smartcontracts/code/registered_manifest.rs",
    "executor": "iroha_core/src/executor.rs",
    "entry": "iroha_core/src/executor_initial_permission_authority.rs",
    "nested": "iroha_core/src/smartcontracts/ivm/host/contract_calls.rs",
    "tokens": "iroha_executor_data_model/src/permission.rs",
    "token_codec": "iroha_executor_data_model_derive/src/permission.rs",
}
REVIEWED = {
    "adapter": "2724d36f9bb7a0da5ff315d2678caa5eb07a12447836a630144768d7d0b51206",
    "export_reader": "2c7a4ac3245785173512d3a31763e9d69b5ea32c926aa3440f81ab85c2f88930",
    "lifecycle_reader": "ddd0f4cac76c06d6b2e1d46ace3a98edc464d20bfb4a4f36235a6c1d5da04220",
    "seed_sites": "60a295f3bb0b366676ab252634e0d18a348ea059d3598b151cd44589dd384cb7",
    "lifecycle_state": "780af554c502a87c4a7bcc8859a8bad23b85473b19b6a16cf8d3ca8b73b73d1b",
    "grant_reader": "d2ea6bbec22e58afe56771bc67b8849b9fa667489b58df776071117c932fc0e3",
    "grant_identity": "6c250342edaae9645909df438312ec8ed0505d9874efa1c8289a5be59aa9a63f",
    "grant_manifest": "b8e21e57db81062ac5a515e0a681ac55abf8fe574e12519852a70ade485f3c56",
    "grant_entry": "2b1bfba66918bc3cd62d0b5dc91cc2222d346d5be8ed901e7a5d39d23195c533",
    "grant_apply": "448ecb514db6363e8bf1ed265b52dde3e842d8dbde1c389831a3825f0823766c",
    "grant_tokens": "f14b4b2c9cb1b4278281bae94aaa027baebd190b238038ea2a689d4a1d34b993",
    "signature": "5de74b9d3109ab1f533c18ad01db4d7f345c3614826717406cabde90d31e5338",
    "effect_reader": "8068afe6225e0f44f47ad7186af701fc74b66755079f196894353d3285de4f05",
    "purpose_reader": "900b2adf1e15704947f61f69b5441f6fb3322a54fe8d1fbf765435503d7ce11c",
    "purpose_scope": "7c3d9dd5773a84bf3cb6b7dcfbe9f38780abc9e86f65330c1150f65256b3b571",
    "purpose_groups": "35b1b883bd9f1b92f8313a2c63295b909c5aa2369bcd24f641aa5befb1ed2234",
    "purpose_frames": "21ace92823cad11a19c82850fcb01173cb9a9b16a688453949182f150bf55dd6",
    "effect_subject": "c66f5b1486caa41690d2c1bdd3789a9ac1939fb3ee4d26bd8d4d648d0d2abf8c",
    "effect_frame": "f1d9ff2f1a0bab59c2595e018e0ac162d765c14c8599def1cd9f7a828a705d58",
    "incarnation": "0355eace15ab408a33372db57eb13a38c51df9b5d3e6fe9b8a53d37940380c46",
    "effect_registration": "b7011c3add97173a3ec7f850d713b1aaea9f01ca14b7545883215bfbc676ec46",
    "effect_identity": "b377880c7e4b1be3aed1d447defae6ab731ccdb13314666c56a29a37a0e04bf2",
    "effect_archive": "66045e384971738061387a562082726ecbd0c537626035e75a5383e8bd9b7058",
    "effect_digest": "0ea20fbafb508e2e64892fb3c100277bfb5f93b2fba3da514077d9227c429ca8",
    "effect_capture": "4bd7e30169494e7465bc78f38560ef532ae60d9944fef6c4df302e304a6a8d15",
    "effect_writes": "86b52e9a22ec895d7158575a4e6c17af45b3a6f85eace04dd973a0ef77fb2968",
    "effect_authority": "d357abb8394a7fa01a28f12f5e59fba4623a7c5cc703dd7f9e831728464133f1",
    "effect_inventory": "787680e5b19662d7e9dd378967c9cd598a9be68536a9ddea76a81370b8622528",
    "effect_witness": "4b3601e1e0601c3bf743819bb0993f429297ccc4df6d256dba3539b58d3d386b",
    "event_reader": "f99e81e53e7241c61e74ac2d05c229285ee01a7c80b61e3d22b2d3c0f2b47de7",
    "event_commitment": "c5b60369cfa613af304b55b99480a53996bfcb5168cc05b41786d0cea1af5184",
    "event_tree": "dc54b3b5c4d3775ace226ffbe8064aba17c28715823e26044f79ad1272898c02",
    "event_types": "07563835b274f9fbaadcdf5a36128ad25e37df75d98ba2dadfd2ca90ac6875e4",
    "event_fields": "453d9177a2e69977688cbe5ce2ba859f607240a3fa290723c6fa1d01477ca094",
    "event_capture": "72a34f201ba32190718e9f806a802a983b0a65bbb741d9d1c465732c54b5e4f1",
    "event_transfer": "24f2ef45218a30e0923fbc32eb5712e3200d14bd7f09c0168aa2d7b9d738b598",
    "event_supply": "7d607bb771003746e6c07d63bcbf8229c5a1247d03a06c593e56cc181dedcfef",
    "signed_cut": "b65ee29f39f463b550881fc4ce7d15f887b23a23543a4965eaf8dd9912d7a517",
    "quantities": "a33d55a24caa08e290c0c81325ba1ca6e5177f4c69d0030b6135312823819bb5",
    "definition": "6d7d14aba438c18121c353b967aa760df18b1024eeaba2bb589f5781a9743ca4",
    "rows": "efd61b60b1176b47d50e9b1337fb6e0f0511d8cf25929cea5889b612f6f0f7f0",
    "point": "562e0171aa3e59d417fb7263b0a0f7a8e6483bddecad691e7708a5a1dcf6ca4e",
    "range": "9e65b8730849a3dea378b47fe844d9a2a3d227e115bc69065e6905b7787282c0",
    "schema": "39d9c405e621e22e48c3aae604631abdcb6955970c9e0f7ce5b0eeea1505ffb3",
    "transaction": "1d632faf7907b6d1c270a2a5df35abc7e8e3987ca3654991af9f91e71d29969a",
    "output": "93e19e19a8321c3aaff74a6f502560f6a0d49f5798d498fd7bb8e36ae7abf512",
    "tables": "2ca3fbca6d59f43bac40c0538be84f0de5a3b66a1e46f10ff004d7c1d513afa1",
    "capture": "1d69079b9bc9260b7d70981fb0a6f751efecfc0360cb3f0cb5f3e842f78c605b",
    "provider": "3e85acc42cfbf6944df7c9471bcf157f002d32df85c54d6c24ae9aa612770107",
    "recovery": "9df9cf42131a04903da5e76a25ba8cbe009de496449412c958366f7fcaef33e4",
    "bare": "6f8f4cda6549bdd79852ecee890ed5413c34799000ddda406facabde0f119eb8",
}


def _grant_sources(load, world: str, contract: str, lifecycle: str, host: str) -> dict[str, str]:
    """Pin the original deployment, registered manifest and per-step grant semantics."""
    executor, entry, catalog = load("executor"), load("entry"), load("catalog")
    snapshot = single(executor, r"^impl ContractEntrypointAuthorizationSnapshot \{.*?^\}$")
    return {
        "grant_reader": Path(__file__).with_name("keyed_grants.rs").read_text(encoding="utf-8"),
        "grant_identity": "\n".join([
            *functions(contract, "contract_code_hash"),
            single(contract, r"^pub const CONTRACT_CODE_HASH_DOMAIN: [^\n]+;$"),
            single(contract, r"^    pub struct ContractLifecycleControlV1 \{.*?^\}$"),
            single(contract, r"^impl ContractLifecycleControlV1 \{.*?^\}$"),
            *functions(lifecycle, "fetch_bound_contract_identity ensure_contract_execution_allowed "
                       "validate_contract_lifecycle_call ensure_contract_entrypoint_lifecycle"),
            *(single(world, rf"^    {table}: Storage<[^\n]+\n        Role::[^\n]+;$")
              for table in ("accounts", "contract_aliases", "contract_alias_bindings", "roles",
                            "account_roles", "account_permissions", "contract_instances",
                            "contract_subject_bindings", "contract_manifests", "contract_code",
                            "c10_contract_manifests", "c10_contract_profiles")),
        ]),
        "grant_manifest": "\n".join([
            *(single(load("manifest"), rf"^pub struct {name} \{{.*?^\}}$")
              for name in ("ContractManifestC10V1", "EntrypointDescriptorC10V1")),
            single(load("publisher"), r"^#\[norito_schema\(name = .*?SignaturePayloadC10V1.*?"
                   r"^    pub fn signature_payload_bytes\(.*?^    \}$"),
            *functions(catalog, "get captured_c10 permissions authorization", methods=True),
            *(single(contract, rf"^    pub enum {name} \{{.*?^    \}}$")
              for name in ("EntryPointKind", "ContractPermissionScopeV1", "EntrypointAuthorizationV1")),
            *functions(contract, "validate_contract_permission_table", methods=True),
            single(contract, r"^        pub fn is_valid_for\(.*?^        \}$"),
        ]),
        "grant_entry": "\n".join([
            single(load("executable"), r"^    pub struct ContractInvocation \{.*?^    \}$"),
            single(executor, r"^        if transaction\.authority\(\) != authority \{.*?^        \}$"),
            *functions(executor, "resolve_contract_invocation", methods=True),
            *functions(executor, "ensure_contract_invocation_code_hash resolve_prepared_contract_entrypoint "
                       "nested_contract_entrypoint_authorization parse_prepared_contract_invocation_execution_context"),
            single(executor, r"^    pub\(crate\) fn execute_resolved_contract_invocation\(.*?"
                   r"^        host\.set_contract_entrypoint_authorization\(Some\(entrypoint_authorization\)\);$"),
            single(load("nested"), r"^    pub\(super\) fn handle_call_contract\(.*?^    \}$"),
            *functions(entry, "authorize_prepared_contract_selector enforce_named_contract_entrypoint_authorization "
                       "current_contract_authorization_manifest retained_contract_authorization_manifest"),
        ]),
        "grant_apply": "\n".join([
            single(executor, r"^pub struct ContractRuntimeExecutionContext \{.*?^\}$"),
            single(executor, r"^pub\(crate\) struct ContractEntrypointAuthorizationSnapshot \{.*?^\}$"),
            *functions(snapshot, "new with_parent descends_from is_root validate_chain_structure validate "
                       "validate_at_height validate_execution_allowed validate_live validate_for_authority "
                       "validate_for_authority_at_height", methods=True),
            *functions(host, "set_contract_runtime_context set_contract_entrypoint_authorization "
                       "apply_to_transaction_with_lifecycle", methods=True),
        ]),
        "grant_tokens": "\n".join([
            single(load("permission"), r"^pub type Permissions = .*?^impl Permission \{.*?^\}$"),
            # Exact transfer and burn payloads include the asset key's scope.
            single(load("ids"), r"^impl norito::json::FastJsonWrite for AssetId \{.*?^\}$"),
            single(load("roles"), r"^    pub struct Role \{.*?^    \}$"),
            single(load("roles"), r"^pub struct RoleIdWithOwner \{.*?^\}$"),
            *(single(load("tokens"), rf"^        pub struct {name} \{{.*?^        \}}$")
              for name in ("CanUseContractPermission", "CanTransferAsset", "CanBurnAsset")),
            load("token_codec"),
            *functions(executor, "authority_has_borrowed_permission read_permission_payload "
                       "authority_has_permission authority_has_direct_permission"),
            *functions(entry, "can_burn_asset_initial can_mint_asset"),
        ]),
    }


def _purpose_sources(load, state: str, core: str, movement: str, host: str, authorization: str) -> dict[str, str]:
    """Review the ordinary handlers and the owned and borrowed frame encoders."""
    frames = load("frames")
    batch = single(movement, r"^    impl PreparedNumericAssetMovementBatch \{.*?^    \}$")
    return {
        "purpose_reader": Path(__file__).with_name("keyed_purposes.rs").read_text(encoding="utf-8"),
        # Select an exact physical key before building the binding. Native
        # events can retain the caller's original unqualified identifiers.
        "purpose_scope": "\n".join([
            *functions(host, "transfer_scope_for_policy"),
            *(single(host, rf"^                ivm::syscalls::SYSCALL_{name} => \{{.*?^                \}}$")
              for name in ("TRANSFER_ASSET_SCOPED", "MINT_ASSET", "BURN_ASSET")),
            *functions(state, "resolve_asset_id_for_current_scope resolve_asset_id_for_scope_hint "
                       "resolve_asset_scope_for_hint", methods=True),
            *functions(movement, "ensure_numeric_asset_transfer_policies_with_scope "
                       "transfer_source_dataspace_hint transfer_destination_dataspace_hint "
                       "transfer_destination_dataspace_for_source resolve_numeric_asset_transfer_scope",
                       methods=True),
            single(movement, r"^    pub\(in crate::smartcontracts::isi\) fn "
                   r"ensure_user_numeric_asset_source_authority\(.*?^    \}$"),
        ]),
        # The atomic batch uses one binding over all ordered resolved legs.
        # Independent mode retains a singleton binding per applied leg.
        "purpose_groups": "\n".join([
            single(movement, r"^    impl Execute for TransferAssetBatch \{.*?^    \}$"),
            *(single(batch, rf"^        fn {name}\(.*?^        \}}$")
              for name in ("prepare_user", "aggregate", "apply")),
            single(movement, r"^    impl PreparedNumericTransferPlan \{.*?^    \}$"),
            # Skipping the outbound update is safe only if an empty control
            # store always means that the account has no control metadata.
            *functions(movement, "load_asset_transfer_control_store_with_world "
                       "load_asset_transfer_control_store active_control_record "
                       "prepare_outbound_asset_transfer_control_update", methods=True),
        ]),
        # The runtime streams projections of the owned canonical types.
        # Keep their nominal root schemas, delimiters and native oracles.
        "purpose_frames": "\n".join([
            single(authorization, r'^#\[norito_schema\(\n    name = "iroha_core::quantity_authorization::'
                   r'SupplyFrame",.*?^pub\(super\) struct SupplyFrame<.*?^\}$'),
            single(movement, r"^        fn quantity_authorization_context_owned_reference\(.*?^        \}$"),
            *functions(authorization, "streamed_supply_hash_retains_exact_frame_hash_and_quota_boundary "
                       "streamed_movement_hash_matches_original_owned_oracle_across_purposes_and_limits",
                       methods=True),
            *functions(load("codec"), "encode_canonical encode_canonical_with_prefix canonical_frame_len"),
            *functions(core, "write_element_sequence payload_padding_for to_bytes_in_with_prefix "
                       "try_canonical_frame_into_scratch write_canonical_to_writer"),
            *functions(core, "for_layout_code set_layout_code", methods=True),
            single(core, r"^    fn write\(&self, mut w: impl Write\).*?^    \}$"),
            single(core, r"^        impl<\$\( \$name: SerializePayload .*?SerializePayload for \( "
                   r"\$\( \$name, \)\+ \) \{.*?^        \}$"),
            single(frames, r"^pub\(super\) fn write_typed_payload_frame<.*?"
                   r"^pub\(super\) fn write_typed_payload_frame_with_prefix<.*?^\}$"),
            *functions(frames, "write_typed_payload_frame_with_identity_and_prefix measure_prefixed_frame "
                       "measure_payload write_measured_frame"),
            single(frames, r"^impl<P: SerializePayload \+ \?Sized> PayloadPass for &P \{.*?^\}$"),
        ]),
    }


def _effect_sources(load, state: str, world: str, ids: str, core: str) -> dict[str, str]:
    """Pin the D7 archive verifier, consensus capture and separate registration path."""
    signed = load("signed")
    statements = load("statements")
    effects = load("effects")
    key = load("witness_key")
    quantity = load("quantity")
    storage = load("quantity_storage")
    plan = load("write_plan")
    archive = load("quantity_archive")
    ordered = load("ordered")
    accounts = load("accounts")
    authorization = load("authorization")
    contract = load("contract")
    account_id = load("account_id")
    host = load("host")
    lifecycle = load("lifecycle")
    movement = load("movement")
    journal = load("journal")
    inventory = load("inventory")
    finalized = load("finalized")
    witness = load("witness")
    return {
        "effect_reader": Path(__file__).with_name("keyed_effects.rs").read_text(encoding="utf-8"),
        **_grant_sources(load, world, contract, lifecycle, host),
        **_purpose_sources(load, state, core, movement, host, authorization),
        "incarnation": "\n".join([
            single(load("axt"), r"^pub const AXT_ASSET_INCARNATION_DOMAIN_V1: .*?"
                   r"^impl AxtAssetIncarnationV1 \{.*?^\}$"),
            single(world, r"^    axt_asset_incarnations: Storage<[^\n]+\n"
                   r"        Role::Canonical\([^\n]+;$"),
            single(load("network"), r"^        pub fn as_bytes\(&self\) -> "
                   r"&\[u8; iroha_crypto::Hash::LENGTH\] \{.*?^        \}$"),
            single(ids, r"^    pub struct AssetDefinitionId \{.*?^    \}$"),
            *functions(ids, "with_scope", methods=True),
            *(single(load("topology"), rf"^pub struct {name}\([^\n]+;$")
              for name in ("LaneId", "DataSpaceId")),
        ]),
        # Registration starts at zero supply, so no quantity effect can establish it.
        # Contract lifecycle transitions consume the same per-call ordinal.
        "effect_registration": "\n".join([
            *functions(quantity, "register_quantity_definition", methods=True),
            *functions(state, "register_empty_asset_definition_entry next_lifecycle_transition_seed "
                       "direct_execution_identity", methods=True),
            single(state, r"^            lifecycle_transition_ordinal: 0,$"),
            single(storage, r"^    pub\(super\) fn register_empty_definition\(.*?^    \}$"),
            *functions(lifecycle, "new_pending_contract_lifecycle"),
        ]),
        "effect_identity": "\n".join([
            *functions(load("call"), "bind_source require_source"),
            single(signed, r"^    pub fn hash\(&self\) -> HashOf<Self> \{\n        match self \{\n"
                   r"            Self::External\(transaction\) => .*?^    \}$"),
            *functions(signed, "execution_call_hash expect_entrypoint_hash memoized_entrypoint_hash "
                       "compute_entrypoint_hash", methods=True),
            single(signed, r"^    pub fn hash_as_entrypoint\(&self\) -> HashOf<TransactionEntrypoint> \{\n"
                   r"        #\[cfg.*?^    \}$"),
            single(signed, r"^struct ExternalEntrypointRef<'a>.*?"
                   r"^impl norito::core::SerializePayload for ExternalEntrypointRef<'_> \{.*?^\}$"),
        ]),
        # The verified ordinary-write root opens a fixed D7 manifest. Its entry
        # digest covers empty calls too, while its leaves cover nonempty tapes.
        "effect_archive": "\n".join([
            single(load("archive"), r"^pub const FASTPQ_ORDINARY_SOURCE_STATEMENT_ARCHIVE_VERSION_V1: .*?"
                   r"^pub fn verify_fastpq_ordinary_source_statement_archive_v1\(.*?^\}$"),
            single(statements, r'^#\[norito_schema\(\n    name = "iroha_data_model::fastpq::'
                   r'source_statement::FastpqSourceStatementContextV1",.*?'
                   r"^pub struct FastpqOrdinarySourceStatementManifestV1 \{.*?^\}$"),
            single(statements, r"^pub fn fastpq_ordinary_source_statement_empty_root_v1\(.*?"
                   r"^pub fn verify_fastpq_ordinary_source_statement_manifest_write_v1\(.*?^\}$"),
            single(key, r"^    FastpqOrdinarySourceStatements = 0xD7,$"),
            single(key, r"^const fn tagged_fixed_key<.*?^\}$"),
            single(key, r"^pub const FASTPQ_ORDINARY_SOURCE_STATEMENTS_WITNESS_KEY_V1: .*?^\);$"),
            # A worker may hash part of the root. It must encode the same
            # canonical leaves, outside any scope that could change or refuse them.
            single(load("merkle"), r"^    pub const fn new\(root: HashOf<MerkleTree<T>>, "
                   r"leaf_count: NonZeroU64\) -> Self \{.*?^    \}$"),
            single(load("merkle"), r"^    pub const fn root\(&self\) -> &HashOf<MerkleTree<T>> \{.*?^    \}$"),
            *functions(core, "at_encode_value_root unmetered_encode_root max_archive_len effective_decode_flags"),
            *functions(load("prepaid"), "prepaid_validation_active"),
            *functions(load("address"), "chain_discriminant"),
            single(load("address"), r"^impl ChainDiscriminantGuard \{.*?"
                   r"^impl Drop for ChainDiscriminantGuard \{.*?^\}$"),
        ]),
        "effect_digest": "\n".join([
            single(effects, r'^#\[norito_schema\(name = "iroha_data_model::fastpq::FastpqExecutionAssetV1".*?'
                   r"^pub struct FastpqExecutionEffectsV1 \{.*?^\}$"),
            *functions(effects, "execution_effects_digest_v1 canonical_effect_digest immutable_effect_digest"),
            single(load("effect_digest"), r"^pub struct FastpqExecutionAssetRefV1.*?"
                   r"^impl FastpqExecutionEffectCommitmentV1 \{.*?^\}$"),
        ]),
        "effect_capture": "\n".join([
            *functions(quantity, "quantity_kind_arithmetic_matches quantity_kind_matches_live_lifecycle "
                       "quantity_balance_input quantity_projection quantity_expected_state "
                       "quantity_pre_state_matches quantity_post_state_matches prepare_quantity_candidate_inputs "
                       "prepare_quantity_archive_inputs quantity_post_checks "
                       "apply_with_quantity_candidate apply_with_quantity_transfer_candidate "
                       "prepare_quantity_supply_candidate", methods=True),
            single(quantity, r"^impl QuantityLifecycleOrder \{.*?^\}$"),
            single(plan, r"^    pub\(super\) fn retires\(.*?^    \}$"),
            single(archive, r"^    pub\(super\) fn commitment_input\(.*?^    \}$"),
            # Both rollback levels come from one lookup of the entry hash.
            single(archive, r"^pub\(super\) struct QuantityInsert<.*?^\}$"),
            *functions(archive, "rows position probe", methods=True),
            *(single(archive, rf"^    pub\(super\) fn {name}[<(].*?^    \}}$")
              for name in ("get", "prepare_insert", "merged_len")),
            # A prediction replaces hashing only when every input agrees. Keep
            # the templates that were hashed next to the rows compared later.
            single(ordered, r"^type Templates = .*?^struct Resolved \{.*?^\}$"),
            single(ordered, r"^struct Payment \{.*?^impl Payment \{.*?^\}$"),
            single(ordered, r"^pub\(super\) struct Window \{.*?^impl StateBlock<'_> \{.*?^\}$"),
            single(journal, r"^impl QuantityCommitmentJournal \{.*?^\}$"),
            single(journal, r"^impl PreparedQuantityJournal \{.*?^\}$"),
        ]),
        # The two self-transfer observations correspond to one net write.
        # A partial plan or an untyped lease cannot justify Complete coverage.
        "effect_writes": "\n".join([
            single(quantity, r"^    pub\(super\) fn observe\(.*?^    \}$"),
            single(quantity, r"^    pub\(super\) fn observe_quantity_block_journals\(.*?^    \}$"),
            single(plan, r"^impl<K, Q> QuantityWritePermit<.*?"
                   r"^impl<K: Ord, Q: Eq> QuantityWritePlan<K, Q> \{.*?^\}$"),
            *functions(plan, "visit_ports"),
            *(single(plan, rf"^    pub\(super\) fn {name}\(.*?^    \}}$")
              for name in ("consume_balance", "consume_supply")),
            *(single(storage, rf"^    pub\(super\) fn {name}\(.*?^    \}}$")
              for name in ("replace_present_balance", "write_balance", "write_supply")),
            *functions(storage, "apply_balance get_mut insert remove", methods=True),
        ]),
        # Protocol account bytes identify the active frame's contract subject.
        # The caller independently selects the expected address and frame.
        "effect_subject": "\n".join([
            single(contract, r"^pub const CONTRACT_ADDRESS_HRP: .*?"
                   r"^const CONTRACT_ADDRESS_PAYLOAD_LEN_V1: [^\n]+;$"),
            *functions(contract, "derive subject_id as_str", methods=True),
            single(load("protocol_domains"), r"^pub const CONTRACT_SUBJECT: ProtocolDomain = .*?^\);$"),
            *functions(load("account"), "protocol", methods=True),
            single(account_id, r"^pub const ACCOUNT_ID_LEN: .*?^pub const ACCOUNT_ID_NORM_VERSION: [^\n]+;$"),
            single(account_id, r"^const HEADER_VERSION: [^\n]+;$"),
            single(account_id, r"^pub enum AccountClass \{.*?^    pub const fn header\(self\).*?^    \}$"),
            single(account_id, r"^struct DigestSink\(.*?^impl PreimageSink for DigestSink \{.*?^\}$"),
            *functions(account_id, "protocol assemble", methods=True),
            *functions(account_id, "write_protocol write_frame"),
            single(load("codec"), r"^    pub trait Encode: SerializePayload .*?"
                   r"^    impl<T: SerializePayload \+ Sized> Encode for T \{\}$"),
        ]),
        "effect_frame": "\n".join([
            *functions(lifecycle, "validate_for", methods=True),
            *functions(lifecycle, "fetch_bound_contract_subject bound_contract_subject_from_world "
                       "borrow_bound_contract_subject_from_world try_borrow_bound_contract_subject_from_world"),
            *functions(host, "effect_authority enqueue_priced_instruction validate_queued_authorization "
                       "validate_effect_authorization", methods=True),
            single(host, r"^        let root_authorization = self\.entrypoint_authorization\.as_ref\(\);.*?"
                   r"^            Self::validate_queued_authorization\(&tx\.world, queued\).*?^        \}$"),
            single(movement, r"^        fn transaction_user\(.*?^        \}$"),
        ]),
        # The committed digests identify their inputs. Actual permission to
        # perform each operation is a separate obligation.
        "effect_authority": "\n".join([
            *functions(load("authority"), "fastpq_authority_digest_v1"),
            single(load("digests"), r"^pub use [^\n]+::fastpq_authority_digest_v1 as authority_digest;$"),
            # The row is mutable only to hold a payment prefix. Its account and
            # digest stay as inserted.
            single(accounts, r"^pub\(super\) struct TransferPrefix \{.*?^struct AccountRow \{.*?^\}$"),
            single(accounts, r"^impl Accounts \{.*?^\}$"),
            *functions(accounts, "authority_digest", methods=True),
            *(single(movement, rf"^        fn {name}[<(].*?^        \}}$")
              for name in ("quantity_authorization_context_inputs", "quantity_authorization_context_stream",
                           "transfer_authorization_digest", "apply_with_quantity_candidate")),
            *functions(movement, "supply_frame_digest apply_with_supply_quantity_candidate", methods=True),
            single(authorization, r"^struct PayloadRef<.*?^impl SerializePayload for SupplyBinding<.*?^\}$"),
            single(authorization, r"^pub\(super\) struct SupplyFrame<.*?"
                   r"^impl SerializePayload for SupplyFrame<.*?^\}$"),
            single(authorization, r"^pub\(super\) fn write_delimited_frame<.*?"
                   r"^fn frame_context_stream<.*?^\}$"),
        ]),
        "effect_inventory": "\n".join([
            single(load("seal"), r"^            let tx_set = proposal\n"
                   r"                \.ordered_transaction_digest\(\).*?"
                   r"^                    state\.finalize_owned_fastpq_source_inventory_with_pending"
                   r"\(&sources, pending\)\?;$"),
            single(inventory, r"^    pub\(super\) fn finalize_owned_fastpq_source_inventory_with_pending\(.*?^    \}$"),
            *functions(inventory, "validate_owned_fastpq_sources build_owned_fastpq_source_inventory",
                       methods=True),
            *functions(load("source_context"), "capture_transcript", methods=True),
        ]),
        "effect_witness": "\n".join([
            single(witness, r"^    execution_witness::FASTPQ_ORDINARY_SOURCE_STATEMENTS_WITNESS_KEY_V1 as KEY,$"),
            single(finalized, r"^impl StatementProjection<'_> \{.*?^\}$"),
            single(finalized, r"^impl FinalizedQuantitySource \{.*?^\}$"),
            single(finalized, r"^    pub\(in crate::state\) fn retain_finalized_quantity_source\(.*?^    \}$"),
            single(witness, r"^    pub\(in crate::state\) fn retain_quantity_source_witness<.*?^    \}$"),
            *functions(witness, "verify_source_binding prepare_native_execution verify_finalized_source "
                       "admit_quantity_archive", methods=True),
            *functions(witness, "checked_entry"),
            single(state, r"^                let \(witness, prepared_events\) =\n"
                   r"                    output_publication::ExternalEventSeal::prepare_during\(.*?^                    \);$"),
        ]),
    }


def seed_sites(root: Path) -> str:
    """Flag newly introduced seed consumers even outside the reviewed functions.

    Count textual references, including tests and inventory strings. The function
    pins below check the implementations of both production consumers.
    """
    names = (b"next_lifecycle_transition_seed", b"lifecycle_transition_ordinal",
             b"register_quantity_definition", b"new_pending_contract_lifecycle")
    sites = []
    for file in sorted(root.rglob("*.rs")):
        source = file.read_bytes()
        for name in names:
            count = source.count(name)
            if count:
                sites.append(f"{file.relative_to(root).as_posix()} {name.decode()} {count}")
    return "\n".join(sites)


def sources(iroha: Path) -> dict[str, str]:
    def load(name: str) -> str:
        return (iroha / "crates" / FILES[name]).read_text(encoding="utf-8")

    # Include the row layout, limits, verifier and the private verify_rows helper.
    rows = single(load("rows"), r"^pub const MAX_STATE_PROOF_ROWS_V1: .*?"
                  r"^impl KeyedStateRowsV1 \{.*?^\}$")
    point = load("point")
    interval = load("range")
    schema = load("schema")
    signed = load("signed")
    block = single(load("block"), r"^impl VerifiedSumeragiBlock \{.*?^\}$")
    outputs = load("outputs")
    world = load("world")
    stream = load("stream")
    image = load("image")
    provider = load("provider")
    recovery = load("recovery")
    certificate = load("certificate")
    pins = load("journal_pins")
    core = load("norito")
    merkle = load("merkle")
    hashes = load("hash")
    events = load("events")
    data = load("data")
    ids = load("ids")
    state = load("state")
    movement = load("movement")
    return {
        "rows": rows,
        "adapter": Path(__file__).with_name("keyed_state_receipt.rs").read_text(encoding="utf-8"),
        "export_reader": Path(__file__).with_name("keyed_export.rs").read_text(encoding="utf-8"),
        "lifecycle_reader": Path(__file__).with_name("keyed_lifecycle.rs").read_text(encoding="utf-8"),
        "seed_sites": seed_sites(iroha / "crates" / "iroha_core" / "src"),
        "lifecycle_state": "\n".join([
            single(state, r"^            _curr_block: fields\._curr_block,$"),
            *functions(state, "finalize_axt_asset_incarnations bind_asset_definition_alias", methods=True),
            *functions(load("lifecycle_world"), "bind_contract_instance activate_contract_instance_authorized",
                       methods=True),
            *functions(ids, "from_uuid_bytes", methods=True),
            *functions(ids, "is_uuid_v4_bytes"),
            single(ids, r"^impl SerializePayload for AssetDefinitionId \{.*?^\}$"),
            single(ids, r"^impl<'de> DeserializePayload<'de> for AssetDefinitionId \{.*?^\}$"),
            *functions(load("codec"), "decode_bare_with_layout", methods=True),
            *functions(load("definition"), "consume_mintability", methods=True),
            single(load("definition"), r"^        pub fn consume_one\(.*?^        \}$"),
            *functions(load("numeric"), "try_add try_sub", methods=True),
            *(single(load("numeric"), rf"^    pub fn {name}\(&self, other: &Self\).*?^    \}}$")
              for name in ("checked_add", "checked_sub")),
        ]),
        "event_reader": Path(__file__).with_name("keyed_asset_events.rs").read_text(encoding="utf-8"),
        **_effect_sources(load, state, world, ids, core),
        "signed_cut": "\n".join([
            single(signed, r"^    pub fn encode_payload\(&self\) -> Vec<u8> \{.*?^    \}$"),
            single(load("execution"), r"^pub struct ExecutionCommitment \{.*?^\}$"),
            single(merkle, r"^    pub const fn leaf_count\(&self\) -> NonZeroU64 \{.*?^    \}$"),
            *functions(merkle, "leaf_index", methods=True),
        ]),
        # Blocks commit to the entire external event buffer in emission order,
        # including records outside the asset projection and the empty case.
        "event_commitment": "\n".join([
            single(provider, r"^    pub\(in crate::state\) fn project_keyed_state_transition\(.*?^    \}$"),
            *functions(provider, "seal_state_transition", methods=True),
            *functions(load("commitment"), "small_event_bytes event_commitment event_commitment_on_pool "
                       "event_subtree build_execution_commitment"),
        ]),
        # Preserve the exact typed-leaf serialization, tree domains and uneven
        # right-edge policy used by both the serial and parallel constructors.
        "event_tree": "\n".join([
            *functions(load("codec"), "encode_adaptive encode_adaptive_with_flags "
                       "encode_adaptive_into_scratch", methods=True),
            *functions(core, "write_len_prefixed"),
            single(hashes, r"^    pub fn new\(bytes: .*?^    \}$"),
            *functions(hashes, "prehashed new_from_chunks", methods=True),
            single(hashes, r"^type Blake2b256 = .*?^impl std::io::Write for HashWriter \{.*?^\}$"),
            single(hashes, r"^impl<T: norito::codec::Encode> HashOf<T> \{.*?^    pub fn try_new\(.*?^    \}$"),
            single(merkle, r"^const TAG_MERKLE_LEAF_V1: .*?^const TAG_MERKLE_INTERNAL_V1: [^\n]+;$"),
            *functions(merkle, "leaf_hash pair_hash root_from_typed_leaves join_application_subtrees",
                       methods=True),
        ]),
        # Retain every discriminant, even for skipped families and rejected
        # variants. Scoped records carry their authoritative routing domain.
        "event_types": "\n".join([
            single(events, r"^    pub enum EventBox \{.*?^    \}$"),
            single(events, r'^#\[norito_schema\(name = "iroha_data_model::events::SharedDataEvent"\)\]\n'
                   r"^pub struct SharedDataEvent\(.*?^impl SharedEventPayload \{.*?^\}$"),
            single(events, r"^impl norito::core::SerializePayload for SharedEventPayload \{.*?^\}$"),
            single(events, r"^impl Deref for SharedDataEvent \{.*?"
                   r"^impl AsRef<data::DataEvent> for SharedDataEvent \{.*?^\}$"),
            single(data, r"^macro_rules! data_event \{.*?^\}$"),
            single(data, r"^    pub enum DataEvent \{.*?^    \}$"),
            *(single(data, rf"^        pub enum {name} \{{.*?^        \}}$")
              for name in ("DomainEvent", "AssetEvent", "AssetDefinitionEvent")),
            *(single(data, rf"^        pub struct {name} \{{.*?^        \}}$")
              for name in ("ScopedAsset", "ScopedAssetDefinition", "AssetChanged", "AssetTransferred",
                           "AssetDefinitionTotalQuantityChanged", "AssetDefinitionMintabilityChanged")),
            *functions(data, "asset asset_definition", methods=True),
            *(single(load("time"), rf"^    pub struct {name} \{{.*?^    \}}$")
              for name in ("TimeEvent", "TimeInterval")),
        ]),
        "event_fields": "\n".join([
            single(load("asset"), r"^    pub struct Asset \{.*?^    \}$"),
            single(load("definition"), r"^    pub enum AssetBalancePolicy \{.*?^    \}$"),
            single(load("domain"), r"^    pub struct DomainId \{.*?^    \}$"),
            single(load("account"), r"^impl norito::SerializePayload for AccountId \{.*?^\}$"),
            single(ids, r"^    pub enum AssetBalanceScope \{.*?^    \}$"),
            single(ids, r"^    pub struct AssetId \{.*?^    \}$"),
            single(ids, r"^impl SerializePayload for AssetId \{.*?^\}$"),
            single(ids, r"^impl SerializePayload for AssetDefinitionId \{.*?^\}$"),
        ]),
        "event_capture": "\n".join([
            *functions(state, "emit_shared_data_events project_data_events emit_asset_event "
                       "emit_asset_definition_event emit_internal_events", methods=True),
            single(state, r"^            external_event_sink: &mut fields\.external_event_buf,\n"
                          r"            external_event_buf: [^\n]+,$"),
            single(state, r"^        if !self.external_event_buf.is_empty\(\) \{\n"
                          r"            self.external_event_sink\n.*?^        \}$"),
        ]),
        "event_transfer": "\n".join([
            single(movement, r"^    impl Execute for Transfer<Asset, Quantity, Account> \{.*?^    \}$"),
            *functions(movement, "execute_user_numeric_asset_transfer execute_numeric_asset_movement "
                       "emit_numeric_asset_transfer_events", methods=True),
            single(movement, r"^    impl PreparedNumericAssetMovement \{.*?^    \}$"),
            # The signed call identifies the transcript. Legs are encoded only
            # for a typed movement outside a call.
            single(movement, r"^        fn resolve_transcript_identity\(.*?^        \}$"),
        ]),
        # Emitted registration can carry the original alias. Mint/burn can
        # use the requested ID for events and the resolved ID for accounting.
        "event_supply": "\n".join([
            *functions(load("registration"), "register_asset_definition"),
            *functions(state, "asset_or_insert_exact apply_prechecked_asset_total_amount_change",
                       methods=True),
            *functions(load("quantity"), "assign_prechecked_quantity_balance", methods=True),
            *(single(movement, rf"^    impl Execute for {name}<Quantity, Asset> \{{.*?^    \}}$")
              for name in ("Mint", "Burn")),
            *functions(movement, "apply_with_supply_quantity_candidate assert_can_mint_cached", methods=True),
        ]),
        "quantities": "\n".join([
            single(load("asset"), r"^pub type AssetValue = [^\n]+;$"),
            single(load("owned"), r"^impl<T> norito::core::SerializePayload for Owned<T>\n.*?^\}$"),
            single(load("numeric"), r"^impl SerializePayload for Quantity \{.*?^\}$"),
            single(load("numeric"), r"^impl SerializePayload for Numeric \{.*?^\}$"),
            single(load("numeric"), r"^    pub\(super\) struct BigIntView.*?"
                                     r"^    pub\(super\) struct NumericScaleHelperView.*?^    \}$"),
        ]),
        "definition": "\n".join([
            single(load("definition"), r"^    pub struct AssetDefinition \{.*?^    \}$"),
            single(load("definition"), r"^    pub enum Mintable \{.*?^    \}$"),
        ]),
        # Includes key routing and framing, all five digest tags, checked subtree
        # counts, the terminal opening, step order and membership/absence.
        "point": single(point, r"^type Digest = .*?^impl StateLookupProofV1 \{.*?^\}$"),
        "range": "\n".join([
            single(interval, r"^const MAX_RANGE_ROWS: [^\n]+;$"),
            single(interval, r"^#\[norito_schema\(name = [^\n]+::StateRadixBoundaryV1[^\n]+\n"
                   r"^pub\(super\) struct Boundary \{.*?^pub struct StateRangeProofV1 \{.*?^\}$"),
            single(interval, r"^impl Boundary \{.*?^\}$"),
            single(interval, r"^impl StateRangeProofV1 \{.*?^\}$"),
        ]),
        # SelectedStateSchemaV1 delegates check_key to its validated directory.
        "schema": "\n".join([
            single(schema, r"^pub const SCHEMA_DOMAIN: .*?^impl StateTableDirectoryV1 \{.*?^\}$"),
            single(schema, r"^pub struct SelectedStateSchemaV1 \{.*?"
                   r"^impl std::ops::Deref for SelectedStateSchemaV1 \{.*?^\}$"),
        ]),
        "transaction": "\n".join([
            single(block, r"^    pub const fn root_scope\([^\n]*\n.*?^    \}$"),
            *functions(block, "header height execution commitment verify_transaction_execution "
                       "verify_committed_transaction", methods=True),
            *functions(load("query"), "result verify_inclusion_in_block", methods=True),
        ]),
        # The same primary is checked directly for a single key or as the
        # first member of a verified canonical threshold bundle.
        "signature": "\n".join([
            single(signed, r"^    pub fn signature\(&self\) -> &TransactionSignature \{.*?^    \}$"),
            single(signed, r"^    pub fn verify_signature\(&self\) -> Result<\(\), TransactionSignatureError> \{\n"
                   r"        self\.payload\n            \.validate_fee_payment_intent\(\).*?^    \}$"),
            single(signed, r"^        pub fn validate_canonical\(&self\).*?^        \}$"),
            *functions(signed, "bound_authority_witness referenced_keys authorizing_keys to_authorizing_keys "
                       "verify_multisig_signatures", methods=True),
            *functions(signed, "signed_message_hash verify_typed_signature_for_signer"),
        ]),
        # Output positions include a possible governance prefix. Signing the
        # input alone cannot establish the C10 execution slot or its success.
        "output": "\n".join([
            *functions(load("payload"), "network_entrypoint_at network_input_merkle_commitment "
                       "execution_outputs output_merkle_commitment validate_output_merkle_cache "
                       "network_execution_output_at", methods=True),
            *functions(outputs, "governance_start_row_count_v1"),
            *functions(outputs, "network_index execution_ref result", methods=True),
            *functions(load("c10"), "as_ref is_ok", methods=True),
        ]),
        "tables": "\n".join(
            single(world, rf"^    {name}: Storage<[^\n]+\n        Role::Canonical\([^\n]+;$")
            for name in ("smart_contract_state", "assets", "asset_definitions")
        ),
        # The bare Norito key and value bytes enter the same table in both
        # cold capture and incremental capture of a native keyed image.
        "capture": "\n".join([
            *functions(stream, "storage_row", methods=True),
            *functions(stream, "bare"),
            *functions(image, "build_keyed advance_keyed", methods=True),
        ]),
        "provider": "\n".join([
            *functions(provider, "keyed_state_rows prove_rows transition keyed_execution",
                       methods=True),
            single(provider, r"^    pub\(super\) fn prepare_published_keyed_cut\(.*?^    \}$"),
        ]),
        # A configured Taira archive has no current genesis body. Its readers
        # must still verify the tip, the certified successor and both State roots.
        "recovery": "\n".join([
            *functions(recovery, "authenticate_restored_keyed_state authenticated_snapshot_header "
                       "taira_snapshot_header cold_committed_keyed_image "
                       "verify_replayed_state_commitment verify_cold_publication", methods=True),
            *functions(certificate, "taira_audit_context certified_taira_snapshot_pair "
                       "certified_taira_replay_tip", methods=True),
            single(certificate, r"^impl PrefixVerifierContext \{\n    // The certified successor.*?^\}$"),
            single(certificate, r"^pub\(super\) fn executed_successor_authority<.*?"
                   r"^fn executed_projected_successor_authority_with_probe<.*?^\}$"),
            *functions(load("chain"), "read_durable_pinned_block read_durable_pinned_block_bounded"),
            single(load("resume"), r"^fn check_archived_wire\(.*?^\}$"),
            single(load("resume"), r"^pub\(super\) fn taira_context\(.*?^\}$"),
            *functions(pins, "taira_origin taira_encoding_boundary has_taira_archive taira_archived_parent "
                       "taira_archived_wire_hashes", methods=True),
            *functions(load("boundary"), "validate", methods=True),
        ]),
        # Paths use compact text lengths. A Vec<u8> is a counted byte string
        # with a different length codec at the default V1 layout.
        "bare": "\n".join([
            *functions(load("codec"), "encode_adaptive_into encode_adaptive_into_with_flags",
                       methods=True),
            single(core, r"^    pub const COMPACT_LEN: [^\n]+;$"),
            single(core, r"^const DENSE_LAYOUT_BIT: [^\n]+;$"),
            single(core, r"^const DENSE_LAYOUT_CODE: [^\n]+;$"),
            single(core, r"^pub const fn is_dense_layout_code\(.*?^\}$"),
            single(core, r"^pub const fn default_encode_flags\(.*?^\}$"),
            *functions(core, "effective_layout_flags compact_len_enabled_for_flags dense_layout_active "
                       "write_len_with_flags write_varint_len encode_varint write_seq_len "
                       "write_entry_count write_byte_slice"),
            single(core, r"^impl SequenceShape \{.*?^\}$"),
            single(core, r"^impl SerializePayload for u8 \{.*?^\}$"),
            single(core, r"^impl SerializePayload for &\[u8\] \{.*?^\}$"),
            single(core, r"^impl<T: SerializePayload> SerializePayload for Vec<T> \{.*?^\}$"),
            single(core, r"^macro_rules! impl_text_payload \{.*?^impl_text_payload!\(&str\);$"),
            single(load("path"), r"^impl norito::core::SerializePayload for StatePath \{.*?^\}$"),
        ]),
    }


def check(src: dict[str, str]) -> None:
    actual = {name: sha256(region.encode()).hexdigest() for name, region in src.items()}
    changed = sorted(k for k in actual.keys() | REVIEWED.keys() if actual.get(k) != REVIEWED.get(k))
    if changed:
        raise ValueError(f"review native keyed State rows {changed}")
    check_emission.check(src["export_reader"], check_emission.MODEL.read_text(encoding="utf-8"))


def compare_vectors(output: str, lean: str) -> None:
    """Compare the public Rust corpus with the exact kernel examples, in order."""
    balances = re.findall(r'^  \("([0-9a-f]+)",[0-9]+\*10\^[0-9]+\)', lean, re.M)
    labels = "zero one seven five low high fraction padded cent atom sign wide max".split()
    if len(balances) != len(labels):
        raise ValueError("incomplete Lean keyed balance vectors")
    expected = [f"balance.{k}={v}" for k, v in zip(labels, balances)]
    def field(name: str) -> str:
        matches = re.findall(rf'^def {name} := raw "([0-9a-f]+)"$', lean, re.M)
        if len(matches) != 1:
            raise ValueError("missing or duplicate keyed definition vector")
        return matches[0]
    expected.append("definition.id=" + field("id"))
    for label, name, policy in [("empty", "blank", "00000000"),
                                ("global", "globalDef", "00000000"),
                                ("restricted", "restricted", "01000000")]:
        expected.extend([f"policy.{label}={policy}", f"definition.{label}={field(name)}"])
    if output.splitlines() != expected:
        raise ValueError("keyed asset vector mismatch")


def event_fixtures(lean: str) -> list[str]:
    """Read just the ordered EventVectors input table used by the kernel."""
    table = single(lean, r"^def fixtures : List \(String × String\) := \[\n.*?\]\n\n")
    rows = re.findall(r'^  \("([a-z0-9.]+)","([0-9a-f]+)"\)', table, re.M)
    labels = [
        *(f"time.{n}" for n in range(7)),
        *(f"time.root.{n}" for n in (1, 2, 3, 5, 7)),
        "transfer.source", "transfer.destination", "transfer.amount",
        "transfer.0", "transfer.1", "transfer.2", "transfer.root.3",
        "scope.domain", "scope.definition", "scope.id", "scope.authority",
        *(f"scope.{n}" for n in range(8)),
    ]
    if [name for name, _ in rows] != labels or any(
        len(value) % 2 or (".root." in name and len(value) != 64)
        for name, value in rows
    ):
        raise ValueError("incomplete or invalid Lean event vectors")
    return [f"{name}={value}" for name, value in rows]


def compare_events(output: str, lean: str) -> None:
    if output.splitlines() != event_fixtures(lean):
        raise ValueError("certified event vector mismatch")


def effect_fixtures(lean: str) -> list[str]:
    """Keep the empty call, both transfer legs and same-call mint and burn in order."""
    table = single(lean, r"^def fixtures : List \(String × String\) := \[\n(.*?)\]\n\n")
    rows = re.findall(r'^  \("(d7\.[a-z0-9._]+)","([0-9a-z]+)"\)', table, re.M)
    labels = []

    def fields(prefix: str, names: str) -> None:
        labels.extend(f"d7.{prefix}.{name}" for name in names.split())

    fields("registration", "network aid header entry definition incarnation entry_hash ordinal")
    for i, kinds in enumerate((("transfer",), (), ("transfer",), ("mint", "burn"))):
        fields(str(i), "entry_hash route dataspace")
        if not kinds:
            continue
        fields(str(i), "statement_index slot perm_root tx_set_hash effects_digest")
        for ordinal, kind in enumerate(kinds):
            prefix = f"{i}.{ordinal}"
            fields(prefix, "authority_digest authorization_context definition incarnation amount kind")
            if kind == "transfer":
                for leg in ("source", "destination"):
                    fields(f"{prefix}.{leg}", "id before after")
            else:
                fields(prefix, "balance.id balance.before balance.after supply_before supply_after")

    def valid(name: str, value: str) -> bool:
        if name.endswith(".kind"):
            return value in ("transfer", "mint", "burn")
        if name.endswith((".slot", ".ordinal", ".statement_index")):
            return re.fullmatch(r"0|[1-9][0-9]*", value) is not None
        return re.fullmatch(r"(?:[0-9a-f]{2})+", value) is not None

    if ([name for name, _ in rows] != labels
            or table != ",\n".join(f'  ("{k}","{v}")' for k, v in rows)
            or not all(valid(name, value) for name, value in rows)):
        raise ValueError("incomplete or invalid Lean quantity effect vectors")
    return [f"{name}={value}" for name, value in rows]


def compare_effects(output: str, lean: str) -> None:
    if output.splitlines() != effect_fixtures(lean):
        raise ValueError("quantity effect vector mismatch")


def compare_authority(output: str, lean: str) -> None:
    subjects = re.findall(r'^def authority := EventVectors\.raw "((?:[0-9a-f]{2})+)"$', lean, re.M)
    if len(subjects) != 1 or output.splitlines() != [f"authority.subject={subjects[0]}"]:
        raise ValueError("contract authority vector mismatch")


def purpose_fixtures(lean: str) -> list[str]:
    """Require every ordered ordinary purpose, original input, frame and digest."""
    table = single(lean, r"^def fixtures : List \(String × String\) := \[\n(.*?)\]\n\n")
    rows = re.findall(r'^  \("(purpose\.[a-z0-9.]+)","((?:[0-9a-f]{2})+)"\)', table, re.M)
    labels = ["purpose.authority"]
    for action in ("direct", "atomic", "independent", "mint", "burn"):
        prefix = f"purpose.{action}"
        supply = action in ("mint", "burn")
        fields = ("id", "amount") if supply else ("source", "destination", "amount")
        for i in range(2 if action == "atomic" else 1):
            labels.extend(f"{prefix}.{i}.{field}" for field in fields)
        labels.extend(f"{prefix}.frame.{i}" for i in range(1 if supply else 6))
        labels.append(f"{prefix}.digest")
    if ([name for name, _ in rows] != labels
            or table != ",\n".join(f'  ("{k}","{v}")' for k, v in rows)
            or any(len(value) != 64 for name, value in rows if name.endswith(".digest"))):
        raise ValueError("incomplete or invalid Lean ordinary purpose vectors")
    return [f"{name}={value}" for name, value in rows]


def compare_purposes(output: str, lean: str) -> None:
    if output.splitlines() != purpose_fixtures(lean):
        raise ValueError("ordinary purpose vector mismatch")


def grant_fixtures(lean: str) -> list[str]:
    """Check the deployment inputs, literal, raw and Norito account IDs, and digest."""
    table = single(lean, r"^def fixtures : List \(String × String\) := \[\n(.*?)\]\n\n")
    rows = re.findall(r'^  \("(grant\.[a-z]+)","((?:[0-9a-f]{2})+)"\)', table, re.M)
    labels = "network deployer space nonce address identifier account digest".split()
    if ([name for name, _ in rows] != ["grant." + name for name in labels]
            or table != ",\n".join(f'  ("{k}","{v}")' for k, v in rows)
            or [len(v) // 2 for _, v in rows] != [32, 50, 8, 8, 60, 50, 58, 32]):
        raise ValueError("incomplete or invalid Lean contract grant vectors")
    return [f"{name}={value}" for name, value in rows]


def compare_grants(output: str, lean: str) -> None:
    if output.splitlines() != grant_fixtures(lean):
        raise ValueError("contract grant vector mismatch")


def export_fixture(lean: str) -> str:
    """Accept only the public synthetic export used in the kernel example."""
    values = re.findall(r"^def wire : Bytes := \[([0-9, \n]+)\]$", lean, re.M)
    if len(values) != 1 or len(re.findall(r"^def wire\b", lean, re.M)) != 1:
        raise ValueError("incomplete or invalid Lean certified asset export")
    fields = [v.strip() for v in values[0].split(",")]
    if len(fields) != 2150 or any(
        not re.fullmatch(r"0|[1-9][0-9]{0,2}", v) or int(v) > 255 for v in fields
    ):
        raise ValueError("incomplete or invalid Lean certified asset export")
    wire = bytes(map(int, fields))
    if not wire.startswith(b"soraswap:certified-asset-review:v1\0"):
        raise ValueError("incomplete or invalid Lean certified asset export")
    return "export.message=" + wire.hex()



def compare_export(output: str, lean: str) -> None:
    if output.splitlines() != [export_fixture(lean)]:
        raise ValueError("certified asset export mismatch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--vectors", type=Path, help="synthetic keyed_asset_vectors.rs output")
    parser.add_argument("--event-vectors", type=Path, help="synthetic keyed_asset_events.rs test output")
    parser.add_argument("--effect-vectors", type=Path, help="synthetic keyed_effects.rs test output")
    parser.add_argument("--authority-vector", type=Path, help="synthetic keyed_effects.rs authority.subject line")
    parser.add_argument("--purpose-vectors", type=Path, help="synthetic keyed_purposes.rs test output")
    parser.add_argument("--grant-vectors", type=Path, help="synthetic keyed_grants.rs test output")
    parser.add_argument("--export-vector", type=Path, help="synthetic keyed_export.rs test output")
    args = parser.parse_args()
    check(sources(args.iroha))
    if args.vectors is not None:
        fixture = Path(__file__).resolve().parents[1] / "formal/SoraSwap/KeyedAssetChecks.lean"
        compare_vectors(args.vectors.read_text(encoding="utf-8"), fixture.read_text(encoding="utf-8"))
        print("Matched all 20 native asset vectors to Lean inputs")
    if args.event_vectors is not None:
        fixture = Path(__file__).resolve().parents[1] / "formal/SoraSwap/EventVectors.lean"
        compare_events(args.event_vectors.read_text(encoding="utf-8"), fixture.read_text(encoding="utf-8"))
        print("Matched all 31 native event vectors to Lean inputs")
    if args.effect_vectors is not None:
        fixture = Path(__file__).resolve().parents[1] / "formal/SoraSwap/QuantityVectors.lean"
        compare_effects(args.effect_vectors.read_text(encoding="utf-8"), fixture.read_text(encoding="utf-8"))
        print("Matched all 81 native quantity effect vectors to Lean inputs")
    if args.authority_vector is not None:
        fixture = Path(__file__).resolve().parents[1] / "formal/SoraSwap/QuantityVectors.lean"
        compare_authority(args.authority_vector.read_text(encoding="utf-8"), fixture.read_text(encoding="utf-8"))
        print("Matched native contract authority vector to Lean input")
    if args.purpose_vectors is not None:
        fixture = Path(__file__).resolve().parents[1] / "formal/SoraSwap/PurposeVectors.lean"
        compare_purposes(args.purpose_vectors.read_text(encoding="utf-8"), fixture.read_text(encoding="utf-8"))
        print("Matched all 42 native ordinary purpose vectors to Lean inputs")
    if args.grant_vectors is not None:
        fixture = Path(__file__).resolve().parents[1] / "formal/SoraSwap/GrantVectors.lean"
        compare_grants(args.grant_vectors.read_text(encoding="utf-8"), fixture.read_text(encoding="utf-8"))
        print("Matched all 8 native contract grant vectors to Lean inputs")
    if args.export_vector is not None:
        fixture = Path(__file__).resolve().parents[1] / "formal/SoraSwap/ExportSample.lean"
        compare_export(args.export_vector.read_text(encoding="utf-8"), fixture.read_text(encoding="utf-8"))
        print("Matched native certified asset export to Lean input")
    print("Checked native keyed State point, range, schema, execution and publication bindings")
