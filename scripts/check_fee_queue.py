#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Guard the reviewed Iroha queue reservation and retirement paths.

The sponsor guard already covers charge aggregation and all three reservation
indices. Check their callers, queue locks, source identity and publication
boundaries too. These hashes detect source drift. The proof assumes successful
storage primitives, serialized store calls and a coherent supplied view.
"""
from hashlib import sha256
from pathlib import Path
import sys

import check_sponsor_fees as sponsor
from check_fee_execution import declaration, item, items
from check_manifest_signing import span


REVIEWED = {
    "store": "57c20709360c6db5bb7be74383082c85661da5720da07cac071a6439665496b7",
    "identity": "7d5f893a51bba93c06f8ff03912d5018f60b71a3b6fe78b16154bcff5e9595e1",
    "quote": "c41a835fc79cdb59d0d87a14211150f5db5715a92aa930a2d06d3cc80dd0174d",
    "route": "ba9040d342a4fe90f6443d6178a0a513c801e993a7bf77f5db4e1d2c7d38721d",
    "permission": "ff2d6937d27ee3b088a3faf2fb03fd453198c65bdb8bacd5baf356eed9868cc1",
    "prepare": "b1ecf6169b01d588cf134ac69c064374abf99f2b34704b162a3a13c978757cd5",
    "manifest": "78df71f99db255dfc8ddda6876797695346c6c8f1c3d0613135165c753664d04",
    "ingress": "35ebaea0401860dc45b64508a8af3e50f44ba7425d7453e6080c6af2e47a2805",
    "enqueue": "e528e705e4d76351b051b1915488ef6d976433659d7a043a4135df81cc9e3fd9",
    "release": "f3257e90967e8e241427209d9ebc542caf51e4f1aadf4660ac2f376e8fdbf417",
    "retirement": "cec078951bc22a7f34e00d8eb3dc8d5e6642d6458469fc7c15546b8aa98ad112",
    "fence": "2eb297cb6bbcfa337de93ca00d4991d6292a3697b4442891c2c176b56a1fccb7",
    "journal": "00940fee6ce324a829923c11cb833a7d24640e9aba9dad86f28fcb5167b28068",
    "publication": "25876063235788981273d39452bccf747f77bae66deb8ec5da1d090cef19d93c",
}


def sources(iroha: Path) -> dict[str, str]:
    core = iroha / "crates/iroha_core/src"
    queue = core / "queue"
    paths = {
        "order": queue / "pending_order.rs",
        "resident": queue / "resident_owner.rs",
        "incarnation": queue / "payload_leases.rs",
        "ballot": queue / "anonymous_ballots.rs",
        "policy_route": queue / "policy_route.rs",
        "governance": core / "governance/manifest.rs",
        "gossip": core / "gossiper.rs",
        "publish": core / "state/publication.rs",
        "fence": core / "publication_lock.rs",
        "consensus_executor": core / "sumeragi/executor.rs",
        "witnessed": core / "sumeragi/executor/witnessed_block.rs",
        "payload": iroha / "crates/iroha_data_model/src/block/payload.rs",
        "hash_order": iroha / "crates/iroha_crypto/src/hash.rs",
    }
    return {**sponsor.sources(iroha), **{name: path.read_text() for name, path in paths.items()}}


def store_source(q: str) -> str:
    """Complete reservation types and methods used by the optional Rust probe."""
    return (
        span(q, "#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]\nenum FeeReservationAssetSource {",
             "fn sponsored_charge_totals(")
        + span(q, "#[derive(Clone)]\nstruct LiveFeeTotals<K>", "struct QueueAdmissionNotification {")
    )


def sections(src: dict[str, str]) -> dict[str, str]:
    q, ex, state = src["queue"], src["executor"], src["state"]
    consensus, publish = src["consensus_executor"], src["publish"]
    return {
        # The fallback fold follows entrypoint order, including when a wide
        # amount prevents caching. A hold retains charges without capacities.
        "store": (
            declaration(q, "type EntrypointHash =")
            + store_source(q)
            + item(src["bigint"], "    pub fn bit_len(&self)")
            + items(q, "pub struct Queue {", "    pub fn from_config_with_router_limits_and_catalogs(")
            + span(src["hash_order"], "#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, TypeId)]\n"
                   '#[repr(transparent)]\n#[derive(norito::NoritoSchema)]\n#[norito_schema(name = "iroha_crypto::hash::Hash")]',
                   "impl core::fmt::Display for Hash {")
            + items(src["hash_order"], "impl<T> PartialOrd for HashOf<T> {", "impl<T> Ord for HashOf<T> {")
        ),
        # Sealed reveals have signed work but retain the outer queue key.
        # Commitments and anonymous ballots skip the signed fee path.
        "identity": (
            items(src["tx"], "impl<'tx> CheckedTransaction<'tx> {",
                  "impl<'tx> core::ops::Deref for CheckedTransaction<'tx> {",
                  "impl<'tx> AsRef<AcceptedTransaction<'tx>> for CheckedTransaction<'tx> {",
                  "    pub(crate) fn has_committed_replay_identity(", "    pub fn into_checked(",
                  "    pub fn entrypoint(&self)", "    pub fn external(&self)",
                  "    pub fn hash_as_entrypoint(&self)")
            + items(state, "pub trait StateReadOnlyWithTransactions: StateReadOnly {",
                    "impl StateReadOnlyWithTransactions for StateView<'_> {")
            + item(src["ballot"], "    pub(super) fn admit_anonymous_ballot_in_view(")
        ),
        # The signed admission quote checks its own immutable view. Reused
        # ingress reads cache the decoded root scope, never a balance or verdict.
        "quote": (
            items(ex, "pub struct FeeSponsorRelayLeaseCapacity {", "pub struct FeeAdmissionQuote {",
                  "struct ValidatedFeeAdmission {", "struct AuthorityFeeBucket {")
            + declaration(ex, "type FeeComponents<") + declaration(q, "type RelayLeaseReservationMaps =")
            + items(q, "    fn nexus_fee_admission_observation_time_ms(", "    fn map_nexus_fee_admission_error(",
                    "    fn duration_to_millis(", "fn exemption_needs_committed_time(")
            + span(src["routing"], "pub(crate) fn read_committed_root_scope(",
                   "pub(crate) fn with_reused_root_scope_reads<")
            + items(src["routing"], "pub(crate) fn with_reused_root_scope_reads<",
                    "fn with_root_scope_reads<", "fn reuse_or_decode_root_scope(")
        ),
        "route": (
            items(q, "fn state_view_height_for_routing(", "fn resolve_routing_plan_for_queue_admission(",
                  "pub(crate) fn resolve_routing_plan_against_catalogs(", "fn ensure_routing_plan_active_at_height(",
                  "fn resolve_routing_plan_against_nexus_at_height(",
                  "    fn queued_routing_owner_locked(", "    fn fresh_queued_routing_plan(",
                  "    fn with_synced_routing_view<", "    fn local_routing_plan_in_view(",
                  "pub fn validate_current_admission_route(", "    fn resolve_view_routing_plan(",
                  "    fn resolve_precomputed_routing_plan_with_view(", "    fn sync_nexus_routing_with_view(",
                  "    fn nexus_routing_matches(", "    fn fallback_from_nexus(", "    fn matches_policy(",
                  "    pub(crate) fn lane_limits_from_policy(")
            + item(src["policy_route"], "pub(super) fn resolve_plan_for_admission(")
        ),
        # Inputs of one committed view share its eligible lane set. Another
        # route replaces it.
        "permission": (
            items(q, "struct AdmissionResources<", "struct AdmissionReads {", "struct ManifestEligibility {",
                  "impl ManifestEligibility {", "struct EagerAdmissionStateAccess<")
            + items(state, "pub(crate) fn consensus_lane_dataspace_at_height(",
                    "pub(crate) fn nexus_manifest_authority_eligible_lanes_at_height(")
            + items(q, "impl EagerAdmissionStateAccess<'_, '_> {",
                  "impl QueueAdmissionStateAccess for EagerAdmissionStateAccess<'_, '_> {",
                  "    fn absent_authority_refusal(")
            + items(src["recognition"], "fn instruction_self_registers_authority(",
                    "pub fn executable_self_registers_authority(",
                    "pub fn allows_unregistered_authority_with_selection(",
                    "pub fn instructions_allow_multisig_envelope_authority_with_selection(",
                    "pub(crate) fn multisig_envelope_attempt(")
            + item(src["keepalive"], "pub fn is_standalone(")
            + item(src["shape"], "pub fn allows_unregistered_authority(")
        ),
        # Prepare can first cull expired residents. A prepared quote is held
        # only after the remaining admission checks have accepted this input.
        # The FIFO refuses a second copy of a frame, so a gossip digest may
        # stand in only for the allocation it measured.
        "prepare": (
            items(q, "struct PreparedQueueAdmission {", "    fn check_startup_admission(",
                  "    pub fn admission_faulted(", "    fn push_in_fenced_view(", "    fn admit_in_view(",
                  "    fn prepare_checked_for_enqueue<", "    fn refused(", "    fn entrypoint_frame_digest(")
            + items(src["gossip"], "pub(crate) struct GossipFrame<", "impl<'a> GossipFrame<")
            + item(src["tx"], "    pub(crate) fn entrypoint_bytes(")
        ),
        # A resolved registry read is reused only for the same route and the
        # same installed registry. A refusal is always resolved again.
        "manifest": (
            items(q, "    fn lane_manifest_admission_snapshot(", "    fn enforce_manifest_quorum(",
                  "    fn tx_contains_runtime_upgrade_instruction(", "    fn admission_privacy_registry_for(",
                  "    fn extract_lane_identity_metadata(\n        world:",
                  "    fn extract_lane_authority_domains(\n        world:",
                  "    fn tx_touches_manifest_protected_namespace_surface(",
                  "    fn tx_requires_manifest_validator_gating(", "    fn collect_manifest_approvals(",
                  "    fn canonical_manifest_validators(", "    fn enforce_manifest_protected_namespaces(",
                  "    fn enforce_runtime_upgrade_hook(")
            + span(q, "type ManifestSnapshot = (", "/// Own the resolved authority independently")
            + declaration(q, "struct ManifestAuthorityRules(") + item(q, "impl ManifestAuthorityRules {")
            + items(src["governance"], "pub struct LaneManifestRegistry {", "    pub fn ensure_lane_ready(",
                    "    pub fn status(&self", "    pub(crate) fn dataspace_authority_rules_for_lanes(",
                    "    fn dataspace_authority_rules_inner(")
        ),
        # Calls taking a State acquire the lane fence before the view. An
        # existing-view overload relies on the caller for that lifetime.
        "ingress": items(q, "    fn push_with_lane_internal(", "    fn push_with_lane_internal_with_state_and_routing(",
                         "    pub fn push_with_lane(", "    pub fn push_with_lane_in_view(",
                         "    pub fn push_with_lane_with_state(", "    pub fn push_local_keeper_with_state(",
                         "    pub fn push_with_lane_with_state_and_routing_plan(",
                         "    pub fn push_batch_with_lane_with_state_and_routing_plans(",
                         "    pub(crate) fn admit_gossip_with_state("),
        # Advance the incarnation before the hold. If the FIFO rejects its
        # original frame, remove that hold before returning the refusal.
        "enqueue": (
            items(q, "    fn enqueue_prepared_admission(", "    fn insert_pending_order_locked(",
                  "    fn publish_admission_notification(")
            + item(src["incarnation"], "    pub(super) fn advance_pending_ownership_generation(")
            + item(src["order"], "    pub(super) fn insert(&mut self, incarnation:")
            + items(src["resident"], "impl ResidentPartition {", "impl QueuedTransaction {",
                    "impl Drop for QueueResidentCharge {", "impl Drop for ResidentMutation<'_> {",
                    "    pub(super) fn resident_ledger(", "    pub(super) fn mutation(")
        ),
        "release": (
            items(q, "    fn remove_pending_order_locked(", "    fn remove_pending_hash_locked(",
                  "    pub(crate) fn remove_committed_hashes_with_state(", "    pub(crate) fn remove_committed_hashes(",
                  "    pub(crate) fn release_published_fees(", "    pub fn clear_all(")
            + item(src["order"], "    pub(super) fn remove(&mut self, incarnation:")
            + item(src["resident"], "    pub(super) fn with_resident_refunds<")
        ),
        "retirement": (
            items(q, "    pub fn is_expired(", "    fn is_expired_at(", "    fn is_expired_at_with_enqueue_timestamp(",
                  "    fn expiry_deadline_with_enqueue_timestamp(", "    fn effective_tx_time_to_live(",
                  "    pub(crate) fn cull_expired_entries_if_due(", "    fn cull_expired_entries(",
                  "    fn revalidate_pending_transactions(", "    fn gossip_batch_inner<",
                  "    pub(crate) fn retire_obsolete_keepalives(", "    pub fn has_fresh_pending_keepalive(")
            + item(src["order"], "    pub(super) fn expired(")
        ),
        "fence": (
            items(state, "    pub(crate) fn lock_lane_lifecycle_work_admission(",
                  "    pub(crate) fn with_lane_admission_view<", "    fn try_with_view_guard<")
            + items(src["fence"], "    pub(crate) fn lock(&self)", "    pub(crate) fn lock(&mut self)",
                    "    pub(crate) fn defer_notifications(")
        ),
        # Publication releases network input keys under the same lane fence
        # as State-bound admission. Pending inputs are retired separately.
        "journal": (
            items(src["payload"], "    pub fn network_entrypoints(", "    pub fn network_input_hashes(")
            + item(src["witnessed"], "    pub(super) fn publication_hashes(")
            + declaration(consensus, "            publication_queue:")
            + span(consensus, "        // Acquire the actual fee-release journal", "    fn commit_with(")
            + items(consensus, "    fn commit_with(", "    fn commit_inner(", "    fn finish_commit(")
        ),
        "publication": (
            items(publish, "    fn new(", "    pub(crate) fn try_publish(", "    pub(crate) fn try_publish_with_queue_fees(")
            + span(publish, "        let mut admission_fence = Some(lifecycle_fence);",
                   "        if world_effects.is_none() {\n            let predecessor_nexus =")
            + span(publish, "            // Live queue admission acquires this fence",
                   "            let block_hashes_hold = block_hashes_start.elapsed();")
        ),
    }


def check(src: dict[str, str]) -> None:
    sponsor.check(src)
    blocks = sections(src)
    if blocks.keys() != REVIEWED.keys():
        raise ValueError("review fee queue coverage")
    for name, block in blocks.items():
        if sha256(block.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review Iroha fee queue in {name}")


if __name__ == "__main__":
    check(sources(Path(sys.argv[1])))
    print("Reviewed Iroha fee queue reservation and retirement sources match")
