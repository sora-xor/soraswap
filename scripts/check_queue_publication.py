#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Guard the concrete locks and generation reads behind the fee queue model.

The base guard covers State-bound pushes, store mutation, rollback, release
and cleanup. This supplement follows the physical guards, the full visibility
interval, and actual local admission callers. The model assumes Rust mutex,
atomic and drop semantics, no panic, and a shared State and Queue instance.
It does not infer a fresh admission from a successful Torii retry response.
"""
from hashlib import sha256
from pathlib import Path
import sys

import check_fee_queue as queue
from check_fee_execution import declaration, item, items
from check_manifest_signing import span, start


REVIEWED = {
    "generation": "57b924056d1d67842bd53b10d38abe9799e5cf5a37b230b50cb967529d0ae125",
    "mutex": "9d6781cb91c939bcd1bd04efbdd1f7c2e19bdaa900ffdb5f398d654bb8872752",
    "unlock": "7deb560cd24c85014211c02d3856a843a19b4a409a361f97218cd90a4a1e5f38",
    "snapshot": "4fc025b438c15c44018430b7a679331e2e5a9850618a48f27f1973c5f88c439c",
    "world": "fd900c59c72fab7c10737bcdecf7e876486c4fce89037b8645a232590b3e97f6",
    "membership": "718bf2fc8b26a8fd8be022a037ebc6a10fb9620a6708041287034a129a9d6a7a",
    "publisher": "c40a6fd28837eebdb5be3de50a6244c6df53fdeb620f5a8f0f1877914e8c47f9",
    "attachment": "6e4564eace2cdcd62824d06f672ac450d123b25c9630515dd91d558cb12f8e68",
    "mutation": "652821b37fb3df137b0372d5ee9423c04e4ed3591c1012ffe31228d6a90244ad",
    "shared": "61c07e67711cda52deff7acacacac412fcb9aa5bb9b06708424b88b1260e527a",
    "retry": "d434a65328079dc7d0caf855fbfba42b6c030a6892555e018b8b2f8739c1f8bf",
    "ingress": "18d5b03934f56889adfc4304fc9eb14f530a4033ef2d0034ab98a6e0f4cce866",
}


def sources(iroha: Path) -> dict[str, str]:
    crates = iroha / "crates"
    core = crates / "iroha_core/src"
    state = core / "state"
    torii = crates / "iroha_torii/src"
    paths = {
        "generation": state / "state_view_publication.rs",
        "restore": state / "deserialize_world.rs",
        "readers": state / "history_reader_releases.rs",
        "indices": state / "lifecycle_index_publication.rs",
        "view": state / "view_acquisition.rs",
        "fields": state / "world_acquisition.rs",
        "field": state / "block_field.rs",
        "hash_field": state / "block_hash_field.rs",
        "membership": state / "storage_transactions.rs",
        "membership_slot": state / "storage_transactions/block/capture.rs",
        "unlock": crates / "iroha_allocation/src/release.rs",
        "shared": core / "queue/ingress_admission.rs",
        "local": torii / "ordinary_transaction_ingress.rs",
        "dispatch": torii / "routing.rs",
        "batch": torii / "lib_pipeline_handlers.rs",
        "tables": crates / "iroha_world_tables/src/lib.rs",
    }
    return {**queue.sources(iroha), **{k: path.read_text() for k, path in paths.items()}}


def lock_sites(q: str) -> str:
    """Track additional accesses in the main Queue implementation as well as known methods."""
    body = q[:start(q, "pub mod tests {")]
    names = ("fee_admission_reservations", "push_remove_lock", "remove_pending_hash_locked",
             "enqueue_prepared_admission", "release_published_fees")
    return "".join(line for line in body.splitlines(keepends=True)
                   if any(name in line for name in names))


def sections(src: dict[str, str]) -> dict[str, str]:
    s, gen, q = src["state"], src["generation"], src["queue"]
    ex, fence, read = src["consensus_executor"], src["fence"], src["readers"]
    local, dispatch = src["local"], src["dispatch"]
    return {
        # Each publication owner borrows the original generation counter.
        # A completed write consumes two numbers. The counter cannot wrap.
        "generation": (
            span(s, "    lane_lifecycle_lock: PublicationMutex,", "    view_lock_contention_log:")
            + span(s, "            lane_lifecycle_lock: PublicationMutex::default(),",
                   "            view_lock_contention_log:")
            + span(src["restore"], "        lane_lifecycle_lock: PublicationMutex::default(),",
                   "        view_lock_contention_log:")
            + items(s, "pub(crate) fn is_stable_state_view_generation(", "    fn state_view_publication(",
                    "    pub(crate) fn state_view_generation(")
            + items(gen, "pub(super) struct StateViewPublication<", "pub(super) struct StateViewGenerationWriteGuard<",
                    "impl<'state> StateViewPublication<'state> {", "impl Drop for StateViewGenerationWriteGuard<",
                    "impl Drop for StateViewPublication<")
        ),
        # Immediate and deferred acquisitions use the very same physical mutex.
        "mutex": items(fence, "pub struct PublicationMutex<", "pub struct PublicationGuard<",
                       "struct PhysicalPublicationGuard<", "impl<T> Drop for PhysicalPublicationGuard<",
                       "    pub(crate) fn try_release_into(", "    pub(crate) fn try_new(",
                       "    pub(crate) fn observe_release(", "    pub(crate) fn deferred_releases(",
                       "    fn wrap<'state>(", "    fn wrap_read_only<'state>(",
                       "pub struct DeferredPublicationFence<", "pub struct DeferredPublicationGuard<",
                       "impl<T> Drop for DeferredPublicationGuard<"),
        # Drop order of fields and explicit callback order on a deferred release.
        "unlock": items(src["unlock"], "    pub fn guard<T>(", "    pub fn deferred_batch(",
                        "    pub fn owns_batch(", "pub struct ReleaseGuard<", "struct SignalAfterRelease<",
                        "impl<'owner> SignalAfterRelease<", "impl Drop for SignalAfterRelease<",
                        "pub struct DeferredReleaseBatch {", "impl Drop for DeferredReleaseBatch {",
                        "pub struct DeferredRelease {", "impl Drop for DeferredRelease {",
                        "    pub fn release_deferred<R>(", "    pub fn try_release_into<R>("),
        "snapshot": (
            items(s, "    pub fn view(&self) -> StateView<", "    pub fn try_view(&self) -> Result<StateView<",
                  "    pub fn try_view_once(&self) -> Result<StateView<",
                  "    fn try_view_once_with_index_releases(")
            + items(read, "pub struct StateViewReleases<", "    pub(crate) fn new(state:",
                    "    pub(crate) fn try_view_once(", "    pub(super) fn try_view_retaining(")
            + items(src["indices"], "pub(super) struct LaneLifecycleReleases<", "impl<'state> LaneLifecycleReleases<")
            + items(src["view"], "pub enum StateViewError {", "impl From<ReleaseWait> for StateViewError {",
                    "impl From<mv::PublicationPreparationError<")
        ),
        # One shared field list drives both the read and publish macros. A field
        # is published by its own method or by the typed table operation, which
        # must reach the same original slot.
        "world": (
            items(s, "macro_rules! with_world_overlay_fields {", "macro_rules! build_world_view_from_fields {")
            + items(src["view"], "impl<K: mv::Key, V: mv::Value,", "impl<V: mv::CellValue,",
                    "    pub(super) fn try_view_retaining(")
            + items(src["fields"], "            pub(super) fn prepare_publication(",
                    "            pub(super) fn publish_prepared(")
            + declaration(src["fields"], "with_world_overlay_fields!(declare_world_acquisition);")
            + items(src["field"], "    fn begin_attached_publication(", "    pub(crate) fn prepare_publication(",
                    "    fn publication_slot_mut(", "    pub(crate) fn publish_prepared(",
                    "    pub(super) fn prepare_attached_table(", "    pub(super) fn publish_table(")
            + items(src["tables"], "macro_rules! acquire_tables {", "macro_rules! world_tables {")
            + item(src["hash_field"], "    pub(crate) fn publish_prepared(")
        ),
        # Membership has its own sequence in addition to the State generation.
        # A pinned miss excludes a committed retry only at the same sequence.
        "membership": (
            items(src["membership"], "    pub(crate) fn try_view_retaining(", "    pub struct TransactionsView<",
                  "    pub fn view(&self) -> TransactionsView<",
                  "        pub(crate) fn excludes_current_entrypoint(", "fn membership_at_cut<",
                  "    impl TransactionsReadOnly for TransactionsView<", "        fn publish_in_place(",
                  "        fn publish_prepared(mut self)", "        pub(crate) fn publish(self) -> PublishedTransactions<")
            + items(src["membership_slot"], "    pub(crate) fn publish_prepared(&mut self) {\n        assert!",
                    "    pub(crate) fn publish_prepared(&mut self) {\n        self.slot.")
        ),
        # Pin the full lexical scopes, including preflight, retries, guard lifetimes
        # between the base guard's excerpts, and release after the generation closes.
        "publisher": items(src["publish"], "pub(super) struct StatePublication<",
                           "    fn attempt_original_publication("),
        "attachment": (
            items(ex, "pub struct ExecutorContext {", "    pub fn attach_queue(", "    fn call<T>(",
                  "struct Worker<", "struct Live<", "fn run(context: &ExecutorContext,")
            + span(ex, "            Request::AttachQueue(queue, reply) => {",
                   "            Request::AttachFinalizedArchives(archives, reply) => {")
        ),
        "mutation": (
            lock_sites(q)
            + items(q, "    fn begin_selection(", "    fn resume_selection(", "    pub fn gossip_batch(",
                    "    pub(crate) fn due_first_gossip_batch(", "    pub(crate) fn fresh_gossip_batch(",
                    "    fn gossip_batch_from(", "    pub fn gossip_batch_with_state(",
                    "    pub(crate) fn gossip_dispatch_current(")
        ),
        "shared": (
            items(src["shared"], "pub struct IngressAdmission<", "impl QueuePrivacyRetirements {",
                  "impl Queue {", "impl<'state> IngressAdmission<")
            + item(src["gossip"], "    fn admit_gossip_chunk<")
        ),
        # Exact retry acknowledgments can bypass a fresh hold. Ordinary local
        # pushes enter through a State-bound helper or a shared admission.
        "retry": (
            items(q, "    pub(crate) fn contains_entrypoint_hash(", "    pub fn contains_exact_pending_input(",
                  "    pub fn route_plan_with_state(")
            + item(s, "    pub fn has_committed_entrypoint(")
            + items(src["torii"], "fn prepare_fresh_transaction_ingress(", "fn finish_fresh_transaction_preflight(")
            + items(local, "pub fn contains_exact_committed_input(", "pub(super) fn requires_separate_batch_admission(",
                    "fn lifecycle_input(",
                    "pub fn validate_retry_route(", "pub(crate) fn validate_retry_route_in_admission(",
                    "fn checked_retry_route(")
        ),
        "ingress": (
            items(src["torii"], "async fn submit_prepared_transaction_ingress(",
                  "fn submit_prepared_transaction_in_admission(")
            + items(src["batch"], "impl BatchEntryStatus {", "fn prepare_fresh_transaction_batch_ingress(",
                    "async fn dispatch_prepared_transaction_batch(", "fn dispatch_local_transaction_run(",
                    "fn record_local_batch_entry(")
            + items(local, "pub(crate) fn admit_in_admission(", "pub async fn submit(")
            + items(dispatch, "pub fn push_accepted_transaction_for_ingress_with_routing_plan(",
                    "impl IngressRouting {", "fn push_accepted_transaction_for_ingress_with_routing(",
                    "pub(crate) fn push_accepted_transaction_in_admission(", "fn ingress_push_outcome(")
        ),
    }


def check(src: dict[str, str]) -> None:
    queue.check(src)
    blocks = sections(src)
    if blocks.keys() != REVIEWED.keys():
        raise ValueError("review queue publication coverage")
    for name, block in blocks.items():
        if sha256(block.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review Iroha queue publication in {name}")


if __name__ == "__main__":
    check(sources(Path(sys.argv[1])))
    print("Reviewed Iroha queue publication, snapshot and physical guard sources match")
