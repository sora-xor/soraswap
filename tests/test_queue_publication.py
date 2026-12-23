# SPDX-License-Identifier: Apache-2.0
"""Offline mutations of State-bound queue admission and publication sources."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_queue_publication as proof


class QueuePublication(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("queue publication checks require an Iroha workspace")
        cls.src = proof.sources(iroha)
        proof.check(cls.src)
        cls.parts = proof.sections(cls.src)
        cls.base = proof.queue.sections(cls.src)

    def mutate(self, group, source, changes, *, base=False):
        parts = self.base if base else self.parts
        label = "fee queue" if base else "queue publication"
        for old, new in changes:
            with self.subTest(group=group, source=source, original=old):
                self.assertIn(old, parts[group])
                self.assertIn(old, self.src[source])
                mutated = self.src[source].replace(old, new)
                with self.assertRaisesRegex(ValueError, f"review Iroha {label} in {group}$"):
                    proof.check({**self.src, source: mutated})

    def test_generation(self):
        self.mutate("generation", "state", [
            ("before == after && after.is_multiple_of(2)", "before == after"),
            ("self.view_generation.load(Ordering::Acquire)", "self.view_generation.load(Ordering::Relaxed)"),
            ("StateViewPublication::new(&self.view_generation, &self.publication_notify)", "other()"),
            ("view_generation: AtomicU64::new(0)", "view_generation: AtomicU64::new(1)"),
        ])
        self.mutate("generation", "restore", [
            ("view_generation: AtomicU64::new(0)", "view_generation: AtomicU64::new(1)"),
        ])
        self.mutate("generation", "generation", [
            ("before % 2, 0", "before % 2, 1"),
            (".checked_add(2)", ".checked_add(1)"),
            ("compare_exchange(before, before + 1,", "compare_exchange(before, before + 2,"),
            ("self.generation.fetch_add(1, Ordering::AcqRel)", "self.generation.load(Ordering::Acquire)"),
            ("*self.changed = true;", ""),
            ("self.publication.notify_waiters();", ""),
        ])

    def test_physical_mutex(self):
        self.mutate("mutex", "fence", [
            ("inner: parking_lot::Mutex<T>", "inner: Other<T>"),
            ("guard: Option<parking_lot::MutexGuard<'state, T>>", "guard: Option<()>"),
            ("parking_lot::MutexGuard::unlock_fair(guard);", "forget(guard);"),
            ("drop(guard);", "forget(guard);"),
            (".try_release_into(batch, drop)", ".try_release_into(batch, forget)"),
            ("self.wrap_read_only(guard)", "other(guard)"),
            ("inner: self.released.guard(PhysicalPublicationGuard {", "inner: other.guard(PhysicalPublicationGuard {"),
            ("guard.try_release_into(self.releases).is_ok()", "true"),
        ])

    def test_release_sequence(self):
        self.mutate("unlock", "unlock", [
            ("inner: T,\n    signal: SignalAfterRelease<'owner>,", "signal: SignalAfterRelease<'owner>,\n    inner: T,"),
            ("self.notification.released(self.poison.observe());", ""),
            ("if self.released {", "if true {"),
            ("self.notification.released(self.poisoned);", ""),
            ("if !self.signal.notification.owns_batch(batch)", "if false"),
            ("self.batch.released = true;", ""),
            ("let result = release(self.inner);\n        drop(record);",
             "drop(record);\n        let result = release(self.inner);"),
            ("armed: true,", "armed: false,"),
            ("if self.armed {", "if false {"),
            ("let poisoned = self.poison.observe();\n        let deferred", "let poisoned = false;\n        let deferred"),
            ("let cleanup = release(self.inner);\n        (cleanup, self.signal.defer())",
             "let signal = self.signal.defer();\n        (release(self.inner), signal)"),
        ])

    def test_one_stable_snapshot(self):
        self.mutate("snapshot", "state", [
            ("let generation_release = self.state_write_lock.observe_release();", "let generation_release = other;"),
            ("if !generation_before.is_multiple_of(2)", "if false"),
            ("self.block_hashes.try_view_retaining(&mut releases.hashes)?", "other()"),
            (".try_view_retaining(&mut releases.world, DataSpaceCatalog::default())?", ".view()"),
            (".try_view_retaining(&mut releases.membership)?", ".view()"),
            ("let generation_after = self.state_view_generation();", "let generation_after = generation_before;"),
            ("if !is_stable_state_view_generation(generation_before, generation_after)", "if false"),
            ("publication_generation: generation_after,", "publication_generation: 0,"),
        ])
        self.mutate("snapshot", "readers", [
            (".try_view_once_with_index_releases(&mut self.lifecycle)", ".try_view_once()"),
            ("concread::bptree::OwnedWriteError::Busy => StateViewError::Busy(wait)", "other => terminal"),
        ])
        self.mutate("snapshot", "indices", [
            ("membership: state.transactions.reader_release_batch()", "membership: other"),
            ("world: view_acquisition::WorldReadReleases::new(&state.world)", "world: other"),
        ])
        self.mutate("snapshot", "view", [
            ("mv::PublicationPreparationError::Changed => Self::Changed", "other => Self::Busy(wait)"),
        ])

    def test_world_and_hash_fields(self):
        self.mutate("world", "state", [
            ("            fee_sponsor_vaults,\n            fee_sponsor_budget_counters,", ""),
            ("&$state.$prefix, &mut $releases.$prefix", "&other.$prefix, &mut $releases.$prefix"),
            ("&$state.$suffix, &mut $releases.$suffix", "&other.$suffix, &mut $releases.$suffix"),
        ])
        self.mutate("world", "view", [
            ("self.try_view_retaining(releases).map_err(Into::into)", "Ok(self.view())"),
            ("with_world_overlay_fields!(build_world_view_from_fields, self, releases, catalog)", "other()"),
        ])
        self.mutate("world", "fields", [
            ("$(world_field_operation!(fields.$prefix, publish_table, publish_prepared);)*", ""),
            ("$(world_field_operation!(fields.$suffix, publish_table, publish_prepared);)*", ""),
            ("$(world_field_operation!(fields.$privacy, prepare_attached_table, prepare_publication);)*", ""),
            ("self.publication.finish_publication();", ""),
        ])
        self.mutate("world", "field", [
            ("self.publication_slot_mut().publish_prepared();", ""),
            ("self.publication_slot_mut().publish_table();", ""),
            ("self.begin_attached_publication().prepare_attached_table();", ""),
            ("self.phase = Some(Phase::Publishing(block.into_publication()));", ""),
        ])
        self.mutate("world", "tables", [
            ("mv::BlockPublication::publish_prepared(self);", ""),
            ("mv::BlockPublication::prepare_publication(self);", ""),
            ("{ $target.$persisted.$table() }", "{ $target.$persisted.$local() }"),
            ("{ $target.$other.$local() }", "{}"),
        ])
        self.mutate("world", "hash_field", [
            ("slot.map_preserving_release(|s| s.into_prepared().publish())", "other()"),
        ])

    def test_membership_visibility(self):
        self.mutate("membership", "membership", [
            ("if before & 1 != 0", "if false"),
            ("if before != self.publication_sequence.load(Ordering::Acquire)", "if false"),
            ("membership_at_cut(self.latest_block.as_deref(), &self.blocks, false, key)", "None"),
            ("!undo_latest && latest.transactions.contains(key)", "false"),
            ("*height < latest.height", "*height <= latest.height"),
            (".store(next - 1, Ordering::Release)", ".store(next, Ordering::Release)"),
            ("self.block.latest_block_ref.swap(Some(current.clone()))", "None"),
            (".store(next, Ordering::Release)", ".store(next - 1, Ordering::Release)"),
            ("self.publication_sequence.load(Ordering::Acquire) == self.observed_sequence", "true"),
            ("&& self.get(hash).is_none()", ""),
            ("observed_sequence: before,", "observed_sequence: 0,"),
        ])
        self.mutate("membership", "membership_slot", [
            ("_retirement: slot.into_prepared().publish(),", "_retirement: other,"),
            ("self.slot.publish_prepared();", "self.slot.release();"),
        ])

    def test_publisher_scopes(self):
        self.mutate("publisher", "publish", [
            ("let _commit = original.commit_fence.lock();", ""),
            ("original.predecessor_generation != Some(generation)", "false"),
            ("let _state_commit_lock = commit_fence.lock();", ""),
            ("predecessor_generation.is_some_and(|expected| expected != current_generation)", "false"),
            ("predecessor_generation.get_or_insert(current_generation);", ""),
            ("effect_locks.release_writers();", ""),
            ("drop(autoscale_lifecycle_guard);", "keep(autoscale_lifecycle_guard);"),
            ("drop(_state_commit_lock);", ""),
            ("*published = true;", ""),
        ])

    def test_physical_queue_identity(self):
        self.mutate("attachment", "consensus_executor", [
            ("Request::AttachQueue(queue, reply))", "Request::AttachQueue(other, reply))"),
            ("let state = Arc::clone(&context.state);", "let state = other;"),
            ("queue: context.queue.clone(),", "queue: None,"),
            ("!Arc::ptr_eq(original, &queue)", "false"),
            ("self.queue = Some(queue);", "self.queue = None;"),
            ("worker.serve(request);", ""),
        ])

    def test_mutation_lock_sites(self):
        self.mutate("mutation", "queue", [
            ("(!self.admission_faulted()).then_some(guard)", "Some(guard)"),
            ("tracked.is_in_blockchain(state_view)", "false"),
            ("tx.incarnation() == *incarnation", "true"),
            ("|| crate::state::is_stable_state_view_generation(", "|| other("),
            ("self.gossip_batch_from(&[GossipList::Due, GossipList::Fresh], n, state_view)", "other()"),
            ("self.gossip_batch_from(&[GossipList::Fresh], n, state_view)", "other()"),
        ])
        extra = "fn extra(q: &Queue) { let _fees = q.fee_admission_reservations.lock(); }\n"
        with self.assertRaisesRegex(ValueError, "review Iroha queue publication in mutation$"):
            proof.check({**self.src, "queue": extra + self.src["queue"]})

    def test_held_view_and_shared_push(self):
        self.mutate("shared", "shared", [
            ("self.with_synced_routing_view(state, alignment, |view|", "other(|view|"),
            ("let value = admit(&mut admission);", "let value = other;"),
            ("self.operations -= 1;", ""),
            ("reads: &mut self.reads,", "reads: other,"),
            ("!self.queue.is_expired(transaction)\n            && !self", "!self.queue.is_expired(transaction)\n            && self"),
            (".excludes_current_entrypoint(&transaction.hash_as_entrypoint())", ".other()"),
            ("                    gossip_frame,\n                    ..resources", "                    ..resources"),
            ("let _guard = queue.push_remove_lock.lock();", ""),
            ("!tracked.is_in_blockchain(self.view)", "true"),
            ("queue.push_in_fenced_view(", "other("),
            ("if local.plan != *advertised", "if false"),
        ])
        self.mutate("shared", "gossip", [
            (".with_unpublished_ingress_admission(state, operations,", ".other("),
            ("admission.admit_gossip(tx, input.advertised_plan, Some(&input.frame))", "other()"),
            ("if shared.is_err() && !stopped", "if true"),
            (".admit_gossip_with_state(tx, state, input.advertised_plan)", ".other()"),
        ])

    def test_retry_is_not_a_new_hold(self):
        self.mutate("retry", "queue", [
            ("tracked.as_accepted().entrypoint_bytes() == transaction.entrypoint_bytes()", "true"),
            ("!tracked.is_in_blockchain(&view)", "true"),
        ])
        self.mutate("retry", "local", [
            ("if receipt.block().hash() != hash", "if false"),
            ("exact |= original == transaction;", "exact = true;"),
            ("if occurrences != 1 || capture()? != Some((height, hash))", "if false"),
            ("if &current != expected", "if false"),
            ("admission.requires_separate_replay_check(transaction)\n        || ", ""),
            ("|| lifecycle_input(transaction.entrypoint()).is_some()", ""),
            ("TransactionEntrypoint::SealedReveal(reveal) => reveal.signed_transaction(),",
             "TransactionEntrypoint::SealedReveal(_) => return None,"),
            (".downcast_ref::<ApplyThresholdKeyLifecycleCertificateV1>()", ".downcast_ref::<Other>()"),
        ])
        self.mutate("retry", "torii", [
            ("!app.queue.is_expired(&transaction) && committed(transaction.entrypoint())?", "true"),
        ])

    def test_local_ingress_paths(self):
        self.mutate("ingress", "torii", [
            ("if (committed_replay && !app.queue.is_expired(&transaction))", "if committed_replay"),
            ("|| admission.contains_exact_pending_input(&transaction)", "|| true"),
            ("ordinary_transaction_ingress::admit_in_admission(", "other("),
        ])
        self.mutate("ingress", "batch", [
            (".with_ingress_admission(app.state.as_ref(), operations,", ".other("),
            ("admission.route_plan(&transaction)", "other()"),
            ("match submit_prepared_transaction_in_admission(", "match other("),
            ("separate = dispatched.separate;", "separate = false;"),
            ("if ordinary_transaction_ingress::requires_separate_batch_admission(admission, &prepared.transaction) {",
             "if false {"),
            ("if ordinary_transaction_ingress::requires_separate_batch_admission(\n", "if other(\n"),
            ("if status.status == StatusCode::ACCEPTED {", "if true {"),
            ("Err(error) => Self::from_response(error.into_response()),", "Err(_) => Self::other(),"),
            ("status: response.status(),", "status: StatusCode::ACCEPTED,"),
        ])
        self.mutate("ingress", "local", [
            ("routing::push_accepted_transaction_in_admission(", "other("),
            ("routing::push_accepted_transaction_for_ingress_with_routing_plan(", "other("),
        ])
        self.mutate("ingress", "dispatch", [
            ("Self::Planned(plan) => planned(value, plan)", "Self::Planned(_) => derived(value)"),
            ("queue.push_with_lane_with_state(tx, state.as_ref())", "other()"),
            ("queue.push_with_lane_with_state_and_routing_plan(tx, state.as_ref(), plan)", "other()"),
            ("admission.push(accepted_tx, routing_plan)", "other()"),
        ])

    def test_composed_guard_covers_inner_lock_intervals(self):
        self.mutate("fence", "state", [
            ("let _guard = acquire();", "drop(acquire());"),
            ("Ok(view) => return Ok(consume(view))", "Ok(view) => return Ok(early(view))"),
        ], base=True)
        self.mutate("enqueue", "queue", [
            ("let _resident_mutation = ledger.mutation();", ""),
            ("self.fee_admission_reservations.lock().reserve(hash, hold)", "Ok(())"),
            ("                    self.fee_admission_reservations.lock().release(&hash);", ""),
        ], base=True)
        self.mutate("release", "queue", [
            ("let mut fees = self.fee_admission_reservations.lock();", "let mut fees = other;"),
            ("fees.release(hash);", ""),
        ], base=True)
        self.mutate("publication", "publish", [
            ("lifecycle_fence: state.lane_lifecycle_lock.defer_notifications()", "lifecycle_fence: other"),
            ("write_fence: state.state_write_lock.defer_notifications()", "write_fence: other"),
            ("commit_fence: state.state_commit_lock.defer_notifications()", "commit_fence: other"),
            ("if pending_autoscale_lifecycle.is_some()", "if false"),
            (".filter(|(_, hashes)| !hashes.is_empty())", ".filter(|_| false)"),
            (".map(|fence| fence.lock());", ".map(|fence| drop(fence.lock()));"),
            ("let _state_write_lock = write_fence.lock();", "drop(write_fence.lock());"),
            ("let _view_generation = publication_notice.begin();", "drop(publication_notice.begin());"),
            ("world.publish_prepared();", ""),
            ("queue.release_published_fees(hashes);", "queue.release_published_fees(&[]);"),
            ("block_hashes.publish_prepared();", ""),
        ], base=True)


if __name__ == "__main__":
    unittest.main()
