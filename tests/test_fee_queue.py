# SPDX-License-Identifier: Apache-2.0
"""Offline mutation checks for the queue store and its integration boundaries."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_fee_queue as proof


class FeeQueue(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("fee queue checks require an Iroha workspace")
        cls.src = proof.sources(iroha)
        proof.check(cls.src)
        # The shared guard runs first and owns the original charge maps and methods.
        cls.blocks = {**proof.sections(cls.src),
                      "shared": proof.sponsor.sections(cls.src)["queue"],
                      "executor": proof.sponsor.rejection.fees.sections(cls.src)["quote"]}

    def mutations(self, group, name, changes):
        expected = {"shared": "sponsor fees in queue", "executor": "fee execution in quote"}.get(
            group, f"fee queue in {group}")
        for old, new in changes:
            with self.subTest(group=group, source=name, original=old):
                self.assertIn(old, self.src[name])
                self.assertIn(old, self.blocks[group])
                changed = self.src[name].replace(old, new)
                with self.assertRaisesRegex(ValueError, f"review Iroha {expected}$"):
                    proof.check({**self.src, name: changed})

    def test_store_shape_and_order(self):
        self.mutations("store", "queue", [
            ("type EntrypointHash = HashOf<TransactionEntrypoint>", "type EntrypointHash = Hash"),
            ("struct LiveFeeTotals<K>(BTreeMap<K, (usize, Option<Quantity>)>)", "struct LiveFeeTotals<K>(K)"),
            ("fee_admission_reservations: parking_lot::Mutex<FeeAdmissionReservationStore>", "omitted: ()"),
            ("FeeAdmissionReservationStore::default(),", "prepopulated(),"),
        ])
        self.mutations("store", "hash_order", [
            ("self.0.cmp(&other.0)", "other.0.cmp(&self.0)"),
            ("pub struct Hash([u8; Self::LENGTH])", "pub struct Hash(u8)"),
        ])
        self.mutations("store", "bigint", [("self.inner.bits()", "0")])

    def test_checked_prefixes_and_cache(self):
        self.mutations("shared", "queue", [
            ("lhs.checked_add(rhs)", "lhs.checked_sub(rhs)"),
            ("originals.try_fold(Quantity::zero()", "originals.rev().try_fold(Quantity::zero()"),
            ("::checked_add(&total, charge, context)", "::checked_add(&total, amount, context)"),
            ("::checked_add(total, amount, context)", "::checked_add(total, total, context)"),
            ("::checked_add(&sum, amount, context)", "::checked_add(&sum, &sum, context)"),
            ("total.mantissa().bit_len() + 4 *", "total.mantissa().bit_len() + 3 *"),
            ("MAX_DECIMAL_SCALE - total.scale()", "total.scale()"),
            ("< MAX_MANTISSA_BITS", "<= MAX_MANTISSA_BITS"),
            ("charges.iter().filter(|(_, amount)| !amount.is_zero())", "charges.iter()"),
            ("*count += 1;", "*count += 2;"),
            (".ok().filter(Self::order_independent)", ".ok()"),
            ("Self::order_independent(amount).then", "true.then"),
            ("(1, cached)", "(0, cached)"),
            ("charges.into_iter().filter(|(_, amount)| !amount.is_zero())", "charges.into_iter()"),
            ("*count -= 1;", "*count -= 0;"),
            ("if *count == 0", "if *count == 1"),
            ("self.0.remove(key);", ""),
            ("sum.checked_sub(amount).ok()", "sum.checked_add(amount).ok()"),
        ])

    def test_atomic_reservation_and_release(self):
        self.mutations("shared", "queue", [
            ("key.cmp(source)", "source.cmp(key)"),
            ("live_by_entrypoint: BTreeMap<EntrypointHash, LiveFeeHold>", "live_by_entrypoint: Unordered"),
            ("self.live_by_entrypoint.contains_key(&hash)", "false"),
            ("r.asset_charge(source)", "None"),
            ("r.window_charges.get(key)", "None"),
            ("r.relay_lease_charges.get(lease_id)", "None"),
            ("if required > available", "if required >= available"),
            (".asset_remaining\n                .get(source)", ".asset_charges.get(source)"),
            (".window_remaining\n                .get(key)", ".window_charges.get(key)"),
            (".relay_lease_remaining\n                .get(lease_id)", ".relay_lease_charges.get(lease_id)"),
            ("self.ensure_capacity(&reservation)?;", ""),
            ("self.assets.add(&reservation.asset_charges);", ""),
            ("self.windows.add(&reservation.window_charges);", ""),
            ("self.leases.add(&reservation.relay_lease_charges);", ""),
            ("reservation.asset_charges.into_iter().collect()", "Box::default()"),
            ("self.live_by_entrypoint.remove(hash)", "self.live_by_entrypoint.get(hash)"),
            ("self.assets.release(", "discard("),
            ("self.windows.release(&reservation.window_charges);", ""),
            ("self.leases.release(&reservation.relay_lease_charges);", ""),
        ])

    def test_direct_payer_quote(self):
        self.mutations("executor", "executor", [
            ("authority_charge_assets.insert(kind, bucket.asset.clone());", ""),
            ("relay_leases: BTreeMap::new(),", "relay_leases: other,"),
        ])
        self.mutations("shared", "queue", [
            ("let Some(transaction) = tx.external() else", "let Some(transaction) = None else"),
            ("self.nexus_fee_admission_observation_time_ms(tx)", "0"),
            ("Self::fee_admission_reservation_from_quote(", "other("),
            ("transaction.authority(),\n                    next_block_height,", "other, 0,"),
            ("if account != beneficiary", "if false"),
            ("authority_charge_assets.get(&charge.kind)", "None"),
            ("FeeReservationAssetSource::Authority(asset_id.clone())", "other"),
            ("&charge.max_bound,\n                        \"per-authority-asset charge\"", "&zero, \"x\""),
            ("authority_balances.get(asset_id)", "None"),
            ("asset_remaining.insert(source, available);", ""),
        ])

    def test_sponsor_aggregation_and_leases(self):
        self.mutations("shared", "queue", [
            ("totals.insert(charge.asset_definition_id.clone(), total);", ""),
            ("&charge.max_bound,\n            \"per-asset charge\"", "&zero, \"x\""),
            ("capacities.get(asset_definition_id)", "None"),
            (".checked_sub(&capacity.reserve_floor)", ".checked_add(&capacity.reserve_floor)"),
            ("asset_remaining.insert(source, available_vault);", ""),
            ("budget.asset_definition_id == *asset_definition_id", "true"),
            ("next_block_height.saturating_sub(1) / budget.epoch_length_blocks.get()", "0"),
            ("height: next_block_height,", "height: 0,"),
            ("capacity.block_remaining.clone()", "zero"),
            ("capacity.program_epoch_remaining.clone()", "zero"),
            ("capacity.beneficiary_epoch_remaining.clone()", "zero"),
            ("window_charges.insert(key.clone(), amount.clone());", ""),
            ("window_remaining.insert(key, remaining);", ""),
            ("relay_lease_reservation_maps(program_id, &sponsor_charges, relay_leases)?", "empty()"),
            ("sponsor_charges.get(&asset_definition_id)", "None"),
            (".get(&selection.lease_id)", ".get(&other)"),
            ("::checked_add(&current, charge, \"per-lease charge\")", "::checked_add(charge, charge, \"x\")"),
            ("relay_lease_remaining.insert(selection.lease_id, selection.remaining.clone())", "None"),
            ("&& previous != selection.remaining", "&& false"),
        ])

    def test_checked_identity(self):
        self.mutations("identity", "tx", [
            ("state.has_entrypoint(self.hash_as_entrypoint())", "false"),
            ("state.has_entrypoint(reveal.signed_transaction().hash_as_entrypoint())", "false"),
            (".get_or_init(|| self.entrypoint().hash())", ".get_or_init(|| other)"),
            ("TransactionEntrypoint::External(entrypoint) => Some(entrypoint)", "other => None"),
            ("Some(entrypoint.signed_transaction())", "None"),
        ])
        self.mutations("identity", "state", [("self.transactions().get(&hash).is_some()", "false")])
        self.mutations("identity", "ballot", [("let hash = tx.hash_as_entrypoint();", "let hash = other;")])

    def test_snapshot_and_route(self):
        self.mutations("quote", "executor", [
            ("pub authority_charge_assets: BTreeMap<FeeChargeKind, AssetId>", "pub assets: ()"),
            ("pub relay_leases: BTreeMap<AssetDefinitionId, FeeSponsorRelayLeaseCapacity>", "pub relay: ()"),
            ("authority_buckets: FeeComponents<AuthorityFeeBucket>", "buckets: ()"),
        ])
        self.mutations("quote", "queue", [
            (".saturating_add(self.effective_tx_time_to_live(tx))", ".saturating_add(other)"),
            ("Self::duration_to_millis(deadline)", "0"),
        ])
        self.mutations("quote", "routing", [
            ("*scope = RootScopeReadScope::FeeQuote;", ""),
            ("if let Some(scope) = reused", "if let Some(scope) = None"),
        ])
        self.mutations("route", "queue", [
            ("resolve_routing_decision(plan.coordinator.route,", "resolve_routing_decision(other,"),
            ("ensure_routing_plan_active_at_height(&plan, nexus, block_height)?;", ""),
            ("tracked.as_accepted().entrypoint_bytes() != tx.entrypoint_bytes()", "false"),
            ("if !self.nexus_routing_matches(nexus) {", "if false {"),
            ("*self.routing_policy.read() == nexus.routing_policy", "true"),
            ("&& self.per_lane.len() == lanes.len()", ""),
            ("*stored == expected", "true"),
            ("limits.teu_capacity = teu_capacity.get();", ""),
        ])
        self.mutations("route", "policy_route", [
            ("super::ensure_routing_plan_active_at_height(&plan, nexus, next_height)?;", ""),
        ])

    def test_shared_reads_are_bound_to_route_registry_and_frame(self):
        self.mutations("permission", "queue", [
            ("|prior| prior.lane != lane_id || prior.dataspace != dataspace_id", "|prior| prior.lane != lane_id"),
            ("&self.view.nexus,\n                self.next_block_height,", "&self.view.nexus,\n                0,"),
            ("self.lanes.contains(lane)", "true"),
            ("self.reads.as_deref_mut().map(|reads| &mut reads.fees)", "None"),
            ("    fees: IngressFeeReads,", "    fees: other,"),
        ])
        self.mutations("permission", "state", [
            ("if consensus_lane_dataspace_at_height(lane_id, nexus, block_height) != Some(dataspace_id) {",
             "if false {"),
            ("    nexus_active_lane_dataspace_at_height(lane_id, nexus, block_height)\n}", "    other\n}"),
        ])
        self.mutations("prepare", "queue", [
            ("access.gossip_frame = resources.gossip_frame;", "access.gossip_frame = other;"),
            ("original.digest_for(&checked.as_accepted().entrypoint_bytes())", "Some(original.digest)"),
            ("Hash::new(tx.entrypoint_bytes().as_slice())", "Hash::new([])"),
        ])
        self.mutations("prepare", "gossip", [
            ("Arc::ptr_eq(self.bytes, bytes).then_some(self.digest)", "Some(self.digest)"),
            ("digest: Hash::new(bytes.as_slice()),", "digest: other,"),
        ])
        self.mutations("prepare", "tx", [("norito::encode_canonical(self.entrypoint())", "other()")])
        self.mutations("manifest", "queue", [
            ("&& Arc::ptr_eq(&previous.0, &source)", ""),
            ("if eligible.lane == lane_id\n            && eligible.dataspace == dataspace_id\n            && let",
             "if let"),
            ("source.ensure_lane_ready(lane_id)?;", ""),
            ("self.0.as_deref()", "None"),
            ("    LaneManifestRegistryHandle,\n    Option<Arc<LaneManifestStatus>>,", "    Option<Arc<LaneManifestStatus>>,"),
        ])
        self.mutations("manifest", "governance", [
            ("if status.dataspace != dataspace_id {", "if false {"),
            ("self.ensure_lane_ready(*eligible_lane)?;", ""),
            ("Ok(target_rules.or(fallback_rules))", "Ok(None)"),
            ("self.statuses.get(&lane_id)", "None"),
        ])
        self.mutations("ingress", "queue", [
            ("let mut reads = AdmissionReads::default();", "let mut reads = other;"),
        ])

    def test_authority_and_exceptions(self):
        self.mutations("permission", "queue", [
            ("self.view.world().accounts().get(authority).is_some()", "true"),
            ("match allows_unregistered_authority_with_selection(", "match other("),
            ("if keepalive.is_some()", "if true"),
        ])
        self.mutations("permission", "recognition", [
            ("registration.clone().build(authority).id == *authority", "true"),
            ("authority.single_key_algorithm() == Ok(iroha_crypto::Algorithm::Ed25519)", "true"),
            ("instructions_allow_multisig_envelope_authority_with_selection(instructions, selection)", "Ok(true)"),
        ])
        self.mutations("permission", "keepalive", [("if only.as_any().is::<Keepalive>()", "if true")])
        self.mutations("permission", "shape", [("let [only] = instructions.as_ref() else", "let [only, ..] = instructions.as_ref() else")])

    def test_preparation(self):
        self.mutations("prepare", "queue", [
            ("self.admit_anonymous_ballot_in_view(tx, routing_plan, view, teu_backlog)", "other()"),
            ("if actual != expected &&", "if false &&"),
            ("tx.into_checked(view)", "unchecked(tx)"),
            ("state_view_height_for_routing(view).checked_add(1)", "Some(0)"),
            ("state_access.check_includable_transaction(checked.as_accepted())", "Ok(())"),
            ("if !state_access.authority_exists(transaction.authority())", "if false"),
            ("state_access.check_private_settlement_carrier(transaction)", "Ok(())"),
            ("match state_access.recheck_external_nexus_fee_admission(", "match other("),
            ("if !manifest_authority_eligible_lanes.contains(&lane_id)", "if false"),
            ("if !validators.contains(&authority_i105)", "if false"),
            ("Self::enforce_manifest_quorum(&alias, authority_rules, &checked)", "Ok(())"),
            ("Self::enforce_manifest_protected_namespaces(&alias, policy_rules, &checked)", "Ok(())"),
            ("Self::enforce_runtime_upgrade_hook(&alias, policy_rules, &checked)", "Ok(())"),
            ("self.enqueue_prepared_admission(prepared, telemetry, &view.execution_budget())?", "other"),
        ])

    def test_manifest_and_ingress(self):
        self.mutations("manifest", "queue", [
            ("validators.contains(*account)", "true"),
            ("if approved < required", "if false"),
            ("if !approvals.insert(canonical)", "if false"),
            ("&& !ids.contains(trimmed)", "&& false"),
            ("&& Arc::ptr_eq(source, manifests)", "&& true"),
            ("extract_directory_authority_domains(world, authority, now_ms)", "Ok(vec![])"),
        ])
        self.mutations("ingress", "queue", [
            ("accepted += 1;", "accepted = 0;"),
            ("if local.plan != *advertised", "if false"),
            ("self.push_with_lane_internal(tx, state_view)", "other()"),
            ("self.push_in_fenced_view(", "other("),
        ])

    def test_enqueue_and_rollback(self):
        self.mutations("enqueue", "queue", [
            ("let _resident_mutation = ledger.mutation();", ""),
            ("let writer = self.push_remove_lock.lock();", "let writer = ();"),
            ("let _guard = writer;", "drop(writer);"),
            ("if self.txs.contains_key(&hash) {\n                    return Err(Self::refused(Error::IsInQueue, checked));", "if false {"),
            ("QueuedTransaction::reserve(ledger, encoded_len, partition)", "Ok(other)"),
            ("let Some(incarnation) = self.advance_pending_ownership_generation(hash)", "let Some(incarnation) = Some(0)"),
            ("self.fee_admission_reservations.lock().reserve(hash, hold)", "Ok(())"),
            ("if !self.insert_pending_order_locked(", "if other("),
            ("                    self.fee_admission_reservations.lock().release(&hash);", ""),
            ("self.routing_plans.insert(hash, routing_plan);", ""),
        ])
        self.mutations("enqueue", "incarnation", [
            ("self.pending_ownership_generation.load(Ordering::Acquire)", "0"),
        ])
        self.mutations("enqueue", "order", [
            ("self.fifo.contains_key(&incarnation) || self.frames.contains_key(&entry.frame)", "false"),
            ("self.frames.insert(entry.frame, incarnation);", ""),
        ])
        self.mutations("enqueue", "resident", [
            (".refund_estimate(self.partition, self.estimated_bytes)", ".refund_estimate(self.partition, 0)"),
        ])

    def test_release_and_retirement(self):
        self.mutations("release", "queue", [
            ("self.txs.remove(&hash).map(|(_, tx)| tx)", "None"),
            ("self.remove_pending_order_locked(tx.incarnation());", ""),
            ("self.pending_ballots.lock().release(&hash);", ""),
            ("\n        self.fee_admission_reservations.lock().release(&hash);", ""),
            ("let mut fees = self.fee_admission_reservations.lock();", "let mut fees = other;"),
            ("fees.release(hash);", ""),
        ])
        self.mutations("release", "resident", [("let guard = self.push_remove_lock.lock();", "")])
        self.mutations("release", "order", [("self.frames.remove(&entry.frame);", "")])
        self.mutations("retirement", "queue", [
            ("now >= deadline", "now > deadline"),
            (".expired(now, self.expired_cull_batch.get())", ".expired(now, 0)"),
            ("tx.is_in_blockchain(view) || self.is_expired(tx.as_accepted())", "false"),
            ("GossipEntryState::Committed => committed.push(hash)", "GossipEntryState::Committed => ()"),
            ("self.remove_committed_hashes(committed, backpressure_telemetry);", ""),
            ("keepalive::needs_fresh_carrier(candidate, wall_ms, clock.due_work_max_lag_ms)", "false"),
        ])
        self.mutations("retirement", "order", [("*deadline <= now", "*deadline < now")])

    def test_fence_and_publication(self):
        self.mutations("fence", "state", [
            ("|| self.lock_lane_lifecycle_work_admission()", "|| ()"),
            ("let _guard = acquire();", ""),
        ])
        self.mutations("fence", "fence", [("guard: Some(self.mutex.lock())", "guard: None")])
        self.mutations("journal", "payload", [
            ("self.network_entrypoints().map(TransactionEntrypoint::hash)", "empty()"),
        ])
        self.mutations("journal", "witnessed", [("self.valid.as_ref().network_input_hashes()", "empty()")])
        self.mutations("journal", "consensus_executor", [
            ("publication_queue: self.queue.clone(),", "publication_queue: None,"),
            ("self.commit_with(block, qc, StateBlock::try_publish_with_queue_fees)", "other()"),
            ("match publish(overlay, fees)", "match publish(overlay, None)"),
            ("queue.remove_committed_hashes_with_state(", "other("),
        ])
        self.mutations("publication", "publish", [
            ("self.attempt_original_publication(&mut original, fees)", "self.attempt_original_publication(&mut original, None)"),
            (".and_then(|_| admission_fence.take())", ".and_then(|_| None)"),
            ("world.publish_prepared();", ""),
            ("queue.release_published_fees(hashes);", "queue.release_published_fees(&[]);"),
        ])


if __name__ == "__main__":
    unittest.main()
