# SPDX-License-Identifier: Apache-2.0
"""Offline mutation tests for the rejection fee source correspondence."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_rejection_fees as proof


class RejectionFees(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("fee source checks require an Iroha workspace")
        cls.src = proof.sources(iroha)
        proof.check(cls.src)
        cls.blocks = proof.sections(cls.src)

    def mutations(self, section, changes):
        for name, old, new in changes:
            with self.subTest(section=section, source=name, original=old):
                self.assertIn(old, self.blocks[section])
                self.assertIn(old, self.src[name])
                changed = self.src[name].replace(old, new)
                with self.assertRaisesRegex(ValueError, f"review Iroha rejection fees in {section}$"):
                    proof.check({**self.src, name: changed})

    def test_shared_direct_fee_guard(self):
        for group, name, old in [
            ("bytes", "signed", "fee_metered_draft_bytes(transaction.payload(), &transaction.authority_witness)"),
            ("bytes", "signed", "let witness = witness.try_encoded_len()?;"),
            ("owner", "executor", "state_transaction.close_execution_fee_meter();"),
            ("settle", "executor", "state_transaction.record_execution_fee_instructions(instructions.len(), used)?;"),
            ("meter", "meter", "work.gas.checked_add(gas)"),
            ("meter", "controller", "state_transaction.reserve_execution_fee_authority_controller("),
            ("gas", "executor", "effective_limit.saturating_sub(runtime.remaining_gas())"),
            ("limits", "executor", "actual > limit"),
            ("pipeline", "executor", "max_bound: qty.clone()"),
            ("nexus", "executor", "Burn::asset_quantity(fee.clone(), payer_asset)"),
            ("pin", "sorafs", "treasury_account_id.clone(),\n        amount.clone()"),
        ]:
            with self.subTest(group=group):
                with self.assertRaisesRegex(ValueError, f"review Iroha fee execution in {group}$"):
                    proof.check({**self.src, name: self.src[name].replace(old, "other")})

    def test_external_identity(self):
        self.mutations("identity", [
            ("signed", "#[codec(index = 0)]\n        External(SignedTransaction)",
             "#[codec(index = 1)]\n        External(SignedTransaction)"),
            ("signed", "authority_witness: witness,", "authority_witness: other,"),
            ("signed", "self.payload.authority()", "other()"),
            ("signed", "&self.payload.fee_payment", "&other.fee_payment"),
            ("signed", "let entry_hash = self.expect_entrypoint_hash();", "let entry_hash = other;"),
            ("signed", "self.expect_entrypoint_hash()\n    }", "other()\n    }"),
            ("signed", "Self::External(transaction) => transaction.hash_as_entrypoint()", "other"),
            ("signed", "_ => self.hash(),", "_ => other(),"),
            ("signed", "let external = ExternalEntrypointRef(self.payload());", "let external = other;"),
            ("signed", "HashOf::new(&ExternalEntrypointRef(&self.payload))", "other()"),
            ("signed", "HashOf::try_new(&external)?", "other()?"),
            ("signed", "norito::core::write_enum_tag(writer, 0)?;", "other()?;"),
            ("signed", "norito::core::write_len_prefixed(writer, self.0)?;", "other()?;"),
            ("signed", "norito::core::write_len_prefixed(writer, &EncodedField(self.0))?;", "other()?;"),
            ("signed", "HashOf::try_new(&EncodedExternalEntrypoint(&payload))?", "other()?"),
        ])

    def test_prepared_identity_and_memo(self):
        self.mutations("identity", [
            ("signed", ".get_or_try_compute(|| self.compute_entrypoint_hash())", ".other()"),
            ("signed", "Ok(*self.0.get_or_init(|| hash))", "Ok(other)"),
            ("signed", "self.transaction.entrypoint_hash.0.set(self.hash)", "other()"),
            ("signed", "None => self.compute_entrypoint_hash()?", "None => other()?"),
            ("signed", "core::ptr::eq(self.transaction, transaction)", "false"),
            ("signed", "self.entrypoint_hash = EntrypointHashMemo::default();", ""),
            ("signed", "hash: entrypoint,", "hash: other,"),
        ])

    def test_local_refusal_and_effect_limits(self):
        self.mutations("attempt", [
            ("attempt", "core::mem::replace(self, Self::RefusedOwnerMoved)", "core::mem::take(self)"),
            ("attempt", "Self::Ready => Ok(())", "Self::RefusedOwnerMoved => Ok(())"),
            ("attempt", "Self::Deferred(reason) => ExecutionAttemptError::Deferred(reason)",
             "Self::Deferred(reason) => ExecutionAttemptError::Rejected(reason)"),
            ("attempt", "self.world.execution_deferral.borrow_mut().ensure_ready()", "Ok(())"),
            ("storage", "*self.local_storage_refusal = Some(error);", ""),
        ])
        self.mutations("effects", [
            ("effects", "EffectFault::Instructions { .. } | EffectFault::Bytes { .. }",
             "EffectFault::Instructions { .. }"),
            ("effects", "root.closed = true;", ""),
            ("effects", "root.fault.is_none()", "true"),
        ])

    def test_rejection_transfer_preflight(self):
        self.mutations("preflight", [
            ("executor", ".then(|| self.into_quote())", ".then(|| other)"),
            ("tail", "if tails.len() > 2", "if false"),
            ("tail", "tails.len() > limits.max_deltas", "false"),
            ("tail", "FeeDebitSource::Account(account) if account == authority", "FeeDebitSource::Account(account)"),
            ("tail", "to: &receiver,", "to: payer,"),
            ("tail", "Err(state.defer_execution(reason))", "Ok(())"),
            ("tail_state", "self.tx_call_hash != Some(hash)", "false"),
            ("quota", "Some(SourceQuotaFailure::Intrinsic) => Ok(true)", "Some(SourceQuotaFailure::Intrinsic) => Ok(false)"),
        ])

    def test_source_and_business_rollback(self):
        self.mutations("source", [
            ("network", "if captured_native != routing", "if false"),
            ("network", "NetworkRowSlot::prepare(&mut self.rows, &mut self.network_resolved, index)?",
             "NetworkRowSlot::prepare(&mut self.rows, &mut self.network_resolved, 0)?"),
            ("network", "slot.retain(row);", ""),
            ("network", '.ok_or("missing authenticated genesis source")', ".or(entries.first()).ok_or(other)"),
            ("network", "transaction.current_entrypoint_index = Some(index);", ""),
            ("network", "transaction.world.current_dataspace_id != Some(route.dataspace_id)", "false"),
            ("capacity", "self.original_fastpq_invocation_source != Some(source)", "false"),
        ])
        self.mutations("rollback", [
            ("network", "return Err(ExecutionAttemptError::Deferred(reason));", "return Ok(other);"),
            ("network", "transaction.take_execution_fee_settlement()?", "None"),
            ("network", "let block_gas_rejection = result.is_ok()", "let block_gas_rejection = false"),
            ("network", "drop(attempt);", "attempt.apply()?;"),
            ("network", "basis.settle(transaction, signed)", "Ok(false)"),
            ("network", "ReservedExecutionOutput::OutputLimit(row) => (row, false)", "other"),
            ("callbacks", "self.failed = true;", ""),
            ("events", "self.rejected = true;", ""),
        ])

    def test_rejection_charge_decision(self):
        self.mutations("eligibility", [
            ("tx", "gas_used > 0", "true"),
            ("producer", "gas: transaction.last_tx_gas_used,", "gas: 0,"),
            ("network", "work.gas = 0;", ""),
            ("network", "if !block_gas_rejection && penalty_committed", "if true"),
            ("network", "&& !effect_limit_rejection", ""),
            ("network", "ValidationFail::InternalError(_)", "ValidationFail::NotPermitted(_)"),
            ("network", "let mut fee = OutputTransaction::new(state)?;", "let mut fee = other;"),
            ("network", "let settled = settle(transaction, signed);", "let settled = Ok(true);"),
            ("network", "let Err(original) = transaction.ensure_execution_ready()", "false"),
            ("network", "            if transaction.fastpq_source_quota.intrinsic_rejected()?", "if false"),
            ("network", "Ok(false) => drop(fee)", "Ok(false) => fee.apply()?"),
            ("network", "                    fee_receipt = transaction.pending_nexus_fee_receipt.take();", ""),
            ("network", "let row = reservation.finish_network_rejection(actual)?;", "let row = actual;"),
            ("network", "fee.apply()?;", ""),
        ])

    def test_exact_meter_binding_and_amounts(self):
        self.mutations("settlement", [
            ("meter", "self.execution_fee_meter.take()", "None"),
            ("meter", "if !meter.closed", "if false"),
            ("meter", "meter.work.is_some() && meter.exemption.charges_on_failure()", "true"),
            ("meter", "meter.source != transaction.hash()", "false"),
            ("meter", "meter.proposal != state.curr_block_hash()", "false"),
            ("meter", "meter.network != state.network_id", "false"),
            ("meter", "meter.lane != state.current_lane_id", "false"),
            ("meter", "meter.dataspace != state.world.current_dataspace_id", "false"),
            ("meter", "meter.index != state.current_entrypoint_index", "false"),
            ("meter", "state.current_tx_hash != Some(meter.source)", "false"),
            ("meter", "state.last_tx_gas_used != 0", "false"),
            ("meter", "|| state.execution_fee_meter.is_some()", ""),
            ("meter", ".checked_add(meter.controller_record_gas)", ".checked_add(0)"),
            ("meter", "state.pipeline.gas = meter.gas_policy;", ""),
            ("meter", ".filter(|_| !on_success_only)", ""),
            ("meter", "meter.tx_bytes_len, work.instructions, gas", "0, 0, gas"),
            ("meter", "if !pipeline_charge && nexus_charge.is_zero()", "if false"),
            ("meter", "Executor::charge_pipeline_gas_asset_fee(", "other("),
            ("meter", "match Executor::charge_nexus_fees(", "match other("),
            ("meter", "if on_success_only && !state.is_execution_deferred()", "if true"),
            ("meter", ".record_account_controller(&id, &controller)", ".other()"),
            ("state", "if !id.is_bound_to(controller)", "if false"),
        ])

    def test_isolated_application(self):
        self.mutations("fragment", [
            ("network", "!transaction.pending_batch_transfer_outcomes.is_empty()", "false"),
            ("lifecycle", "!journal.effects.as_slice().is_empty()", "false"),
        ])
        self.mutations("overlay", [
            ("producer", "if self.transaction.pending_nexus_fee_receipt.is_some()", "if false"),
            ("producer", "transaction.prepare_apply()?;", ""),
            ("overlay", "self.finish(false);", "self.finish(true);"),
            ("overlay", "self.rest.append(&mut later.rest);", ""),
            ("overlay", "target.pending_transcripts = source.pending_transcripts;", ""),
            ("overlay", "if !source.fastpq_transcripts.is_empty() {", "if false {"),
            ("overlay", "g.pending_transcripts.push(transcript.clone());", ""),
            ("state", "execution_fee_meter: None,", "execution_fee_meter: other,"),
            ("state", "!self.execution_effects_allow_apply()", "false"),
            ("state", "!self.fastpq_source_quota.allows_apply()", "false"),
            ("state", "world.apply();", ""),
            ("producer", "self.witness.commit();", ""),
            ("producer", "ProofDedup::Output(\n", "ProofDedup::Direct(\n"),
            ("producer", "witness: crate::exec_witness::begin_exec_witness_overlay(),", "witness: other,"),
            ("config", ".get_or_insert_with(|| Box::new(self.original.clone()))", ".insert(other)"),
            ("config", "*self.original = *staged;", ""),
            ("config", "Output(TransactionConfig<'block, crate::zk::DedupCache>),",
             "Output(&'block mut crate::zk::DedupCache),"),
            ("state", "zk_dedup: dedup(&mut fields.zk_dedup),", "zk_dedup: other(&mut fields.zk_dedup),"),
            ("state", "if let transaction_config::ProofDedup::Output(cache) = self.zk_dedup {", "if false {"),
            ("captures", "(Self::One(previous), Ok(source)) if *previous == source => {}",
             "(Self::One(_), Ok(_)) => {}"),
            ("captures", "Self::One(source) => block.record(Ok(source)),", "Self::One(_) => {}"),
        ])

    def test_reused_child_buffers_hold_no_rows(self):
        self.mutations("scratch", [
            ("state", "$field.value_transaction_with_scratch(&mut $scratch.balances),", "$field.other(),"),
            ("state", "$field.value_transaction_with_scratch(&mut $scratch.definitions),", "$field.other(),"),
            ("state", "balances: mv::storage::ValueScratch<AssetId, AssetValue>,", "balances: other,"),
            ("replacements", "child.pending = std::mem::take(&mut scratch.0);", "child.pending = scratch.0.clone();"),
            ("replacements", "            self.pending.clear();", ""),
            ("replacements", "Self(Vec::new())", "Self(other)"),
            ("replacements", "return base.apply();", "return;"),
            ("replacements", "for (key, value) in pending.drain(..) {", "for (key, value) in other {"),
            ("replacements", "let edits = self.pending.drain(..);", "let edits = other;"),
            ("replacements", "parent.assert_operable();", ""),
            ("replacements", "revert.insert(key, Some(before));", ""),
            ("replacements", "let current = self.base.as_ref().expect(\"live child\").get(key)?;",
             "let current = other;"),
            ("replacements", "Some(&self.pending[i].1)", "base.get(key)"),
        ])

    def test_retained_receipt(self):
        self.mutations("receipt", [
            ("profile", "TransactionResultC10V1(converted, transfers, fee, events)", "other"),
            ("signed", "self.2 = receipt;", ""),
            ("c10", "Self::C10(result) => result.2.as_ref()", "Self::C10(_) => None"),
            ("row", "receipt.validate_for_network_input(input, proposal_height)?;", ""),
            ("row", ".and_then(|index| inputs.input_at(index))", ".and_then(|_| inputs.input_at(0))"),
            ("consensus", "pub const VERSION: u16 = 2;", "pub const VERSION: u16 = 1;"),
            ("consensus", "pub source_id: [u8; 32],", "pub source_id: [u8; 16],"),
            ("consensus", "pub instruction_count: u64,", "pub instruction_count: u32,"),
            ("evidence", "16 * 1024", "32 * 1024"),
            ("evidence", "self.source_id != *Hash::from(input.hash()).as_ref()", "false"),
            ("evidence", "self.block_height != height", "false"),
            ("evidence", "limit.max_amount >= self.fee_amount", "true"),
            ("evidence", "if amount != self.fee_amount", "if false"),
        ])

    def test_budget_and_terminal(self):
        self.mutations("reservation", [
            ("budget", "self.abandoned || self.in_flight", "false"),
            ("budget", "self.owner.abandoned = true;", ""),
            ("budget", "self.remaining[index].count -= 1;", ""),
        ])
        self.mutations("terminal", [
            ("producer", ".filter(|done| !**done)", ""),
            ("producer", "if index >= rows.capacity() {", "if false {"),
            ("producer", "ExecutionOutputV1::network_output_limit_rejection(gap)", "other()"),
            ("producer", "self.rows[self.index] = row;", ""),
            ("producer", "*self.resolved = true;", ""),
            ("budget", "if actual.network_index().is_none()", "if false"),
            ("budget", "if actual.result().is_ok()", "if false"),
            ("budget", "!actual.result().batch_transfer_outcomes().is_empty()", "false"),
            ("budget", "!actual.completions().is_empty()", "false"),
            ("budget", "!same_origin(terminal, &actual)", "false"),
            ("budget", "actual_bytes <= self.owner.limits.max_output_bytes", "true"),
            ("budget", "*fee = Some(receipt.clone());", "*fee = None;"),
            ("budget", "self.terminal_bytes > self.terminal_ceiling_bytes", "false"),
            ("budget", "sum > self.owner.limits.max_total_output_bytes", "false"),
            ("budget", "(Source::Network(a), Source::Network(b)) => a == b", "other"),
        ])
