# SPDX-License-Identifier: Apache-2.0
"""Offline mutations of Iroha source excerpts used by the sponsor projection."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sponsor_fees as proof


class SponsorFees(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("sponsor source checks require an Iroha workspace")
        cls.src = proof.sources(iroha)
        proof.check(cls.src)
        cls.blocks = proof.sections(cls.src)

    def mutations(self, section, changes):
        for name, old, new in changes:
            with self.subTest(section=section, source=name, original=old):
                self.assertTrue(old in self.blocks[section] and old in self.src[name])
                changed = self.src[name].replace(old, new)
                with self.assertRaisesRegex(ValueError, f"review Iroha sponsor fees in {section}$"):
                    proof.check({**self.src, name: changed})

    def test_shared_execution_and_rejection_checks(self):
        for group, name, old in [
            ("fee execution in owner", "executor", "let fee_sponsor = transaction"),
            ("fee execution in exemptions", "keepalive", "&& payload.fee_payment.sponsor_program().is_none()"),
            ("fee execution in quote", "executor", "payload.fee_payment.sponsor_program().map_or_else("),
            ("fee execution in admission", "executor", "requested.as_deref().is_some_and(sponsor_covers)"),
            ("fee execution in admission", "executor", "if private_fee_scope.is_some() && payload.fee_payment.sponsor_program().is_some()"),
            ("fee execution in admission", "executor", "match intent.sponsor_program() {"),
            ("fee execution in admission", "executor", "let resolved = resolve_fee_sponsor_program("),
            ("fee execution in admission", "executor", "let capacities = evaluate_fee_sponsor_capacity("),
            ("fee execution in admission", "executor", "FeePaymentIntent::Sponsor(payment) => FeePaymentIntent::sponsor("),
            ("fee execution in limits", "executor", "actual > limit"),
            ("fee execution in pipeline", "executor", "let payer = if let Some(program_id) = fee_sponsor"),
            ("fee execution in pipeline", "executor", "let charge = VerifiedFeeSponsorCharge::transfer("),
            ("fee execution in pipeline", "executor", "tech_account,\n                qty.clone(),"),
            ("fee execution in nexus", "executor", "if private_scope.is_some() && sponsor.is_some()"),
            ("fee execution in nexus", "executor", "let charge = VerifiedFeeSponsorCharge::burn("),
            ("fee execution in nexus", "receipt", "Some((program, revision)) if sponsor == Some(program)"),
            ("fee execution in nexus", "receipt", "None if sponsor.is_none()"),
            ("fee execution in nexus", "receipt", "lease_id: None,"),
            ("fee execution in pin", "sorafs", "treasury_account_id.clone(),\n        amount.clone()"),
            ("rejection fees in preflight", "tail", "is_some_and(|(selected, _)| selected == program)"),
            ("rejection fees in settlement", "meter", "let sponsor = transaction"),
            ("rejection fees in receipt", "evidence", "self.program_revision == Some(revision)"),
            ("rejection fees in receipt", "evidence", "self.debit_source == FeeDebitSource::SponsorProgram(program.clone())"),
        ]:
            with self.subTest(group=group, original=old):
                with self.assertRaisesRegex(ValueError, f"review Iroha {group}$"):
                    proof.check({**self.src, name: self.src[name].replace(old, "other")})

    def test_signed_selection_and_canonical_limits(self):
        self.mutations("intent", [
            ("signed", "Self::Authority(_) => None,", "Self::Authority(_) => default_program,"),
            ("signed", "Some((&payment.program_id, payment.program_revision))", "None"),
            ("signed", "same_payer && self.gas_limit() == other.gas_limit()", "same_payer"),
            ("signed", "(Some(left), Some(right)) => left == right", "(Some(_), Some(_)) => true"),
            ("signed", "program_revision: 0,", "program_revision: 1,"),
            ("signed", "if limit.max_amount.is_zero()", "if false"),
            ("signed", "if limit.kind == previous", "if false"),
            ("signed", "if limit.kind < previous", "if false"),
            ("signed", 'for key in ["fee_sponsor", "gas_limit", "gas_asset_id"]', 'for key in ["gas_limit"]'),
        ])

    def test_program_keys_and_budget_shape(self):
        self.mutations("model", [
            ("program", "pub epoch_length_blocks: NonZeroU64,", "pub epoch_length_blocks: u64,"),
            ("program", "pub reserve_floor: Quantity,", "pub reserve_floor: u64,"),
            ("program", "pub window: FeeSponsorBudgetWindow,", "pub window: u64,"),
            ("program", "pub beneficiary: AccountId,", "pub beneficiary: Option<AccountId>,"),
            ("program", "pair[0].asset_definition_id >= pair[1].asset_definition_id", "false"),
            ("program", "budget.per_block > budget.per_program_epoch", "false"),
            ("program", "if !selectors.insert(selector)", "if false"),
            ("program", "entrypoint.trim() != entrypoint", "false"),
        ])

    def test_route_configuration_and_captured_custody(self):
        self.mutations("policy", [
            ("settings", "raw_program_id != program_id.to_string()", "false"),
            ("settings", "dataspace_fee_sponsor_program_ids.insert(id, program_id)", "ignored()"),
            ("root", "execution_custody_policy(state_transaction)?.sponsor_vault_custody_account_id", "other"),
            ("root", "let policy = if is_initial_genesis_context(state_transaction)", "let policy = if true"),
            ("pipeline", "previous.sponsor_vault_custody_account_id", "next.sponsor_vault_custody_account_id"),
            ("publication", "original.sponsor_vault_custody_account_id", "proposed.sponsor_vault_custody_account_id"),
            ("publication", "if !crate::executor::is_initial_genesis_context(self) {", "if false {"),
            ("publication", "self.check_staking_custody_accounts(policy)?;", ""),
        ])

    def test_owner_and_staged_revision_requirements(self):
        self.mutations("staging", [
            ("world", "authority != &program_id.sponsor && !delegated", "false"),
            ("world", "token.sponsor.subject_id() == program_id.sponsor.subject_id()", "true"),
            ("world", "definition.balance_scope_policy() == AssetBalancePolicy::Global", "true"),
            ("world", "if program.staged_revision.is_some() || program.scheduled_activation.is_some()", "if false"),
            ("world", "revision.revision <= active", "revision.revision < active"),
            ("world", "validate_fee_sponsor_revision(&revision, state_transaction)?;", ""),
            ("world", "binding.wire_id.as_str().cmp(selector.wire_id.as_str())", "other"),
            ("world", "!= Some(&selector.code_hash)", "== Some(&selector.code_hash)"),
            ("world", "budget.per_transaction > budget.per_beneficiary_epoch", "false"),
            ("world", "program.staged_revision = Some(revision.revision)", "program.staged_revision = None"),
        ])

    def test_lifecycle_and_enrollment(self):
        self.mutations("lifecycle", [
            ("world", "ensure_fee_sponsor_enrollment_authority(authority, &program_id, state_transaction)?;", ""),
            ("world", "if program.lifecycle == FeeSponsorProgramLifecycle::Closed", "if false"),
            ("world", "state_transaction.world.fee_sponsor_enrollments.insert(", "ignored("),
            ("world", "state_transaction.world.fee_sponsor_enrollments.remove(", "ignored("),
            ("world", "program.lifecycle = FeeSponsorProgramLifecycle::Paused;", ""),
            ("world", "program.lifecycle = FeeSponsorProgramLifecycle::Closing;", ""),
            ("world", "&& !vault.balance.is_zero()", "&& false"),
            ("world", "if executed > settled", "if false"),
            ("world", "program.lifecycle = FeeSponsorProgramLifecycle::Closed;", ""),
        ])

    def test_scheduling_and_block_start_lease_recheck(self):
        self.mutations("activation", [
            ("relay", '"pkdeploy_verified_fee_sponsor_vault_allocation"', '"other"'),
            ("state", ".starts_with(VERIFIED_FEE_SPONSOR_VAULT_ALLOCATION_STATE_KEY_PREFIX)", ".is_empty()"),
            ("state", "requested_height.max(current_height)", "requested_height"),
            ("state", "&record.program_id != program_id", "false"),
            ("state", "record.program_revision >= target_revision", "record.program_revision > target_revision"),
            ("state", "record.expires_at_height < current_height", "record.expires_at_height <= current_height"),
            ("state", "record.expires_at_height.checked_add(1)", "Some(record.expires_at_height)"),
            ("state", "safe_height.max(drained_at)", "safe_height.min(drained_at)"),
            ("world", "program.staged_revision != Some(*self.revision())", "false"),
            ("world", ".checked_add(&budget.per_transaction)", ".checked_add(&budget.reserve_floor)"),
            ("world", "if balance < minimum", "if false"),
            ("world", "if !has_enrollment", "if false"),
            ("world", "if safe_activation_height == state_transaction.block_height()", "if true"),
            ("state", "activation.activate_at_height <= now_h", "true"),
            ("state", "scheduled_activation.activate_at_height = safe_height;", ""),
            ("state", "program.active_revision = Some(activation.revision);", ""),
            ("state", "program.staged_revision == Some(activation.revision)", "true"),
        ])

    def test_exact_program_and_eligible_beneficiary(self):
        self.mutations("eligibility", [
            ("executor", "activation.activate_at_height <= block_height", "true"),
            ("executor", "(safe_height == block_height).then_some(activation.revision)", "Some(activation.revision)"),
            ("executor", "due_revision.or(program.active_revision)", "program.active_revision"),
            ("executor", "if !lifecycle_accepts", "if false"),
            ("executor", "effective_revision != Some(signed_revision)", "false"),
            ("executor", "revision.program_id != *program_id", "false"),
            ("executor", ".get(&enrollment_key)", ".get(&other_key)"),
            ("executor", "nexus.dataspace_fee_sponsor_program_ids.get(&dataspace) == Some(program_id)", "true"),
            ("executor", "revision.eligibility == FeeSponsorEligibility::EnrolledOrRouteDefault", "true"),
            ("executor", "validate_fee_sponsor_rules(world, &revision, beneficiary, payload, context)?;", ""),
        ])

    def test_registration_wire_and_direct_instruction(self):
        self.mutations("registration", [
            ("wire", '"iroha.instruction.v1::sorafs::RegisterPinManifest"', '"other"'),
            ("wire", "registry.register_with_id_slice::<$ty>($wire_id)", "other()"),
            ("isi", "InstructionBox::from_boxed(Box::new(instruction))", "other()"),
            ("isi", "instruction_encoding_entry(type_name).map(|entry| entry.wire_id)", "None"),
            ("recognition", "crate::runtime::ironwood::admission::multisig_instruction(instruction, selection)", "other()"),
        ])

    def test_exact_direct_operation_and_rule_precedence(self):
        self.mutations("operations", [
            ("executor", "asset_definition_id: fee_sponsor_asset_transfer_definition_id(instruction)", "asset_definition_id: None"),
            ("executor", "Some(transfer.source.definition().clone())", "None"),
            ("executor", "code_hash: invocation.expected_code_hash,", "code_hash: other,"),
            ("executor", "entrypoint: invocation.entrypoint.clone(),", "entrypoint: other,"),
            ("executor", "selector.wire_id == *wire_id", "true"),
            ("executor", "asset_definition_id.as_ref() == Some(selected)", "true"),
            ("executor", "selector.contract_address == *contract_address", "true"),
            ("executor", "selector.code_hash == *code_hash", "true"),
            ("executor", "selector.entrypoints.is_empty() || selector.entrypoints.contains(entrypoint)", "true"),
            ("executor", "if operations.is_empty()", "if false"),
            ("executor", "for (index, operation) in operations.iter().enumerate()", "for (index, operation) in first"),
            ("executor", "[FeeSponsorRuleEffect::Deny, FeeSponsorRuleEffect::Allow]", "[FeeSponsorRuleEffect::Allow]"),
            ("executor", "if effect == FeeSponsorRuleEffect::Deny", "if false"),
            ("executor", "let mut allowed = false;", "let mut allowed = true;"),
            ("multisig", "instruction_at(&payload.instructions, index)", "other()"),
            ("multisig", "decode_multisig(instruction, world.runtime_selection())?", "other()"),
            ("multisig", "Err(Attempt::Deferred(reason)) => Err(Attempt::Deferred(reason))", "Err(_) => Ok(None)"),
        ])

    def test_aggregate_limits_and_three_windows(self):
        self.mutations("capacity", [
            ("executor", 'checked_quantity_add(&total, &charge.max_bound, "per-transaction charge")?', "charge.max_bound.clone()"),
            ("executor", "definition.balance_scope_policy() != AssetBalancePolicy::Global", "false"),
            ("executor", "budget.asset_definition_id == asset_definition_id", "true"),
            ("executor", "amount > budget.per_transaction", "false"),
            ("executor", "block_height.saturating_sub(1) / budget.epoch_length_blocks.get()", "block_height"),
            ("executor", "counter_spent(world, &block_key)", "Quantity::zero()"),
            ("executor", "counter_spent(world, &program_epoch_key)", "Quantity::zero()"),
            ("executor", "counter_spent(world, &beneficiary_epoch_key)", "Quantity::zero()"),
            ("executor", "block_after > budget.per_block", "false"),
            ("executor", "program_after > budget.per_program_epoch", "false"),
            ("executor", "beneficiary_after > budget.per_beneficiary_epoch", "false"),
            ("executor", 'checked_quantity_add(&amount, &budget.reserve_floor, "vault reserve")?', "amount.clone()"),
            ("executor", "if vault_balance < required", "if false"),
            ("executor", "remaining_capacity(&budget.per_block, &block_spent)", "budget.per_block.clone()"),
        ])

    def test_local_queue_holds(self):
        self.mutations("queue", [
            ("queue", "let sponsor_charges = sponsored_charge_totals(&charges)?;", "let sponsor_charges = empty;"),
            ("queue", ".checked_sub(&capacity.reserve_floor)", ".checked_sub(&zero)"),
            ("queue", "next_block_height.saturating_sub(1) / budget.epoch_length_blocks.get()", "next_block_height"),
            ("queue", "capacity.beneficiary_epoch_remaining.clone()", "capacity.block_remaining.clone()"),
            ("queue", "window_charges.insert(key.clone(), amount.clone())", "ignored()"),
            ("queue", "if required > available", "if false"),
            ("queue", "self.ensure_capacity(&reservation)?;", ""),
            ("queue", "self.assets.add(&reservation.asset_charges);", ""),
            ("queue", "self.windows.release(&reservation.window_charges);", ""),
        ])

    def test_settlement_singleton_recheck_and_debits(self):
        self.mutations("debit", [
            ("executor", "if selected_program != program_id", "if false"),
            ("executor", "fee_sponsor_multisig::RuleContext::settlement(", "other("),
            ("executor", "max_bound: amount.clone(),", "max_bound: Quantity::zero(),"),
            ("executor", "core::slice::from_ref(&charge),", "&[],"),
            ("executor", "vault.balance.checked_sub(amount)", "vault.balance.checked_add(amount)"),
            ("executor", ".insert(vault_key, vault);", ".remove(vault_key);"),
            ("executor", "state_transaction.block_height().saturating_sub(1) / budget.epoch_length_blocks.get()", "0"),
            ("executor", "Self::increment_fee_sponsor_counter(", "ignored("),
            ("executor", ".insert(key.clone(), FeeSponsorBudgetCounter { key, spent })", ".remove(key)"),
            ("state", "self.fee_sponsor_vaults.apply();", ""),
            ("state", "self.fee_sponsor_budget_counters.apply();", ""),
        ])

    def test_retained_charge_and_custody_kind(self):
        self.mutations("custody", [
            ("executor", "destination: Some(destination),", "destination: None,"),
            ("executor", "self.quantity_source,", "None,"),
            ("executor", "#[cfg(test)]\n    pub(crate) fn transfer_for_test(", "pub(crate) fn transfer_for_test("),
            ("asset", "let binding = canonical_numeric_movement_binding(&(\n            program_id,\n            kind,", "other"),
            ("asset", "FeeChargeKind::PipelineGas, Some(destination)", "FeeChargeKind::Nexus, Some(destination)"),
            ("asset", "FeeChargeKind::Nexus, None", "FeeChargeKind::PipelineGas, None"),
            ("asset", "quantity_source.map(|(execution_entry, _, _)| FeeSponsorBurnQuantityOwner", "other"),
        ])

    def test_custody_movement_and_supply_burn(self):
        self.mutations("physical", [
            ("asset", '"fee-sponsor-custody",', '"other",'),
            ("asset", "NumericAssetTransferSourcePolicy::FeeSponsorCustody => {", "other => {"),
            # Only a certified AMX settlement may skip the usage policy checks.
            ("asset", "NumericAssetTransferSourcePolicy::NativeAmxSettlement => {}",
             "NumericAssetTransferSourcePolicy::NativeAmxSettlement\n"
             "            | NumericAssetTransferSourcePolicy::FeeSponsorCustody => {}"),
            ("asset", "NumericAssetBurnSourcePolicy::FeeSponsorCustody => {", "other => {"),
            ("asset", "state_transaction.tx_call_hash == Some(owner.execution_entry)", "true"),
            ("asset", '"verified-fee-sponsor-burn",', '"other",'),
            ("asset", "Some(quantity_authorization::SupplyBinding::Bytes(&owner.binding))", "None"),
            ("asset", "let _total_after = total_before", "let _total_after = other"),
        ])

    def test_vault_funding_withdrawal_and_liens(self):
        self.mutations("backing", [
            ("world", 'ensure_global_fee_sponsor_asset(&definition, "fee sponsor vault funding")?;', ""),
            ("world", "program_id.sponsor.clone(),", "other,"),
            ("world", ".checked_add(self.amount())", ".checked_sub(self.amount())"),
            ("world", "if authority == &program_id.sponsor", "if true"),
            ("world", "let payout_account = program.payout_account.clone()", "let payout_account = other"),
            ("world", "if program.scheduled_activation.is_some()", "if false"),
            ("world", "if remaining < locked", "if false"),
            ("world", "let spent = core::cmp::max(executed, settled)", "let spent = settled"),
            ("world", "vault.balance = remaining;", ""),
            ("world", "state_transaction.world.fee_sponsor_vaults.remove(key)", "ignored()"),
            ("asset", "|| amount > vault.balance", "|| false"),
        ])

    def test_shared_vault_debit_checks(self):
        for group, name, old in [
            ("exemptions", "executor",
             "state_transaction._curr_block.is_genesis() && state_transaction.block_hashes.is_empty()"),
            ("effects", "asset", 'NumericAssetMovementAuthorization::transaction_user(authority, "asset transfer")'),
            ("delivery", "asset", "source_id.account() != source_authority"),
            ("delivery", "asset", "if source_id.account() == authority"),
            ("delivery", "asset", "actual == &exact_asset || actual == &exact_definition"),
            ("delivery", "asset", "if has_direct || has_role"),
            ("delivery", "asset", ".account_permissions_iter(authority)"),
            ("delivery", "asset", ".account_roles_iter(authority)"),
            ("delivery", "asset", "authorization.authority_policy(state_transaction, &resolved_source)?"),
        ]:
            with self.subTest(group=group, original=old):
                with self.assertRaisesRegex(ValueError, f"review Iroha fee execution in {group}$"):
                    proof.check({**self.src, name: self.src[name].replace(old, "other")})

    def test_vault_native_entrypoints(self):
        self.mutations("vault-dispatch", [
            ("nexus_isi", "pub amount: Quantity,", "pub amount: u64,"),
            ("nexus_isi", "pub program_id: FeeSponsorProgramId,", "pub program_id: OtherId,"),
            ("nexus_isi", "pub asset_definition_id: AssetDefinitionId,", "pub asset_definition_id: OtherId,"),
            ("isi", "    FundFeeSponsorProgram,\n    WithdrawFeeSponsorProgram,", ""),
            ("wire", '"nexus::FundFeeSponsorProgram"', '"other"'),
            ("wire", '"nexus::WithdrawFeeSponsorProgram"', '"other"'),
            ("initial", "iroha_data_model::isi::nexus::FundFeeSponsorProgram,", ""),
            ("initial", "iroha_data_model::isi::nexus::WithdrawFeeSponsorProgram,", ""),
            ("native", "dispatch_instruction::<iroha_data_model::isi::nexus::FundFeeSponsorProgram>,", ""),
            ("native", "dispatch_instruction::<iroha_data_model::isi::nexus::WithdrawFeeSponsorProgram>,", ""),
            ("native", "isi.clone().execute(authority, state_transaction)", "other()"),
            ("native", "handler(instruction, authority, state_transaction)", "other()"),
        ])

    def test_program_management_and_source_transfer_grants(self):
        self.mutations("vault-grants", [
            ("account", "pub fn subject_id(&self) -> Self {\n        self.clone()", "pub fn subject_id() { other()"),
            ("permission", "pub sponsor: AccountId,", "pub sponsor: OtherId,"),
            ("permission", "pub asset: AssetId,", "pub asset: OtherId,"),
            ("permission", "pub asset_definition: AssetDefinitionId,", "pub asset_definition: OtherId,"),
            ("initial", "token.sponsor == *authority", "true"),
            ("initial", '| "CanManageFeeSponsorProgram"', ""),
            ("initial", "token.asset.account() == authority", "true"),
            ("role", "self.permissions.iter()", "other.iter()"),
            ("state", "Ok(self.account_inherent_permissions(account_id))", "Ok(other())"),
            ("state", ".range(RoleIdByAccountBounds::new(id))", ".iter()"),
            ("range", "role_id: MinMaxExt::Max", "role_id: MinMaxExt::Min"),
            ("range", "account_id: &self.account,", "account_id: &other,"),
        ])

    def test_initial_genesis_requires_sponsor_source_and_captured_destination(self):
        self.mutations("vault-genesis", [
            ("header", "self.height.get() == 1", "true"),
            ("asset", '"initial-genesis-fee-sponsor-funding"', '"other"'),
            ("asset", "NumericMovementDebitAuthorization::InitialGenesisBootstrap(source_authority),",
             "NumericMovementDebitAuthorization::Protocol,"),
            ("asset", "source_authority: program_id.sponsor.clone(),", "source_authority: other,"),
            ("asset", "|| source_id.account() != &program_id.sponsor", "|| false"),
            ("asset", "if !crate::executor::is_initial_genesis_context(state_transaction)\n            || source_id.account()",
             "if false || source_id.account()"),
            ("asset", "let destination =\n"
             "            crate::executor::root_fees::sponsor_vault_custody(state_transaction)?.clone();",
             "let destination = other;"),
        ])

    def test_vault_lock_admission_and_storage(self):
        self.mutations("vault-allocations", [
            ("relay", "vault_balance: vault_balance.clone(),", "vault_balance: zero,"),
            ("world", "program.active_revision != Some(*self.program_revision())", "false"),
            ("world", "if self.verified_allocation().is_zero()", "if false"),
            ("world", "if *self.expires_at_height() < verified_at_height", "if false"),
            ("world", "candidate.verified_at_height != verified_at_height", "false"),
            ("world", "existing.program_revision == candidate.program_revision", "true"),
            ("world", "existing.asset_definition_id == candidate.asset_definition_id", "true"),
            ("world", "existing.source_dataspace_id == candidate.source_dataspace_id", "true"),
            ("world", "existing.expires_at_height >= at_height", "false"),
            ("world", "existing.lease_id == candidate.lease_id", "false"),
            ("world", "candidate.expires_at_height >= activation.activate_at_height", "false"),
            ("world", ".checked_add(&candidate.verified_allocation)", ".checked_add(&zero)"),
            ("world", "if required > *vault_balance", "if false"),
            ("world", "store_fee_sponsor_vault_allocation(state_transaction, key, &record)", "Ok(())"),
        ])

    def test_vault_transfer_preconditions(self):
        self.mutations("vault-controls", [
            ("uid", "enrollment::require_active_beneficial_with_owner(world, source, Some(world))?;", ""),
            ("uid", "enrollment::require_active_beneficial_with_owner(world, destination, Some(world))", "Ok(())"),
            ("asset", "Self::StakingSlash\n                    | Self::ModerationChallengeRefund",
             "Self::FeeSponsorCustody | Self::StakingSlash | Self::ModerationChallengeRefund"),
            ("asset", "asset_spec.check(object)", "Ok(())"),
            ("asset", "matches!(policy_mode, ConfidentialPolicyMode::ShieldedOnly)", "false"),
            ("asset", "if crate::smartcontracts::isi::escrow::is_native_escrow_custody_asset(\n            state_transaction,",
             "if other(state_transaction,"),
            ("asset", "let reserve_owner = privacy_public_reserve_owner_v1(", "let reserve_owner = other("),
            ("asset", "policy.require_subject_binding && binding.is_none()", "false"),
            ("asset", "if committed.cmp_quantity(limit).is_gt()", "if false"),
            # A credit reserved by a pending AMX Yes also uses up the holding limit.
            ("asset", "if record.settled.is_none()\n                        && leg.source.definition()",
             "if leg.source.definition()"),
            ("asset", "|| &leg.destination == asset_id.account()", ""),
            ("asset", ".try_add(&leg.amount)", ".try_add(&Quantity::zero())"),
            ("asset", "record.incoming_availability.is_enabled()", "true"),
            ("asset", "record.outgoing_availability.is_enabled()", "true"),
            ("asset", "store.upsert(record);", ""),
        ])

    def test_funding_and_withdrawal_call_order(self):
        self.mutations("backing", [
            ("world", "if self.amount().is_zero()", "if false"),
            ("world", "ensure_fee_sponsor_program_owner(authority, &program_id, state_transaction)?;\n"
             "            if self.amount()",
             "if self.amount()"),
            ("world", "crate::smartcontracts::isi::asset::isi::execute_initial_genesis_fee_sponsor_funding_transfer(",
             "other("),
            ("world", "Transfer::<Asset, Quantity, Account>::asset_quantity(\n"
             "                    source,\n                    self.amount()",
             "other(self.amount()"),
            ("world", ".insert(key.clone(), FeeSponsorVault { key, balance });", ".remove(key);"),
            ("world", "ensure_fee_sponsor_withdrawal_authority(authority, &program_id)?;", ""),
            ("world", "FeeSponsorProgramLifecycle::Paused | FeeSponsorProgramLifecycle::Closing",
             "FeeSponsorProgramLifecycle::Active"),
            ("world", ".get(&payout_account)", ".get(authority)"),
            ("world", ".checked_sub(self.amount())", ".checked_sub(&zero)"),
            ("world", "let withdrawal = VerifiedFeeSponsorVaultWithdrawal::new(", "let withdrawal = other("),
            ("world", "crate::smartcontracts::isi::asset::isi::execute_verified_fee_sponsor_vault_withdrawal(",
             "other("),
            ("asset", "let (authority, program_id, source_id, destination, amount) = authorization.into_parts()",
             "let other = authorization.into_parts()"),
            ("asset", "!= crate::executor::root_fees::sponsor_vault_custody(state_transaction)?\n            || amount",
             "!= &other || amount"),
        ])

    def test_locked_liability_uses_every_matching_unexpired_allocation(self):
        self.mutations("backing", [
            ("world", "let raw = if settled", "let raw = if true"),
            ("world", "VerifiedFeeSponsorVaultAllocation::settled_usage_state_key_for(lease_id)", "other()"),
            ("world", "VerifiedFeeSponsorVaultAllocation::usage_state_key_for(lease_id)", "other()"),
            ("world", "if &record.program_id != program_id\n                || &record.asset_definition_id",
             "if false || &record.asset_definition_id"),
            ("world", "|| &record.asset_definition_id != asset_definition_id", "|| false"),
            ("world", "|| record.expires_at_height < at_height", "|| record.expires_at_height <= at_height"),
            ("world", ".verified_allocation\n                .checked_sub(&spent)", ".verified_allocation.clone()"),
            ("world", "locked.checked_add(&remaining)", "locked.checked_add(&zero)"),
        ])
