# SPDX-License-Identifier: Apache-2.0
"""Source drift tests for direct manifest and SoraSwap authority fee effects."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_fee_execution as proof


class FeeExecution(unittest.TestCase):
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

    def mutations(self, changes):
        for section, name, old, new in changes:
            with self.subTest(section=section, source=name, original=old):
                self.assertTrue(old in self.blocks[section] and old in self.src[name], old)
                changed = self.src[name].replace(old, new)
                with self.assertRaisesRegex(ValueError, f"review Iroha fee execution in {section}$"):
                    proof.check({**self.src, name: changed})

    def test_owner_and_dispatch(self):
        self.mutations([
            ("owner", "tx", "let authority = input.transaction().authority();", "let authority = other;"),
            ("owner", "tx", "let authority = tx.authority().clone();", "let authority = other;"),
            ("owner", "executor", "Self::validate_root_fee_policy(state_transaction, Some(input))?;", ""),
            ("owner", "executor", "if transaction.authority() != authority", "if false"),
            ("owner", "body", "Self::ContractCall(call)", "Self::IvmProved"),
            ("owner", "executor", "outcome.gas_used,\n                    0,", "outcome.gas_used, 1,"),
            ("owner", "executor", "self.execute_metered_instructions(", "self.unmetered("),
            ("exemptions", "executor", "downcast_ref::<MintBox>()", "downcast_ref::<Other>()"),
            ("exemptions", "sccp", "if admission::exempt_shape(payload).is_none()", "if false"),
            ("exemptions", "shape", "downcast::<SettleSccpV1>(only)", "Some(other)"),
            ("exemptions", "keepalive", "payload.fee_payment.charge_limits().is_empty()", "true"),
            ("exemptions", "meter", "!matches!(self, Self::Charged)", "true"),
            ("meter", "controller", "quoted_authority_record_gas(world, subject)", "0"),
            ("meter", "meter", "map_or(0, |meter| meter.controller_record_gas)", "map_or(0, |_| 0)"),
            ("meter", "meter", "meter.controller_record_gas = reserved;", "meter.controller_record_gas = 0;"),
            ("bytes", "signed", "payload\n        .checked_add(witness)", "Some(payload)"),
            ("bytes", "executor", "fee_metered_bytes(self.transaction)", "Ok(0)"),
            ("bytes", "length", "let bytes = norito::canonical_frame_len(payload)?;", "let bytes = 0;"),
        ])

    def test_reused_projection_is_bound_to_its_inputs(self):
        self.mutations([
            ("exemptions", "executor", ".permits_public_exemption(world)", ".other(world)"),
            ("projection", "root", "&& read.owner.same_version(world.parameters())", ""),
            ("projection", "root", "if !read.owner.same_version(current) {", "if false {"),
            ("projection", "root", "|| !norito::core::unmetered_encode_root()", ""),
            ("projection", "root", "core::ptr::eq(policy, captured)", "true"),
            ("projection", "root", "if fees.scope == SumeragiRootScope::Global {", "if true {"),
            ("projection", "root", "owner: current.clone(),", "owner: other,"),
            ("projection", "executor", "global_fees: std::cell::OnceCell<root_fees::GlobalFeeRead>,", ""),
            ("bytes", "executor", "global_fees: std::cell::OnceCell::new(),", "global_fees: shared,"),
            ("policy", "root", "(length, count, used) == (bytes, instructions, gas)",
             "(length, count) == (bytes, instructions)"),
            ("policy", "root", "Some((bytes, instructions, gas, units))", "Some((bytes, instructions, 0, units))"),
            ("policy", "root", "&& amount.scale() == 0", ""),
            ("projection", "pipeline", "self.root_fees.as_ref()", "None"),
            ("projection", "retained", "ChargedShared::ptr_eq(&self.0, &other.0)", "true"),
            ("projection", "retained", "&self.0.value", "&other.0.value"),
            ("projection", "retained", "Self(self.0.clone())", "Self(other)"),
            ("projection", "charged", "Shared::ptr_eq(&left.0, &right.0)", "true"),
            ("projection", "charged", "Self(self.0.clone())", "Self(other)"),
            ("projection", "refcount", "left.pointer == right.pointer", "true"),
            ("projection", "refcount", "pointer: self.pointer,", "pointer: other,"),
            ("projection", "routing", "read_committed_root_scope(world).map_err", "other(world).map_err"),
            ("projection", "routing", "                Err(reason)", "                Ok(None)"),
            ("projection", "routing", ".get(consensus_metadata::handshake_meta_id_ref())", ".get(other)"),
            ("projection", "parameters", 'Name::from_str("consensus_handshake_meta")', 'Name::from_str("other")'),
            ("projection", "codec", "&& !decode_limits_active()", ""),
            ("projection", "codec", "ENCODE_VALUE_NESTING_DEPTH.get() == 0", "true"),
            ("projection", "codec", "budget_scope::with_active(|layers| !layers.is_empty())", "false"),
            ("projection", "codec_work", "ACTIVE.get().is_some() ||", ""),
            ("projection", "numeric", "impl From<u64> for Quantity {\n    fn from(value: u64) -> Self {\n"
             "        Self(Numeric::from(value))", "impl From<u64> for Quantity {\n"
             "    fn from(value: u64) -> Self {\n        Self(Numeric::from(value + 1))"),
            ("projection", "numeric", "self.0.scale()", "0"),
            ("projection", "numeric", "self.0.mantissa()", "other"),
            ("projection", "numeric", "&self.mantissa", "&other.mantissa"),
            ("projection", "bigint", "num_traits::ToPrimitive::to_u64(&self.inner)", "Some(0)"),
            ("admission", "executor", "FeeQuoteSubject::Draft { .. } | FeeQuoteSubject::Signed(_) => None,",
             "FeeQuoteSubject::Draft { .. } | FeeQuoteSubject::Signed(_) => Some(other),"),
            ("admission", "executor", ".amount(tx_bytes_len, instruction_count, gas_used)",
             ".amount(tx_bytes_len, instruction_count, 0)"),
            ("nexus", "executor", "let fee = fees.amount(tx_bytes_len, instruction_count, gas_used)?;",
             "let fee = other;"),
            ("quote", "executor", "Executor::validate_root_fee_policy(state_transaction, Some(input))?;", ""),
            ("pipeline", "executor", "Self::validate_root_fee_policy(state_transaction, None)?;", ""),
        ])

    def test_boundary_and_calculation(self):
        self.mutations([
            ("limits", "executor", "limit.kind == charge.kind", "true"),
            ("limits", "executor", "limit.asset_definition_id != charge.asset_definition_id", "false"),
            ("limits", "executor", "actual > limit", "actual >= limit"),
            ("limits", "executor", "_ => amount > maximum", "_ => false"),
            ("amount", "executor", "scale.checked_sub(rate.scale())?", "0"),
            ("amount", "executor", "(&cfg.per_instruction_fee, instr_u64)", "(&cfg.per_instruction_fee, 1)"),
            ("amount", "executor", "(&cfg.per_gas_unit_fee, gas_used)", "(&cfg.per_byte_fee, gas_used)"),
            ("amount", "executor", "fee.checked_add(&delta)", "Ok(fee)"),
            ("compare", "numeric", "u128::from(*limb) * 10 + carry", "u128::from(*limb) + carry"),
            ("compare", "numeric", "self.cmp_mul_u64(1, other, 1)", "self.cmp_mul_u64(0, other, 1)"),
            ("decimal", "numeric", "lhs + rhs, target_scale", "lhs, target_scale"),
            ("decimal", "numeric", "if scale > MAX_DECIMAL_SCALE", "if false"),
            ("decimal", "numeric", "Self(Numeric::new(BigInt::from(value), 0))", "Self(Numeric::zero())"),
            ("admission", "executor", "if candidate.fee_payment == recommended_intent", "if true"),
            ("admission", "executor", "validate_signed_charge_limits(intent, &charges)?;", ""),
            ("admission", "executor", "bucket.asset == payer_asset", "false"),
            ("admission", "executor", "if &available < required", "if false"),
        ])

    def test_draft_to_execution(self):
        self.mutations([
            ("quote", "torii", "request.payload.authority != *caller", "false"),
            ("quote", "torii", "!request.authority_witness.binds(&request.payload.authority)", "false"),
            ("quote", "torii", "Some(route.dataspace_id)", "None"),
            ("quote", "torii", "intent: draft_quote.recommended_intent", "intent: request.payload.fee_payment"),
            ("quote", "torii", "max_amount: charge.max_bound", "max_amount: Quantity::zero()"),
            ("quote", "executor", "authority_charge_assets.insert(kind, bucket.asset.clone());", ""),
            ("quote", "executor", "authority_balances.insert(bucket.asset, bucket.amount);", ""),
            ("quote", "executor", "FeeQuoteSubject::Execution(input),", "FeeQuoteSubject::Signed(transaction),"),
            ("quote", "executor", "state_transaction.current_dataspace_id,\n        true,",
             "state_transaction.current_dataspace_id,\n        false,"),
            ("admission", "executor", "for _ in 0..32 {", "for _ in 0..31 {"),
            ("admission", "executor", "payload: &candidate,", "payload,"),
            ("admission", "executor", "FeePaymentIntent::authority(limits, payment.gas_limit)",
             "FeePaymentIntent::authority(limits, None)"),
            ("admission", "executor", "candidate.fee_payment = recommended_intent;", ""),
            ("admission", "executor", "route_dataspace_id,\n                true,",
             "route_dataspace_id,\n                false,"),
            ("admission", "executor", "charges.sort_by_key(|charge| charge.kind);", ""),
            ("admission", "executor", "if !requested_is_accepted", "if false"),
            ("admission", "executor", ".find(|asset| sponsor_covers(asset))", ".last()"),
            ("admission", "executor", "if rate.units_per_gas == 0", "if false"),
            ("admission", "executor", "captured_fees.per_gas_unit_fee.is_zero()", "true"),
        ])

    def test_authority_bucket_funding(self):
        self.mutations([
            ("policy", "executor", "private_fee_scope.map_or(AssetBalanceScope::Global, AssetBalanceScope::Dataspace)",
             "AssetBalanceScope::Global"),
            ("policy", "executor", "route_dataspace_id.unwrap_or(DataSpaceId::UNIVERSAL)", "DataSpaceId::UNIVERSAL"),
            ("admission", "executor", "let payer_asset = authority_fee_asset_id(", "let payer_asset = other("),
            ("admission", "executor", "bucket.amount = checked_quantity_add(",
             "bucket.amount = checked_quantity_sub("),
            ("admission", "executor", "lhs.checked_add(rhs).map_err", "lhs.checked_sub(rhs).map_err"),
            ("admission", "executor", ".get(payer_asset)", ".get(other)"),
            ("admission", "executor", "balance.checked_sub(&reserved)", "Ok(balance)"),
            ("admission", "executor", "bucket.amount = available;", "bucket.amount = balance;"),
            ("admission", "executor", "debit_source: FeeDebitSource::Account(payload.authority.clone())",
             "debit_source: FeeDebitSource::Account(other)"),
            ("funding", "reserves", "public_lane_stake_reserves().get(asset)",
             "public_lane_stake_reserves().get(other)"),
            ("funding", "reserves", "quantity_add(stake, &fees)?", "stake.clone()"),
            ("funding", "reserves", "balance_after < &public_lane_reserve_floor",
             "balance_after > &public_lane_reserve_floor"),
            ("funding", "staking", "lhs.checked_add(rhs)", "lhs.checked_sub(rhs)"),
            ("funding", "rewards", "state.pending_sbd_total", "state.reserved_xor"),
            ("funding", "rewards", "Numeric::try_new(amount, scale)", "Numeric::try_new(amount, 0)"),
            ("funding", "numeric", "lhs - rhs, target_scale", "lhs + rhs, target_scale"),
            ("funding", "numeric", "return Err(NumericOperationError::QuantityUnderflow);",
             "return Ok(Self::zero());"),
        ])

    def test_draft_and_actual_meter_selection(self):
        self.mutations([
            ("bytes", "witness", "norito::core::encoded_payload_len(self)", "Ok(0)"),
            ("bytes", "executor", "fee_metered_draft_bytes(payload, witness)", "Ok(0)"),
            ("meter", "carrier", "instructions[0].as_opaque()", "Some(())"),
            ("meter", "generic", "return fee_bound_for_admission_payload(subject, zk_gas);", "return Ok((0,0,0));"),
            ("meter", "executor", "(0, gas_limit)", "(1, gas_limit)"),
            ("meter", "gas", "PER_BYTE_ACCOUNT_CONTROLLER_RECORD.saturating_mul(encoded_len)", "0"),
            ("meter", "controller", "if recorded == witness", "if true"),
            ("meter", "controller", "if !MultisigInstructionBox::is_instruction_candidate(instruction) {",
             "if true {"),
            ("meter", "custom", "Self::carrier(instruction).is_some()", "false"),
            ("meter", "custom", ".map(MultisigCarrier::Custom)", ".and(None)"),
            ("meter", "custom", ".downcast_ref::<CustomInstruction>()", ".downcast_ref::<Other>()"),
            ("meter", "custom", "Some(MultisigCarrier::Custom(custom)) => Self::try_from(custom.payload()),",
             "Some(MultisigCarrier::Custom(custom)) => other(),"),
            ("meter", "ironwood", "multisig_for_selection(MultisigInstructionBox::try_from(value)?, selection)",
             "other()"),
            ("meter", "meter", "parameters: root_fees::execution_parameters(self).clone()", "parameters: other"),
            ("meter", "meter", "work.gas.checked_add(gas)", "work.gas.checked_add(0)"),
            ("meter", "meter", "instructions: count,", "instructions: 0,"),
            ("gas", "tx", ".get(QUARANTINE_METADATA_KEY)", '.get("other")'),
            ("gas", "executor", "state_transaction.pipeline.quarantine_tx_max_gas", "0"),
            ("gas", "meter", ".saturating_sub(self.block_controller_record_gas())", ""),
            ("gas", "gas", "if gas > remaining", "if false"),
            ("owner", "executor", "gas_limit.min(block_remaining)", "gas_limit"),
            ("gas", "executor", "runtime.set_gas_limit(effective_limit);", ""),
            ("gas", "executor", "effective_limit.saturating_sub(runtime.remaining_gas())", "effective_limit"),
            ("admission", "executor", "gas_used.saturating_add(record_gas)", "gas_used"),
        ])

    def test_scope_and_owner_movements(self):
        self.mutations([
            ("policy", "pipeline", "AccountAddress::parse_encoded(value, None)",
             "AccountAddress::parse_encoded(other, None)"),
            ("nexus", "executor", "Some(private_scope.unwrap_or(DataSpaceId::UNIVERSAL))", "None"),
            ("scope", "ids", "scope: AssetBalanceScope::Global,", "scope: other,"),
            ("scope", "scope", "filter(|home| *home != DataSpaceId::UNIVERSAL)", "filter(|_| false)"),
            ("scope", "routes", "route_dataspace != home_dataspace", "false"),
            ("scope", "state", "self.resolve_asset_scope_for_hint(id, dataspace_hint)?", "AssetBalanceScope::Global"),
            ("scope", "state", "if actual != expected", "if false"),
            ("scope", "asset", "unique_account_dataspace_hint(state_transaction, destination_id.account())?",
             "None"),
            ("scope", "asset", ".resolve_asset_id_for_scope_hint(source_id, source_dataspace)?", ".other()?"),
            ("scope", "asset", ".resolve_asset_id_for_scope_hint(destination_id, destination_dataspace)?",
             ".other()?"),
            ("delivery", "asset", "debit: NumericMovementDebitAuthorization::ExactUser(authority.clone())",
             "debit: other"),
            ("delivery", "asset", "if source_id.account() == authority", "if true"),
            ("delivery", "asset", "let to_balance_before = if source_id == destination_id",
             "let to_balance_before = if false"),
            ("delivery", "asset", "self.assign_prechecked_quantity_balance(source_id, delta.to_balance_after.clone());",
             ""),
            ("delivery", "capture", "self.assets.insert(id.clone(), value);", ""),
            ("delivery", "asset", "let persisted = !store.controls.is_empty();", "let persisted = false;"),
            ("delivery", "asset", "(PreparedTransferControl::Required(before), update)", "(other, update)"),
            ("delivery", "asset", "if store.controls.is_empty() {", "if false {"),
            ("delivery", "asset", "if record.blacklisted {", "if false {"),
            # Fee payments use Enforce. Only finality-owned settlements skip both controls.
            ("delivery", "asset", "NumericAssetTransferControlPolicy::Enforce => (true, true),",
             "NumericAssetTransferControlPolicy::Enforce => (false, false),"),
            ("delivery", "asset", "if spent_after > cap_amount {", "if false {"),
            ("delivery", "asset", "usage.bucket_start_ms == bucket_start", "false"),
            ("delivery", "asset", "return Ok(call_hash);", "return Ok(other);"),
            ("delivery", "asset", "} if binding.is_empty()", "} if false"),
            ("delivery", "asset", "if source_balance != &self.prechecked_delta.from_balance_before", "if false"),
            ("delivery", "asset", "if !destination_matches {", "if false {"),
            ("delivery", "control", ".find(|entry| &entry.asset_definition_id == asset_definition_id)", ".next()"),
            ("supply", "asset", ".precheck_numeric_asset_debit(&state.network_id, id, amount)?", ".other()?"),
            ("supply", "asset", "world.apply_prechecked_numeric_asset_debit_exact(&self.id, self.balance_after)?;",
             ""),
            ("supply", "state", "if total < amount", "if false"),
            ("supply", "state", "self.assign_quantity_supply(definition_id, new_total.clone());", ""),
            ("supply", "capture", "self.asset_definitions.write_supply(id, value, plan)", "true"),
        ])

    def test_debit_and_receipt(self):
        self.mutations([
            ("policy", "root", ".filter(|pin| pin == &self.policy.fee_asset_id)", ""),
            ("policy", "root", "if route != Some(dataspace_id)", "if false"),
            ("settle", "executor", "let instruction_count = instructions.len();", "let instruction_count = 0;"),
            ("settle", "executor", "Self::charge_pipeline_gas_asset_fee(", "Self::ignore("),
            ("settle", "executor", "Self::charge_nexus_fee_input(", "Self::ignore("),
            ("settle", "executor", "Self::charge_nexus_fees(", "Self::ignore("),
            ("pipeline", "executor", "let fee_u128 = u128::from(gas_used) * u128::from(units_per_gas);",
             "let fee_u128 = 1;"),
            ("pipeline", "executor", "max_bound: qty.clone()", "max_bound: Quantity::zero()"),
            ("pipeline", "executor", "asset_quantity(payer_asset, qty.clone(), tech_account)", "other()"),
            ("pipeline", "executor", "AssetId::with_scope(asset_definition_id.clone(), payer, payer_scope)",
             "other()"),
            ("nexus", "executor", "max_bound: fee.clone()", "max_bound: Quantity::zero()"),
            ("nexus", "executor", "Burn::asset_quantity(fee.clone(), payer_asset)", "other()"),
            ("nexus", "executor", "state_transaction.pending_nexus_fee_receipt = Some(receipt);", ""),
            ("nexus", "receipt", "authority != signed.authority()", "false"),
            ("nexus", "receipt", "fee_amount: amount.clone()", "fee_amount: Quantity::zero()"),
            ("nexus", "receipt", "!= tx_bytes_len", "== tx_bytes_len"),
            ("effects", "asset", 'transaction_user(authority, "asset transfer")', "other()"),
            ("effects", "asset", "let captured_quantity = quantity.clone();", "let captured_quantity = other;"),
            ("effects", "burn", "destination: asset_id,", "destination: other,"),
            ("effects", "transfer", "source: asset_id,", "source: other,"),
        ])

    def test_pin_charge(self):
        self.mutations([
            ("pin", "sorafs", "block_unix_timestamp_ms() / 1_000", "block_unix_timestamp_ms()"),
            ("pin", "sorafs", "let content_length = manifest.content_length", "let content_length = 1"),
            ("pin", "sorafs", "PricingScheduleRecord::public_pin_byte_fee", "PricingScheduleRecord::public_pin_fee"),
            ("pin", "sorafs", "AssetId::new(fee_asset_id.clone(), authority.clone())", "other()"),
            ("pin", "sorafs", "treasury_account_id.clone(),\n        amount.clone()", "other, amount.clone()"),
            ("pin", "pin", "self.pin_fee_payment = Some(payment);", ""),
            ("pin", "validation", "pin_policy.min_replicas < constraints.min_replicas_floor", "false"),
            ("pin", "sorafs", "retention_epoch: policy.retention_epoch", "retention_epoch: 0"),
            ("pin", "sorafs", "ensure_alias_unique(state_transaction.world(), binding, None)?;", ""),
            ("pin", "sorafs", "ensure_alias_unique(state_transaction.world(), alias, Some(&digest))?;", ""),
            ("selection", "settings", "sorafs_pin_fee_asset_id: self", "sorafs_pin_fee_asset_id: other"),
            ("selection", "runtime", "count != ADDITION.rebinds.len()", "false"),
            ("selection", "reliability", "sorafs_reliability_enabled(world.runtime_selection())", "disabled()"),
            ("selection", "defaults", "super::super::nexus::fees::fee_sink_account()", "other()"),
            ("pricing", "limits", "1_073_741_824", "1_000_000_000"),
            ("pricing", "pricing", "30 * 24 * 60 * 60", "31 * 24 * 60 * 60"),
            ("pricing", "pricing", "XOR_QUANTITY_SCALE: u32 = 9", "XOR_QUANTITY_SCALE: u32 = 8"),
            ("pricing", "pricing", "content_length_bytes.max(1)", "content_length_bytes"),
            ("pricing", "pricing", ".max(self.credit.settlement_window_secs)", ""),
            ("pricing", "pricing", "RoundingMode::NearestAway", "RoundingMode::Ceil"),
            ("pricing", "pricing", "RoundingMode::Ceil", "RoundingMode::Floor"),
            ("rounding", "numeric", "RoundingMode::NearestAway => true", "RoundingMode::NearestAway => false"),
            ("rounding", "numeric", "RoundingMode::Ceil => direction.is_positive()", "RoundingMode::Ceil => false"),
            ("pin-gas", "gas", "BASE_REGISTER: u64 = 200", "BASE_REGISTER: u64 = 0"),
            ("pin-gas", "gas", "gas_for_register_pin_manifest(register.manifest_payload.len())", "0"),
        ])
