#!/bin/zsh
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
source "$SCRIPT_DIR/common.sh"
cd "$SORASWAP_ROOT"

# Only the complete contract pass accepts an offline image observation.
# The standalone bridge pass takes just the comparison mode.
typeset -a bridge_options=()
native_mode=--native-lean
if (( $# )); then
    if [[ "$1" != --bytecode ]]; then
        print -u2 'usage: verify_lean.sh [--bytecode [--image-evidence JSON --network-id HASH]]'
        exit 2
    fi
    bridge_options=(--bytecode)
    # The final verifier checks the joint handler proofs in the same
    # Lean module as the bytecode comparison and any observation.
    native_mode=--native-plans
    if (( $# > 1 )); then
        PYTHONPATH="$SORASWAP_ROOT/scripts" python3 -B -c \
            'from verify_contract_proofs import arguments; arguments()' koto checker "$@"
    fi
fi

python3 scripts/check_privacy.py
python3 scripts/check_profile_routes.py
python3 scripts/check_profile_login.py
python3 scripts/check_i105.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_signer_commitment.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_contract_address.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_ed25519_derivation.py "$SORASWAP_IROHA_ROOT" --vectors formal/SoraSwap --signatures
python3 scripts/check_payment_digests.py --vectors formal/SoraSwap
python3 scripts/check_argument_source.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_argument_digest.py "$SORASWAP_IROHA_ROOT" --vectors formal/SoraSwap
python3 scripts/check_numeric_frame.py "$SORASWAP_IROHA_ROOT" --vectors formal/SoraSwap
python3 scripts/check_argument_record.py "$SORASWAP_IROHA_ROOT" --vectors formal/SoraSwap
python3 scripts/check_identifier_frames.py "$SORASWAP_IROHA_ROOT" --vectors formal/SoraSwap
python3 scripts/check_call_frames.py "$SORASWAP_IROHA_ROOT" --vectors formal/SoraSwap
python3 scripts/check_call_payload.py "$SORASWAP_IROHA_ROOT" --vectors formal/SoraSwap
python3 scripts/check_access_log.py
python3 scripts/check_call_budget.py
python3 scripts/check_mutation_consent.py
python3 scripts/check_browser_boundary.py
python3 scripts/check_credential_route.py
python3 scripts/check_native_authorization.py
python3 scripts/check_response_tokens.py
python3 scripts/check_event_stream.py
python3 scripts/check_file_identity.py
python3 scripts/check_client_output.py
python3 scripts/check_public_key_role.py
python3 scripts/check_client_cleanup.py
python3 scripts/check_client_echo.py
python3 scripts/check_curl_credentials.py
python3 scripts/check_curl_delivery.py
python3 scripts/check_publisher_token.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_manifest_signing.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_fee_execution.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_rejection_fees.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_sponsor_fees.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_fee_queue.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_queue_publication.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_client_identity.py
python3 scripts/check_signer_diagnostics.py
python3 scripts/check_signer_process.py
python3 scripts/check_signing_result.py
python3 scripts/check_request_signing.py
python3 scripts/check_detached_signing.py
python3 scripts/check_canonical_request.py
python3 scripts/check_body_codec.py
python3 scripts/check_nested_disclosure.py
python3 scripts/check_browser_preflight.py
python3 scripts/check_deployment_intent.py
python3 scripts/check_diagnostic_text.py
python3 scripts/check_warning_paths.py
python3 scripts/check_n3x.py
python3 scripts/check_n3x_execution.py
python3 scripts/check_n3x_clauses.py
python3 scripts/check_bin_price.py
python3 scripts/check_exact_pips.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_native_quantities.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_escrow_exclusion.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_native_registration.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_asset_refunds.py
python3 scripts/check_twamm_slots.py
python3 scripts/check_twamm_tick.py
python3 scripts/check_tick_clauses.py
python3 scripts/check_auction_settlement.py
python3 scripts/check_auction_close.py
python3 scripts/check_auction_totals.py
python3 scripts/check_auction_errors.py
python3 scripts/check_auction_resume.py
python3 -m unittest discover -s tests -p 'test_auction_resume.py'
python3 scripts/check_auction_book.py
python3 scripts/check_perps_funding.py
python3 scripts/check_funding_accrual.py
python3 -m unittest discover -s tests -p 'test_funding_accrual.py'
python3 scripts/check_liquidation.py
python3 scripts/check_position_margin.py
python3 scripts/check_active_positions.py
python3 scripts/check_bin_ledger.py
python3 scripts/check_liquidity.py
python3 scripts/check_swap_arithmetic.py
python3 scripts/check_fill_heap.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_import_history.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_swap_router.py
python3 scripts/check_range_governor.py
python3 scripts/check_fee_history.py
python3 scripts/check_bin_cache.py
python3 scripts/check_farm_ledger.py
python3 scripts/check_vault_execution.py
python3 scripts/check_issued_supply.py
python3 -m unittest discover -s tests -p 'test_issued_supply.py'
python3 scripts/check_escrow_execution.py
python3 scripts/check_options_custody.py
python3 scripts/check_options_exercise.py
python3 scripts/check_options_purchase.py
python3 scripts/check_operator_execution.py
python3 scripts/check_referral_execution.py
python3 scripts/check_margin_execution.py
python3 scripts/check_cover_execution.py
python3 scripts/check_cover_scan.py
python3 scripts/check_redemption.py
python3 scripts/check_allocation_read.py
python3 scripts/check_sale_issuance.py
python3 scripts/check_sale_lifecycle.py
python3 scripts/check_sale_pair.py
python3 scripts/check_sale_payout.py
python3 scripts/check_sale_activation.py
python3 scripts/check_bridge_custody.py
python3 -m unittest discover -s tests -p 'test_privacy.py'
python3 -m unittest discover -s tests -p 'test_current_torii_contract.py'
python3 -m unittest discover -s tests -p 'test_secure_client_config.py'
python3 -m unittest discover -s tests -p 'test_asset_shortfall.py'
python3 -m unittest discover -s tests -p 'test_bin_price_proof.py'
python3 -m unittest discover -s tests -p 'test_verify_contract_proofs.py'
(
    cd formal
    lake build
    lake env lean -DwarningAsError=true Audit.lean
)
python3 scripts/check_manifest_key_vectors.py
python3 scripts/check_publisher_cleanup.py
python3 scripts/check_fee_vectors.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_rejection_vectors.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_sponsor_vectors.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_sponsor_locks.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_fee_queue_vectors.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_queue_clock.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_asset_numbers.py "$SORASWAP_IROHA_ROOT"
python3 scripts/check_swap_intent.py
python3 scripts/check_n3x_intent.py
python3 scripts/check_asset_continuity.py
python3 -m unittest discover -s tests -p 'test_code_header.py'
python3 -m unittest discover -s tests -p 'test_code_flow.py'
python3 -m unittest discover -s tests -p 'test_c10_header.py'
python3 -m unittest discover -s tests -p 'test_c10_compare.py'
python3 -m unittest discover -s tests -p 'test_c10_privacy.py'
python3 -m unittest discover -s tests -p 'test_c10_boundary.py'
python3 -m unittest discover -s tests -p 'test_c10_private.py'
python3 -m unittest discover -s tests -p 'test_c10_n3x_amounts.py'
python3 -m unittest discover -s tests -p 'test_c10_n3x_compute.py'
python3 -m unittest discover -s tests -p 'test_c10_n3x_batch.py'
python3 -m unittest discover -s tests -p 'test_c10_n3x_trace.py'
python3 -m unittest discover -s tests -p 'test_c10_n3x_abi.py'
python3 -m unittest discover -s tests -p 'test_c10_n3x_effects.py'
python3 -m unittest discover -s tests -p 'test_c10_n3x_replay.py'
python3 -m unittest discover -s tests -p 'test_c10_slices.py'
python3 -m unittest discover -s tests -p 'test_c10_host_frame.py'
python3 -m unittest discover -s tests -p 'test_c10_host_batch.py'
python3 -m unittest discover -s tests -p 'test_c10_host_capture.py'
python3 -m unittest discover -s tests -p 'test_asset_magnitude.py'
python3 -m unittest discover -s tests -p 'test_ledger_locality.py'
python3 -m unittest discover -s tests -p 'test_c10_flow.py'
python3 -m unittest discover -s tests -p 'test_c10_epoch.py'
python3 -m unittest discover -s tests -p 'test_c10_pool*.py'
python3 -m unittest discover -s tests -p 'test_c10_dlmm_*.py'
python3 -m unittest discover -s tests -p 'test_c10_principal_disclosure.py'
python3 -m unittest discover -s tests -p 'test_c10_writes.py'
python3 -m unittest discover -s tests -p 'test_c10_targets.py'
python3 -m unittest discover -s tests -p 'test_c10_selectors.py'
python3 -m unittest discover -s tests -p 'test_code_binding.py'
python3 -m unittest discover -s tests -p 'test_code_signature.py'
python3 -m unittest discover -s tests -p 'test_code_digest.py'
python3 -m unittest discover -s tests -p 'test_code_publish.py'
python3 -m unittest discover -s tests -p 'test_code_targets.py'
python3 -m unittest discover -s tests -p 'test_code_selection.py'
python3 -m unittest discover -s tests -p 'test_code_carry.py'
python3 -m unittest discover -s tests -p 'test_code_alias.py'
python3 -m unittest discover -s tests -p 'test_code_computed.py'
python3 -m unittest discover -s tests -p 'test_code_sale.py'
python3 -m unittest discover -s tests -p 'test_code_values.py'
python3 -m unittest discover -s tests -p 'test_code_ranks.py'
python3 -m unittest discover -s tests -p 'test_code_lookups.py'
python3 -m unittest discover -s tests -p 'test_code_public_log.py'
python3 -m unittest discover -s tests -p 'test_code_quote_calls.py'
python3 -m unittest discover -s tests -p 'test_code_quote_literals.py'
python3 -m unittest discover -s tests -p 'test_code_quotes.py'
python3 -m unittest discover -s tests -p 'test_code_basket_fields.py'
python3 -m unittest discover -s tests -p 'test_code_basket_machine.py'
python3 -m unittest discover -s tests -p 'test_code_basket_receipt.py'
python3 -m unittest discover -s tests -p 'test_code_route_record.py'
python3 -m unittest discover -s tests -p 'test_code_route_machine.py'
python3 -m unittest discover -s tests -p 'test_code_route_control.py'
python3 -m unittest discover -s tests -p 'test_code_route_mirror.py'
python3 -m unittest discover -s tests -p 'test_code_route_receipt.py'
python3 -m unittest discover -s tests -p 'test_code_route_bin.py'
python3 -m unittest discover -s tests -p 'test_code_route_attribution.py'
python3 -m unittest discover -s tests -p 'test_code_bin_machine.py'
python3 -m unittest discover -s tests -p 'test_code_bin_price.py'
python3 -m unittest discover -s tests -p 'test_code_bin_payload.py'
python3 -m unittest discover -s tests -p 'test_code_bin_replay.py'
python3 -m unittest discover -s tests -p 'test_code_bin_publication.py'
python3 -m unittest discover -s tests -p 'test_code_bin_forward.py'
python3 -m unittest discover -s tests -p 'test_code_pool_machine.py'
python3 -m unittest discover -s tests -p 'test_code_pool_inverse.py'
python3 -m unittest discover -s tests -p 'test_code_pool_settlement.py'
python3 -m unittest discover -s tests -p 'test_code_pool_fills.py'
python3 -m unittest discover -s tests -p 'test_code_pool_privacy.py'
python3 -m unittest discover -s tests -p 'test_code_fill_image.py'
python3 -m unittest discover -s tests -p 'test_code_fill_loop.py'
python3 -m unittest discover -s tests -p 'test_code_fill_privacy.py'
python3 -m unittest discover -s tests -p 'test_code_plan_image.py'
python3 -m unittest discover -s tests -p 'test_code_plan_helpers.py'
python3 -m unittest discover -s tests -p 'test_code_plan_execution.py'
python3 -m unittest discover -s tests -p 'test_code_plan_snapshot.py'
python3 -m unittest discover -s tests -p 'test_code_move_ledger.py'
python3 -m unittest discover -s tests -p 'test_code_move_image.py'
python3 -m unittest discover -s tests -p 'test_code_move_execution.py'
python3 -m unittest discover -s tests -p 'test_code_move_release.py'
python3 -m unittest discover -s tests -p 'test_code_move_storage.py'
python3 -m unittest discover -s tests -p 'test_code_vault_image.py'
python3 -m unittest discover -s tests -p 'test_code_vault_execution.py'
python3 -m unittest discover -s tests -p 'test_code_vault_index.py'
python3 -m unittest discover -s tests -p 'test_code_vault_commit.py'
python3 -m unittest discover -s tests -p 'test_code_vault_release.py'
python3 -m unittest discover -s tests -p 'test_code_rwa_image.py'
python3 -m unittest discover -s tests -p 'test_code_rwa_directory.py'
python3 -m unittest discover -s tests -p 'test_code_rwa_commit.py'
python3 -m unittest discover -s tests -p 'test_code_rwa_guards.py'
python3 -m unittest discover -s tests -p 'test_code_rwa_release.py'
python3 -m unittest discover -s tests -p 'test_code_rwa_signed.py'
python3 -m unittest discover -s tests -p 'test_code_rwa_views.py'
python3 -m unittest discover -s tests -p 'test_code_bridge_image.py'
python3 -m unittest discover -s tests -p 'test_code_bridge_history.py'
python3 -m unittest discover -s tests -p 'test_code_bridge_commit.py'
python3 -m unittest discover -s tests -p 'test_code_bridge_guards.py'
python3 -m unittest discover -s tests -p 'test_code_bridge_release.py'
python3 -m unittest discover -s tests -p 'test_code_bridge_signed.py'
python3 -m unittest discover -s tests -p 'test_code_bridge_adaptive.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_image.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_history.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_commit.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_guards.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_signed.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_release.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_scale.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_init.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_deployment.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_adaptive.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_output.py'
python3 -m unittest discover -s tests -p 'test_code_escrow_recovery.py'
python3 -m unittest discover -s tests -p 'test_code_intent_image.py'
python3 -m unittest discover -s tests -p 'test_code_intent_history.py'
python3 -m unittest discover -s tests -p 'test_code_intent_signed.py'
python3 -m unittest discover -s tests -p 'test_code_intent_commit.py'
python3 -m unittest discover -s tests -p 'test_code_intent_deployment.py'
python3 -m unittest discover -s tests -p 'test_code_intent_read.py'
python3 -m unittest discover -s tests -p 'test_code_intent_partial.py'
python3 -m unittest discover -s tests -p 'test_code_intent_release.py'
python3 -m unittest discover -s tests -p 'test_code_intent_isolation.py'
python3 -m unittest discover -s tests -p 'test_code_intent_output.py'
python3 -m unittest discover -s tests -p 'test_code_intent_recovery.py'
python3 -m unittest discover -s tests -p 'test_code_referral_image.py'
python3 -m unittest discover -s tests -p 'test_code_referral_history.py'
python3 -m unittest discover -s tests -p 'test_code_referral_read.py'
python3 -m unittest discover -s tests -p 'test_code_referral_deployment.py'
python3 -m unittest discover -s tests -p 'test_code_referral_batch.py'
python3 -m unittest discover -s tests -p 'test_code_referral_signed.py'
python3 -m unittest discover -s tests -p 'test_code_referral_approval.py'
python3 -m unittest discover -s tests -p 'test_code_referral_privacy.py'
python3 -m unittest discover -s tests -p 'test_code_referral_output.py'
python3 -m unittest discover -s tests -p 'test_code_referral_reserve.py'
python3 -m unittest discover -s tests -p 'test_code_operator_image.py'
python3 -m unittest discover -s tests -p 'test_code_operator_paths.py'
python3 -m unittest discover -s tests -p 'test_code_operator_history.py'
python3 -m unittest discover -s tests -p 'test_code_operator_scale.py'
python3 -m unittest discover -s tests -p 'test_code_operator_read.py'
python3 -m unittest discover -s tests -p 'test_code_operator_signed.py'
python3 -m unittest discover -s tests -p 'test_code_operator_commit.py'
python3 -m unittest discover -s tests -p 'test_code_operator_batch.py'
python3 -m unittest discover -s tests -p 'test_code_operator_definitions.py'
python3 -m unittest discover -s tests -p 'test_code_operator_approval.py'
python3 -m unittest discover -s tests -p 'test_code_operator_privacy.py'
python3 -m unittest discover -s tests -p 'test_code_operator_output.py'
python3 -m unittest discover -s tests -p 'test_code_operator_persist.py'
python3 -m unittest discover -s tests -p 'test_code_operator_reserve.py'
python3 -m unittest discover -s tests -p 'test_code_margin_image.py'
python3 -m unittest discover -s tests -p 'test_code_margin_history.py'
python3 -m unittest discover -s tests -p 'test_code_margin_scale.py'
python3 -m unittest discover -s tests -p 'test_code_margin_reserve.py'
python3 -m unittest discover -s tests -p 'test_code_margin_signed.py'
python3 -m unittest discover -s tests -p 'test_code_margin_commit.py'
python3 -m unittest discover -s tests -p 'test_code_margin_multi.py'
python3 -m unittest discover -s tests -p 'test_code_margin_paths.py'
python3 -m unittest discover -s tests -p 'test_code_margin_read.py'
python3 -m unittest discover -s tests -p 'test_code_margin_approval.py'
python3 -m unittest discover -s tests -p 'test_code_margin_journal.py'
python3 -m unittest discover -s tests -p 'test_code_margin_privacy.py'
python3 -m unittest discover -s tests -p 'test_code_margin_output.py'
python3 -m unittest discover -s tests -p 'test_code_margin_storage.py'
python3 -m unittest discover -s tests -p 'test_code_farm_image.py'
python3 -m unittest discover -s tests -p 'test_code_farm_prefix.py'
python3 -m unittest discover -s tests -p 'test_code_farm_commit.py'
python3 -m unittest discover -s tests -p 'test_code_farm_gate.py'
python3 -m unittest discover -s tests -p 'test_code_farm_views.py'
python3 -m unittest discover -s tests -p 'test_code_farm_storage.py'
python3 -m unittest discover -s tests -p 'test_code_farm_output.py'
python3 -m unittest discover -s tests -p 'test_code_farm_signed.py'
python3 -m unittest discover -s tests -p 'test_code_farm_origins.py'
python3 -m unittest discover -s tests -p 'test_code_farm_release.py'
python3 -m unittest discover -s tests -p 'test_code_farm_refusal.py'
python3 -m unittest discover -s tests -p 'test_code_farm_paths.py'
python3 -m unittest discover -s tests -p 'test_code_farm_disclosure.py'
python3 -m unittest discover -s tests -p 'test_code_cover_image.py'
python3 -m unittest discover -s tests -p 'test_code_cover_trace.py'
python3 -m unittest discover -s tests -p 'test_code_cover_live.py'
python3 -m unittest discover -s tests -p 'test_code_cover_commit.py'
python3 -m unittest discover -s tests -p 'test_code_cover_session.py'
python3 -m unittest discover -s tests -p 'test_code_cover_signed.py'
python3 -m unittest discover -s tests -p 'test_code_cover_origins.py'
python3 -m unittest discover -s tests -p 'test_code_cover_release.py'
python3 -m unittest discover -s tests -p 'test_code_cover_views.py'
python3 -m unittest discover -s tests -p 'test_code_cover_disclosure.py'
python3 -m unittest discover -s tests -p 'test_code_seed_image.py'
python3 -m unittest discover -s tests -p 'test_code_seed_trace.py'
python3 -m unittest discover -s tests -p 'test_code_seed_admin.py'
python3 -m unittest discover -s tests -p 'test_code_seed_views.py'
python3 -m unittest discover -s tests -p 'test_code_seed_commit.py'
python3 -m unittest discover -s tests -p 'test_code_seed_signed.py'
python3 -m unittest discover -s tests -p 'test_code_seed_origins.py'
python3 -m unittest discover -s tests -p 'test_code_seed_release.py'
python3 -m unittest discover -s tests -p 'test_code_seed_disclosure.py'
python3 -m unittest discover -s tests -p 'test_code_epoch_signed.py'
python3 -m unittest discover -s tests -p 'test_code_epoch_origins.py'
python3 -m unittest discover -s tests -p 'test_code_sources.py'
python3 scripts/check_state_evidence.py "$SORASWAP_IROHA_ROOT"
python3 -m unittest discover -s tests -p 'test_state_evidence.py'
python3 scripts/check_path_counts.py
python3 scripts/check_path_sites.py
python3 scripts/check_asset_access.py
python3 -m unittest discover -s tests -p 'test_compared_images.py'
python3 -m unittest discover -s tests -p 'test_image_evidence.py'
python3 -m unittest discover -s tests -p 'test_image_replay.py'
python3 -m unittest discover -s tests -p 'test_linked_bytecode.py'
python3 -m unittest discover -s tests -p 'test_access_log.py'
python3 -m unittest discover -s tests -p 'test_access_signers*.py'
python3 -m unittest discover -s tests -p 'test_storage_history.py'
python3 -m unittest discover -s tests -p 'test_trader_reload.py'
python3 -m unittest discover -s tests -p 'test_key_continuity.py'
python3 -m unittest discover -s tests -p 'test_event_stream.py'
python3 -m unittest discover -s tests -p 'test_signer_wire*.py'
python3 -m unittest discover -s tests -p 'test_credential_fragments.py'
python3 -m unittest discover -s tests -p 'test_fragment_budget.py'
python3 -m unittest discover -s tests -p 'test_payment_partition.py'
python3 -m unittest discover -s tests -p 'test_basic_fragments.py'
python3 -m unittest discover -s tests -p 'test_principal_limits.py'
python3 -m unittest discover -s tests -p 'test_profile_*.py'
python3 -m unittest discover -s tests -p 'test_settlement_privacy.py'
python3 -m unittest discover -s tests -p 'test_basic_requests.py'
python3 -m unittest discover -s tests -p 'test_signer_events.py'
python3 -m unittest discover -s tests -p 'test_active_positions.py'
python3 -m unittest discover -s tests -p 'test_asset_abi.py'
python3 -m unittest discover -s tests -p 'test_asset_bindings.py'
python3 -m unittest discover -s tests -p 'test_asset_maps.py'
python3 -m unittest discover -s tests -p 'test_amount_maps.py'
python3 -m unittest discover -s tests -p 'test_asset_numbers.py'
python3 -m unittest discover -s tests -p 'test_swap_intent.py'
python3 -m unittest discover -s tests -p 'test_n3x_intent.py'
python3 -m unittest discover -s tests -p 'test_asset_continuity.py'
python3 -m unittest discover -s tests -p 'test_asset_access.py'
python3 -m unittest discover -s tests -p 'test_asset_paths.py'
python3 -m unittest discover -s tests -p 'test_asset_routes.py'
python3 -m unittest discover -s tests -p 'test_path_counts.py'
python3 -m unittest discover -s tests -p 'test_path_sites.py'
python3 -m unittest discover -s tests -p 'test_asset_trace.py'
python3 -m unittest discover -s tests -p 'test_ledger_scale.py'
python3 -m unittest discover -s tests -p 'test_cover_execution.py'
python3 -m unittest discover -s tests -p 'test_cover_scan.py'
python3 -m unittest discover -s tests -p 'test_call_budget.py'
python3 -m unittest discover -s tests -p 'test_mutation_consent.py'
python3 -m unittest discover -s tests -p 'test_browser_boundary.py'
python3 -m unittest discover -s tests -p 'test_credential_route.py'
python3 -m unittest discover -s tests -p 'test_client_identity.py'
python3 -m unittest discover -s tests -p 'test_client_cleanup.py'
python3 -m unittest discover -s tests -p 'test_client_echo.py'
python3 -m unittest discover -s tests -p 'test_seed_envelopes.py'
python3 -m unittest discover -s tests -p 'test_curl_plan.py'
python3 -m unittest discover -s tests -p 'test_curl_credentials.py'
python3 -m unittest discover -s tests -p 'test_curl_delivery.py'
python3 -m unittest discover -s tests -p 'test_curl_joined.py'
python3 -m unittest discover -s tests -p 'test_curl_prefixes.py'
python3 -m unittest discover -s tests -p 'test_publisher_projection.py'
python3 -m unittest discover -s tests -p 'test_publisher_token.py'
python3 -m unittest discover -s tests -p 'test_publisher_cleanup.py'
python3 -m unittest discover -s tests -p 'test_publisher_vectors.py'
python3 -m unittest discover -s tests -p 'test_manifest_signing.py'
python3 -m unittest discover -s tests -p 'test_manifest_key_vectors.py'
python3 -m unittest discover -s tests -p 'test_manifest_fees.py'
python3 -m unittest discover -s tests -p 'test_fee_execution.py'
python3 -m unittest discover -s tests -p 'test_fee_vectors.py'
python3 -m unittest discover -s tests -p 'test_rejection_fees.py'
python3 -m unittest discover -s tests -p 'test_rejection_vectors.py'
python3 -m unittest discover -s tests -p 'test_sponsor_fees.py'
python3 -m unittest discover -s tests -p 'test_fee_queue.py'
python3 -m unittest discover -s tests -p 'test_queue_publication.py'
python3 -m unittest discover -s tests -p 'test_sponsor_vectors.py'
python3 -m unittest discover -s tests -p 'test_sponsor_locks.py'
python3 -m unittest discover -s tests -p 'test_fee_queue_vectors.py'
python3 -m unittest discover -s tests -p 'test_queue_clock.py'
python3 -m unittest discover -s tests -p 'test_signer_diagnostics.py'
python3 -m unittest discover -s tests -p 'test_signer_process.py'
python3 -m unittest discover -s tests -p 'test_signer_timeline.py'
python3 -m unittest discover -s tests -p 'test_timed_history.py'
python3 -m unittest discover -s tests -p 'test_multi_signer.py'
python3 -m unittest discover -s tests -p 'test_joint_budget.py'
python3 -m unittest discover -s tests -p 'test_signer_audit.py'
python3 -m unittest discover -s tests -p 'test_spend_audit.py'
python3 -m unittest discover -s tests -p 'test_effect_audit.py'
python3 -m unittest discover -s tests -p 'test_signing_result.py'
python3 -m unittest discover -s tests -p 'test_request_signing.py'
python3 -m unittest discover -s tests -p 'test_detached_signing.py'
python3 -m unittest discover -s tests -p 'test_signing_keys.py'
python3 -m unittest discover -s tests -p 'test_i105*.py'
python3 -m unittest discover -s tests -p 'test_signer_commitment*.py'
python3 -m unittest discover -s tests -p 'test_ed25519_derivation.py'
python3 -m unittest discover -s tests -p 'test_payment_digests.py'
python3 -m unittest discover -s tests -p 'test_argument_source.py'
python3 -m unittest discover -s tests -p 'test_contract_address.py'
python3 -m unittest discover -s tests -p 'test_argument_digest.py'
python3 -m unittest discover -s tests -p 'test_numeric_frame.py'
python3 -m unittest discover -s tests -p 'test_argument_record.py'
python3 -m unittest discover -s tests -p 'test_identifier_frames.py'
python3 -m unittest discover -s tests -p 'test_call_frames.py'
python3 -m unittest discover -s tests -p 'test_call_payload.py'
python3 -m unittest discover -s tests -p 'test_public_key_role.py'
python3 -m unittest discover -s tests -p 'test_signature_encoding.py'
python3 -m unittest discover -s tests -p 'test_asset_refunds.py'
python3 -m unittest discover -s tests -p 'test_twamm_slots.py'
python3 -m unittest discover -s tests -p 'test_twamm_tick.py'
python3 -m unittest discover -s tests -p 'test_twamm_replay.py'
python3 -m unittest discover -s tests -p 'test_twamm_online.py'
python3 -m unittest discover -s tests -p 'test_twamm_dispatch.py'
python3 -m unittest discover -s tests -p 'test_auction_settlement.py'
python3 -m unittest discover -s tests -p 'test_auction_units.py'
python3 -m unittest discover -s tests -p 'test_auction_int.py'
python3 -m unittest discover -s tests -p 'test_auction_journal.py'
python3 -m unittest discover -s tests -p 'test_auction_archives.py'
python3 -m unittest discover -s tests -p 'test_auction_close.py'
python3 -m unittest discover -s tests -p 'test_auction_totals.py'
python3 -m unittest discover -s tests -p 'test_auction_errors.py'
python3 -m unittest discover -s tests -p 'test_auction_book.py'
python3 -m unittest discover -s tests -p 'test_perps_funding.py'
python3 -m unittest discover -s tests -p 'test_liquidation.py'
python3 -m unittest discover -s tests -p 'test_liquidation_pass.py'
python3 -m unittest discover -s tests -p 'test_position_margin.py'
python3 -m unittest discover -s tests -p 'test_liquidity.py'
python3 -m unittest discover -s tests -p 'test_deposit_history.py'
python3 -m unittest discover -s tests -p 'test_farm_custody.py'
python3 -m unittest discover -s tests -p 'test_farm_journal.py'
python3 -m unittest discover -s tests -p 'test_farm_calls.py'
python3 -m unittest discover -s tests -p 'test_farm_replay.py'
python3 -m unittest discover -s tests -p 'test_farm_ledger.py'
python3 -m unittest discover -s tests -p 'test_vault_execution.py'
python3 -m unittest discover -s tests -p 'test_n3x_execution_source.py'
python3 -m unittest discover -s tests -p 'test_n3x_execution.py'
python3 -m unittest discover -s tests -p 'test_escrow_execution.py'
python3 -m unittest discover -s tests -p 'test_options_custody.py'
python3 -m unittest discover -s tests -p 'test_options_exercise.py'
python3 -m unittest discover -s tests -p 'test_shout_payout.py'
python3 -m unittest discover -s tests -p 'test_options_purchase.py'
python3 -m unittest discover -s tests -p 'test_operator_execution.py'
python3 -m unittest discover -s tests -p 'test_referral_execution.py'
python3 -m unittest discover -s tests -p 'test_margin_execution.py'
python3 -m unittest discover -s tests -p 'test_redemption.py'
python3 -m unittest discover -s tests -p 'test_allocation_read.py'
python3 -m unittest discover -s tests -p 'test_sale_issuance.py'
python3 -m unittest discover -s tests -p 'test_sale_lifecycle.py'
python3 -m unittest discover -s tests -p 'test_sale_custody.py'
python3 -m unittest discover -s tests -p 'test_sale_pair.py'
python3 -m unittest discover -s tests -p 'test_sale_payout.py'
python3 -m unittest discover -s tests -p 'test_sale_tickets.py'
python3 -m unittest discover -s tests -p 'test_sale_activation.py'
python3 -m unittest discover -s tests -p 'test_bridge_custody.py'
python3 -m unittest discover -s tests -p 'test_bridge_retirement.py'
python3 -m unittest discover -s tests -p 'test_response_tokens.py'
python3 -m unittest discover -s tests -p 'test_decoded_reply.py'
python3 -m unittest discover -s tests -p 'test_swap_arithmetic.py'
python3 -m unittest discover -s tests -p 'test_exact_pips.py'
python3 -m unittest discover -s tests -p 'test_native_quantities.py'
python3 -m unittest discover -s tests -p 'test_escrow_exclusion.py'
python3 -m unittest discover -s tests -p 'test_native_registration.py'
python3 -m unittest discover -s tests -p 'test_fill_buffer.py'
python3 -m unittest discover -s tests -p 'test_fill_heap.py'
python3 -m unittest discover -s tests -p 'test_fill_branches.py'
python3 -m unittest discover -s tests -p 'test_fill_shape.py'
python3 -m unittest discover -s tests -p 'test_fill_reader.py'
python3 -m unittest discover -s tests -p 'test_fill_posting.py'
python3 -m unittest discover -s tests -p 'test_fill_payments.py'
python3 -m unittest discover -s tests -p 'test_import_history.py'
python3 -m unittest discover -s tests -p 'test_swap_router.py'
python3 -m unittest discover -s tests -p 'test_factory_postconditions.py'
python3 -m unittest discover -s tests -p 'test_tick_postconditions.py'
python3 -m unittest discover -s tests -p 'test_twamm_payments.py'
python3 -m unittest discover -s tests -p 'test_bridge_postconditions.py'
python3 -m unittest discover -s tests -p 'test_bridge_mutations.py'
python3 -m unittest discover -s tests -p 'test_range_governor.py'
python3 -m unittest discover -s tests -p 'test_fee_history.py'
python3 -m unittest discover -s tests -p 'test_bin_cache.py'
python3 -m unittest discover -s tests -p 'test_canonical_request.py'
python3 -m unittest discover -s tests -p 'test_body_codec.py'
python3 -m unittest discover -s tests -p 'test_nested_disclosure.py'
python3 -m unittest discover -s tests -p 'test_browser_preflight.py'
python3 -m unittest discover -s tests -p 'test_deployment_intent.py'
python3 -m unittest discover -s tests -p 'test_diagnostic_text.py'
python3 -m unittest discover -s tests -p 'test_warning_paths.py'
python3 -m unittest discover -s tests -p 'test_native_authorization_proof.py'
(
    cd "$SORASWAP_IROHA_ROOT/formal/lean"
    lake build Kotodama Iroha.Isi.Asset.NumericTransfer Iroha.Isi.Asset.NumericMint \
        Iroha.Isi.Asset.NumericBurn Iroha.Isi.Registry.LifecycleDefinition \
        Iroha.Isi.Registry.PermissionGrants Iroha.Isi.Registry.PermissionInvariants \
        Iroha.Isi.Registry.PermissionPolicy Iroha.Isi.Registry.PermissionSpecial \
        Iroha.Isi.Governance.SccpReach Iroha.Isi.Governance.SccpMessages
    lake env lean -DwarningAsError=true "$SORASWAP_ROOT/formal/Comparison.lean"
    lake env lean -DwarningAsError=true "$SORASWAP_ROOT/formal/ComparisonSupport.lean"
    lake env lean -DwarningAsError=true "$SORASWAP_ROOT/formal/NativePermissions.lean"

    # Rebuild the shared ledger, journal and vault models under Iroha's Lean version.
    # Never share compiled modules between the two pinned toolchains.
    mkdir -p "$SORASWAP_ROOT/tmp"
    native_dir="$(mktemp -d "$SORASWAP_ROOT/tmp/lean-settlement.XXXXXXXX")"
    trap 'rm -rf -- "$native_dir"' EXIT
    mkdir "$native_dir/SoraSwap"
    export LEAN_PATH="$native_dir"
    for unit in Ledger Settlement BridgeReconciliation BridgeClaims BridgeRetirement BridgeRetirementBatch \
        BridgeVaultExample BridgeCheckpoint BridgeRestart LedgerScale Accounting AssetAccess AssetTrace AssetHistory ScaleHistory \
        PrivacySource Privacy SigningFiles ManifestFees FeeLimits FeeLedger FeeOwner; do
        lake env lean --root="$SORASWAP_ROOT/formal" -DwarningAsError=true \
            -o "$native_dir/SoraSwap/$unit.olean" "$SORASWAP_ROOT/formal/SoraSwap/$unit.lean"
    done
    for unit in NativeSettlement NativeBridgePayout NativeBridgeBatch; do
        lake env lean --root="$SORASWAP_ROOT/formal" -DwarningAsError=true \
            -o "$native_dir/$unit.olean" "$SORASWAP_ROOT/formal/$unit.lean"
    done
    for unit in NativeQuantities NativeScale NativeWallet \
        NativeBridgeCredits NativeBridgeLink NativeBridgeReserve NativeBridgeSteps NativeBridgeWindow \
        NativeBridgeSnapshot NativeBridgeRefresh NativeBridgeJournal NativeBridgeCertificate \
        NativeBridgeRestart NativeBridgeFixture NativeBridgeExamples NativeOccurrence NativeLedger NativeEffects \
        NativeHandlerSegments NativePosting NativeEffectCheck NativeAdmissions NativeEffectPrivacy \
        NativeAuxiliary NativeActors NativeRegistration NativeMintFrame NativePhysicalTrace NativeStored NativeTransactionFees \
        NativeEscrowGuards NativeBridgeExclusion NativeBridgeGuarded; do
        lake env lean --root="$SORASWAP_ROOT/formal" -DwarningAsError=true \
            -o "$native_dir/$unit.olean" "$SORASWAP_ROOT/formal/$unit.lean"
    done
    lake env lean -DwarningAsError=true "$SORASWAP_ROOT/formal/NativeScaleExamples.lean"
    python3 "$SORASWAP_ROOT/scripts/check_asset_access.py" "$native_mode" "$PWD"
)

# The contract imports resolve to compiled artifacts. Rebuild dependencies in
# manifest order before asking koto to generate obligations from typed source.
ensure_koto_bin
SORASWAP_PROFILE=local SORASWAP_CONTRACTS_MANIFEST="$SORASWAP_ROOT/iroha.contracts.toml" \
    zsh scripts/lint_contracts.sh
if [[ "${1:-}" == --bytecode ]]; then
    SORASWAP_PROFILE=local SORASWAP_CONTRACTS_MANIFEST="$SORASWAP_ROOT/iroha.contracts.toml" \
        zsh scripts/compile_contracts.sh
    python3 scripts/asset_abi.py --compiled "$SORASWAP_ROOT/artifacts/compiled"
fi
python3 scripts/check_asset_mutations.py "$SORASWAP_ACTIVE_KOTO_BIN"
python3 scripts/check_bridge_mutations.py "$SORASWAP_ACTIVE_KOTO_BIN"
python3 scripts/check_bridge_postconditions.py "$SORASWAP_ACTIVE_KOTO_BIN" "$SORASWAP_IROHA_ROOT/formal/lean" "${bridge_options[@]}"
python3 scripts/check_twamm_payments.py "$SORASWAP_ACTIVE_KOTO_BIN" "$SORASWAP_IROHA_ROOT/formal/lean"
python3 scripts/check_pool_postconditions.py "$SORASWAP_ACTIVE_KOTO_BIN" "$SORASWAP_IROHA_ROOT/formal/lean"
python3 scripts/check_fill_reader.py
python3 scripts/check_fill_posting.py
python3 scripts/check_fill_entry.py
python3 scripts/check_fill_credit.py
python3 scripts/check_fill_publish.py
# These ten check the retired auction image, which no current compiler can build.
if [[ -f artifacts/baseline/batch_amm/epoch_auction.to ]]; then
    python3 scripts/check_auction_loop.py
    python3 scripts/check_auction_reads.py
    python3 scripts/check_auction_crossing.py
    python3 scripts/check_auction_sweep.py
    python3 scripts/check_auction_finish.py
    python3 scripts/check_auction_entry.py
    python3 scripts/check_auction_scales.py
    python3 scripts/check_auction_persist.py
    python3 scripts/check_auction_dispatch.py
    python3 scripts/check_auction_coverage.py
else
    print 'skipped the retired auction image checks: artifacts/baseline has no epoch_auction.to'
fi
python3 -m unittest discover -s tests -p 'test_fill_posting_artifact.py'
python3 -m unittest discover -s tests -p 'test_fill_entry.py'
python3 -m unittest discover -s tests -p 'test_fill_credit.py'
python3 -m unittest discover -s tests -p 'test_fill_publish.py'
python3 -m unittest discover -s tests -p 'test_auction_loop.py'
python3 -m unittest discover -s tests -p 'test_auction_reads.py'
python3 -m unittest discover -s tests -p 'test_auction_crossing.py'
python3 -m unittest discover -s tests -p 'test_auction_sweep.py'
python3 -m unittest discover -s tests -p 'test_auction_finish.py'
python3 -m unittest discover -s tests -p 'test_auction_entry.py'
python3 -m unittest discover -s tests -p 'test_auction_scales.py'
python3 -m unittest discover -s tests -p 'test_auction_persist.py'
python3 -m unittest discover -s tests -p 'test_auction_dispatch.py'
python3 -m unittest discover -s tests -p 'test_auction_coverage.py'
python3 scripts/verify_contract_proofs.py "$SORASWAP_ACTIVE_KOTO_BIN" "$SORASWAP_IROHA_ROOT/formal/lean" "$@"
