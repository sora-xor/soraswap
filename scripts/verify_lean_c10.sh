#!/bin/zsh
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

if (( $# > 1 )) || [[ $# == 1 && "${1:-}" != --compare ]]; then
    print -u2 'usage: verify_lean_c10.sh [--compare]'
    exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
source "$SCRIPT_DIR/common.sh"
cd "$SORASWAP_ROOT"

# Compile one fresh bundle without changing other local build generations.
mkdir -p artifacts
work="$(mktemp -d "$SORASWAP_ROOT/artifacts/lean-c10.XXXXXXXX")"
print "C10 build directory $work"
cp -R contracts iroha.contracts.toml "$work/"
(
    cd formal
    lake build SoraSwap.CodeC10Expressions SoraSwap.CodeC10Physical \
        SoraSwap.CodeC10Locations SoraSwap.CodeC10Prefixes \
        SoraSwap.CodeC10ByteAudit SoraSwap.CodeC10ByteExamples SoraSwap.CodeC10Predicates \
        SoraSwap.CodeC10FrameExamples SoraSwap.CodeC10MemoryChecks SoraSwap.CodeC10GuestAssets \
        SoraSwap.CodeC10LiteralLoads \
        SoraSwap.CodeC10FrameTree SoraSwap.CodeC10FrameChecks SoraSwap.CodeC10FrameDispatch \
        SoraSwap.CodeC10OwnerMapChecks SoraSwap.CodeC10OwnerChecks SoraSwap.CodeC10OwnerEvidence SoraSwap.CodeC10OwnerCursors \
        SoraSwap.CodeC10ScrubChecks \
        SoraSwap.CodeC10ScrubReplayTree \
        SoraSwap.BridgeRetirementBatch SoraSwap.BridgeVaultExample SoraSwap.BridgeCheckpoint \
        SoraSwap.BridgeRestart SoraSwap.BridgeResume SoraSwap.BridgePostedExamples SoraSwap.BridgeGuest \
        SoraSwap.BridgeDisclosure SoraSwap.BridgeReview SoraSwap.BridgeWritePrivacy \
        SoraSwap.BridgeStorageEffect SoraSwap.BridgeStorageOrigin \
        SoraSwap.BridgeStorageJournal SoraSwap.BridgeStorageChecks \
        SoraSwap.KeyedPosting SoraSwap.KeyedCoverage SoraSwap.KeyedWorldChecks SoraSwap.KeyedAssetChecks \
        SoraSwap.EventLink SoraSwap.EventChecks \
        SoraSwap.QuantityOrigin SoraSwap.QuantityChecks \
        SoraSwap.PurposeExecution SoraSwap.PurposeChecks \
        SoraSwap.PurposeRevocation \
        SoraSwap.GrantChecks \
        SoraSwap.LifeChecks \
        SoraSwap.ExportChecks \
        SoraSwap.EmissionSource SoraSwap.ReceiptChecks SoraSwap.ShoutExamples \
        SoraSwap.NoticeCoverage SoraSwap.OptionsStreamExamples \
        SoraSwap.OptionsCheckpoint SoraSwap.OptionsFinishExamples \
        SoraSwap.OptionsJourneyExamples SoraSwap.OptionsOracleExamples \
        SoraSwap.CodeCustody SoraSwap.CodeC10ExportPrivacy SoraSwap.CleanupExamples SoraSwap.CleanupPrivacy \
        SoraSwap.PrivateSampleExamples SoraSwap.FirstCustody \
        SoraSwap.FragmentBudget SoraSwap.FragmentWindows SoraSwap.FragmentSecrets \
        SoraSwap.BranchPartitionExamples \
        SoraSwap.FragmentOutput SoraSwap.FragmentExamples \
        SoraSwap.ProfileExposure SoraSwap.ProfileSettlement SoraSwap.ProfileReply SoraSwap.ProfileRecords \
        SoraSwap.PrincipalSettlement SoraSwap.FragmentFields SoraSwap.FragmentDispatch SoraSwap.EventContinuation \
        SoraSwap.SeedApproval SoraSwap.SignerJournal SoraSwap.EscapeRestarts SoraSwap.SignerEvents SoraSwap.SignerAccess SoraSwap.SignerRoster SoraSwap.RosterExamples \
        SoraSwap.WireAuthority SoraSwap.WireNetwork SoraSwap.WireSpelling SoraSwap.WireOrigin \
        SoraSwap.WireCheck SoraSwap.WireMatch SoraSwap.WireList SoraSwap.WireProjection \
        SoraSwap.FirstRejection SoraSwap.RejectionExamples SoraSwap.PostingWindow \
        SoraSwap.AttemptRollback SoraSwap.AttemptLift SoraSwap.AttemptPrivacy \
        SoraSwap.AttemptInterval \
        SoraSwap.TransactionOnce SoraSwap.TransactionReceipt SoraSwap.TransactionBatch \
        SoraSwap.TransactionJournal SoraSwap.TransactionPosition \
        SoraSwap.CarrierIndex SoraSwap.CarrierHistory SoraSwap.CarrierSources \
        SoraSwap.CarrierCalls SoraSwap.CarrierIdentity SoraSwap.CarrierSamples \
        SoraSwap.CodeC10TagWords SoraSwap.CodeC10TagChecks SoraSwap.CodeC10InputChecks SoraSwap.NumericStageExamples SoraSwap.NumericFrame \
        SoraSwap.CodeC10DisclosureChecks SoraSwap.CodeC10JournalChecks SoraSwap.CodeC10NestedChecks \
        SoraSwap.CodeC10ArgumentAdmission SoraSwap.CodeC10ArgumentIsolation SoraSwap.CodeC10ArgumentChecks \
        SoraSwap.CodeC10ChildIsolation SoraSwap.CodeC10ChildChecks \
        SoraSwap.CodeC10DeliveryOutput SoraSwap.CodeC10DeliveryChecks \
        SoraSwap.CodeC10RollbackTree SoraSwap.CodeC10RollbackFinish \
        SoraSwap.CodeC10RollbackHandoff SoraSwap.CodeC10RollbackChecks \
        SoraSwap.CodeC10CallChecks SoraSwap.CodeC10CallRestrictions SoraSwap.CodeC10ReturnChecks \
        SoraSwap.CodeC10PrincipalLedger SoraSwap.CodeC10PrincipalChecks SoraSwap.CodeC10PrincipalIsolation \
        SoraSwap.CodeC10PriceReceipt SoraSwap.CodeC10PriceChecks \
        SoraSwap.CodeC10HostEffects SoraSwap.CodeC10HostReaderPrivacy \
        SoraSwap.CodeC10IntervalOutput SoraSwap.CodeC10IntervalChecks \
        SoraSwap.CodeC10GuardedImage SoraSwap.CodeC10GuardedExecution \
        SoraSwap.CodeC10Guarded SoraSwap.CodeC10Sale \
        SoraSwap.CodeC10SaleOrder SoraSwap.CodeC10SaleHelper \
        SoraSwap.CodeC10SaleChecks \
        SoraSwap.CodeC10SpecialImage SoraSwap.CodeC10SpecialMachine \
        SoraSwap.CodeC10SpecialExecution SoraSwap.CodeC10SpecialEffects \
        SoraSwap.CodeC10Moves SoraSwap.CodeC10MovePrivacy \
        SoraSwap.CodeC10MoveChecks \
        SoraSwap.CodeC10MoveJournal SoraSwap.CodeC10MoveOpening \
        SoraSwap.CodeC10MoveEvidence SoraSwap.CodeC10MoveOpeningChecks \
        SoraSwap.CodeC10MoveReleaseHistory SoraSwap.CodeC10MoveRelease \
        SoraSwap.CodeC10MoveReleaseExamples \
        SoraSwap.CodeC10MoveStatePrivacy SoraSwap.CodeC10MoveStatePrivacyChecks \
        SoraSwap.CodeC10StateTrace SoraSwap.CodeC10ReserveTrace \
        SoraSwap.CodeC10ReservePacket SoraSwap.CodeC10ReserveStore \
        SoraSwap.CodeC10ReserveFunding SoraSwap.CodeC10ReservePrivacy \
        SoraSwap.CodeC10HubLayout SoraSwap.CodeC10HubBook \
        SoraSwap.CodeC10HubBacking SoraSwap.CodeC10HubPrivacy \
        SoraSwap.CodeC10HubQuote SoraSwap.CodeC10HubTransition \
        SoraSwap.CodeC10HubHistory SoraSwap.CodeC10HubReturn \
        SoraSwap.CodeC10HubProtection SoraSwap.CodeC10HubReceipt \
        SoraSwap.CodeC10HubCellChecks SoraSwap.CodeC10HubPrivacyChecks \
        SoraSwap.CodeC10HubReturnChecks SoraSwap.CodeC10HubChecks \
        SoraSwap.FundingIndex SoraSwap.FundingUnits \
        SoraSwap.FundingCausality SoraSwap.FundingJournal \
        SoraSwap.FundingPorts SoraSwap.FundingPath \
        SoraSwap.FundingRoute SoraSwap.FundingPassage \
        SoraSwap.FundingReport SoraSwap.FundingChecks \
        SoraSwap.CodeC10WriterFields SoraSwap.CodeC10WriterInventory \
        SoraSwap.CodeC10WriterPrivacy \
        SoraSwap.FeeHistory SoraSwap.DlmmExecutionBounds SoraSwap.DlmmReturn \
        SoraSwap.DlmmPayment SoraSwap.DlmmRules \
        SoraSwap.DlmmSeries SoraSwap.DlmmGross SoraSwap.DlmmLegExamples \
        SoraSwap.DlmmExposure SoraSwap.DlmmVerify \
        SoraSwap.DlmmPaymentExamples SoraSwap.DlmmVerifyExamples \
        SoraSwap.DlmmPosition SoraSwap.CodeC10DlmmSlot \
        SoraSwap.CodeC10DlmmHolding SoraSwap.CodeC10DlmmWitness \
        SoraSwap.CodeC10DlmmSlotChecks \
        SoraSwap.CodeC10Cells SoraSwap.DlmmCustody \
        SoraSwap.CodeC10DlmmLayout SoraSwap.CodeC10DlmmBook \
        SoraSwap.CodeC10DlmmFills SoraSwap.CodeC10DlmmSequence \
        SoraSwap.CodeC10CellsChecks SoraSwap.DlmmEdit \
        SoraSwap.CodeC10DlmmChanges \
        SoraSwap.DlmmSlots SoraSwap.CodeC10DlmmRoster \
        SoraSwap.VaultBatch SoraSwap.VaultAmounts \
        SoraSwap.CodeC10VaultBook SoraSwap.CodeC10VaultAudit \
        SoraSwap.VaultBatchExamples SoraSwap.CodeC10VaultPrivacy \
        SoraSwap.EdSentExample SoraSwap.AssetPermitQuotes SoraSwap.AssetRoutes \
        SoraSwap.CodeC10PrivateReads SoraSwap.CodeC10N3xLocality SoraSwap.CodeC10N3xViews SoraSwap.CodeC10HostCuts \
        SoraSwap.CodeC10Registry SoraSwap.CodeC10ComputeFailure SoraSwap.CodeC10RoutePool SoraSwap.CodeEpochRows \
        SoraSwap.CodeEpochWindows SoraSwap.CodeEpochScanIsolation SoraSwap.CodeEpochClose \
        SoraSwap.CodeC10PoolKeys SoraSwap.CodeC10PoolSwap SoraSwap.CodeC10RoutedSwap SoraSwap.CodeC10DlmmInvocation SoraSwap.CodeC10DlmmJournal
    if (( $# )); then
        # Imports of Images.verify and the asset-access comparison projection.
        lake build SoraSwap.ImageCatalog SoraSwap.AssetReplay SoraSwap.BrowserKnowledge \
            SoraSwap.EffectAudit SoraSwap.ScaleHistory SoraSwap.PermitFunding \
            SoraSwap.AuctionEpoch SoraSwap.EscrowJournal SoraSwap.N3xJournal \
            SoraSwap.VaultJournal SoraSwap.LiquidationPass SoraSwap.FarmBudget \
            SoraSwap.AssetClaims SoraSwap.AssetClauses SoraSwap.GrantComparison
    fi
)
python3 -B scripts/check_asset_continuity.py
python3 -B scripts/check_client_echo.py
python3 -B scripts/check_privacy.py
python3 -B scripts/check_profile_routes.py
python3 -B scripts/check_profile_login.py
python3 -B scripts/check_fee_history.py
python3 -B scripts/check_options_exercise.py
python3 -B -m unittest discover -s tests -p 'test_shout_payout.py'
python3 -B scripts/check_exact_pips.py "$SORASWAP_IROHA_ROOT"
python3 -B scripts/check_mutation_consent.py
python3 -B scripts/check_browser_boundary.py
python3 -B -m unittest discover -s tests -p 'test_browser_boundary.py'
python3 -B scripts/check_auction_resume.py
python3 -B -m unittest discover -s tests -p 'test_auction_resume.py'
python3 -B scripts/check_funding_accrual.py
python3 -B -m unittest discover -s tests -p 'test_funding_accrual.py'
python3 -B scripts/check_issued_supply.py
python3 -B -m unittest discover -s tests -p 'test_issued_supply.py'
python3 -B scripts/check_liquidity.py
python3 -B -m unittest discover -s tests -p 'test_liquidity.py'
python3 -B scripts/check_allocation_read.py
python3 -B scripts/check_credential_route.py
python3 -B scripts/check_response_tokens.py
python3 -B scripts/check_canonical_request.py
python3 -B scripts/check_event_stream.py
python3 -B scripts/check_access_log.py
python3 -B -m unittest discover -s tests -p 'test_access_signers*.py'
python3 -B -m unittest discover -s tests -p 'test_signer_wire*.py'
python3 -B -m unittest discover -s tests -p 'test_credential_fragments.py'
python3 -B -m unittest discover -s tests -p 'test_fragment_budget.py'
python3 -B -m unittest discover -s tests -p 'test_payment_partition.py'
python3 -B -m unittest discover -s tests -p 'test_basic_fragments.py'
python3 -B -m unittest discover -s tests -p 'test_principal_limits.py'
python3 -B -m unittest discover -s tests -p 'test_profile_*.py'
python3 -B -m unittest discover -s tests -p 'test_settlement_privacy.py'
python3 -B -m unittest discover -s tests -p 'test_fee_history.py'
python3 -B -m unittest discover -s tests -p 'test_basic_requests.py'
python3 -B -m unittest discover -s tests -p 'test_signer_events.py'
python3 -B -m unittest discover -s tests -p 'test_seed_envelopes.py'
python3 -B scripts/compare_owner.py "$SORASWAP_IROHA_ROOT"
python3 -B scripts/compare_scrub.py "$SORASWAP_IROHA_ROOT"
python3 -B scripts/compare_tags.py "$SORASWAP_IROHA_ROOT"
python3 -B scripts/check_private_records.py "$SORASWAP_IROHA_ROOT"
python3 -B scripts/check_carrier_admission.py "$SORASWAP_IROHA_ROOT"
python3 -B scripts/compare_carrier_ids.py
python3 -B -m unittest discover -s tests -p 'test_carrier_admission.py'
python3 -B scripts/check_bridge_comparisons.py "$SORASWAP_IROHA_ROOT"
python3 -B -m unittest discover -s tests -p 'test_bridge_comparisons.py'
python3 -B scripts/check_bridge_storage.py "$SORASWAP_IROHA_ROOT"
python3 -B -m unittest discover -s tests -p 'test_bridge_storage.py'
python3 -B scripts/check_keyed_rows.py "$SORASWAP_IROHA_ROOT"
python3 -B -m unittest discover -s tests -p 'test_keyed_rows.py'
python3 -B scripts/check_numeric_stages.py "$SORASWAP_IROHA_ROOT"
python3 -B -m unittest discover -s tests -p 'test_numeric_stages.py'
python3 -B -m unittest discover -s tests -p 'test_private_records.py'
if (( $# )); then
    # Share the selected compiler with compile_contracts.sh and both proof passes.
    ensure_koto_bin
    (
        cd "$SORASWAP_IROHA_ROOT/formal/lean"
        lake build Kotodama
        lake env lean -DwarningAsError=true "$SORASWAP_ROOT/formal/Comparison.lean"
        lake env lean -DwarningAsError=true "$SORASWAP_ROOT/formal/ComparisonSupport.lean"
    )
fi
SORASWAP_PROFILE=local SORASWAP_CONTRACTS_MANIFEST="$work/iroha.contracts.toml" \
    zsh scripts/compile_contracts.sh
# Check the executor, reader, posting, fee and planner projections against
# this generation's code, native record, budget and source map.
for suite in 'test_c10_*.py' 'test_fill_*.py' 'test_code_seed_*.py'; do
    SORASWAP_C10_ARTIFACTS="$work/artifacts/compiled" \
        python3 -B -m unittest discover -s tests -p "$suite"
done
python3 -B -m unittest discover -s tests -p 'test_epoch_numeric.py'
python3 -B -m unittest discover -s tests -p 'test_epoch_isolation.py'
if (( $# )); then
    python3 -B scripts/asset_abi.py --compiled "$work/artifacts/compiled"
    python3 -B scripts/verify_contract_proofs.py "$SORASWAP_ACTIVE_KOTO_BIN" \
        "$SORASWAP_IROHA_ROOT/formal/lean" --c10-compare "$work"
else
    python3 -B scripts/check_c10.py --iroha-root "$SORASWAP_IROHA_ROOT" --build-root "$work"
fi
