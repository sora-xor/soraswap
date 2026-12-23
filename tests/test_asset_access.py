"""Test the bundle extraction and reject invalid access in the Lean kernel."""
from dataclasses import replace
from pathlib import Path
import re
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_asset_access as access
from lean_test_support import build_lean_modules


class AssetAccessProof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.PrincipalSettlement", "SoraSwap.PathPayments", "SoraSwap.PathOutcomes", "SoraSwap.SiteRecovery",
                           "SoraSwap.SiteQuoted", "SoraSwap.BranchExamples", "SoraSwap.ScaleHistory", "SoraSwap.AssetRoutes", "SoraSwap.AssetPathLive",
                           "SoraSwap.AssetSignatures", "SoraSwap.AssetBindings",
                           "SoraSwap.AssetRuleIdentity", "SoraSwap.SourceExamples",
                           "SoraSwap.CodeJournalExamples", "SoraSwap.NoticeCoverage", "SoraSwap.ProfileSettlement",
                           "SoraSwap.OptionsClaims", "SoraSwap.OptionsAuthority", "SoraSwap.OptionsCheckpoint",
                           "SoraSwap.CodeCustody",
                           "SoraSwap.SourceValidity", "SoraSwap.EscrowWriter",
                           "SoraSwap.SourceStatementExamples", "SoraSwap.SourceIssuance")

    def test_writer_receipt_projection(self):
        snapshot = access.Snapshot.read(access.ROOT)
        nodes = access.graph(snapshot)
        routes = access.asset_routes.references(snapshot, nodes)
        expected = snapshot.origins()
        proof = access.writer_projection(nodes, expected, routes, snapshot)
        self.assertIn("\n".join(access.bundle_declarations(nodes, expected, routes=routes)), proof)
        self.assertIn("theorem countedPaths : SoraSwap.PathCounts.Checked bundle routes", proof)
        self.assertIn("import SoraSwap.PathOutcomes", proof)
        self.assertIn("import SoraSwap.SiteRecovery", proof)
        self.assertIn("theorem siteCensus : SoraSwap.SiteCensus.Checked routes := by decide +kernel", proof)
        self.assertIn("SiteRecovery.verified bindingsChecked uniqueRules siteCensus", proof)
        self.assertIn("PathOutcomes.classified countedPaths liveRoutes (by decide +kernel)", proof)
        self.assertIn("⟨routesChecked,uniqueRules,by decide +kernel⟩", proof)
        self.assertIn("PathPayments.verified countedPaths validPrediction", proof)
        self.assertIn("theorem writerReceipts : SoraSwap.WriterAmounts.Checked bundle routes", proof)
        self.assertIn("SoraSwap.WriterAmounts.verified abiChecked bindingsChecked calculationsChecked", proof)
        self.assertIn("SoraSwap.WriterExample.verified writerReceipts (by decide +kernel)", proof)
        self.assertIn("CodeJournalExamples.deposit verified abiChecked bindingsChecked", proof)
        self.assertIn("SoraSwap.WriterCertified.verified abiChecked writerReceipts", proof)
        self.assertIn("WriterExample.certified protectedReceipts (by decide +kernel)", proof)
        self.assertIn("import SoraSwap.CodeCustody", proof)
        self.assertIn("theorem custodyReceipts : SoraSwap.WriterCustody.Checked bundle routes", proof)
        self.assertIn("SoraSwap.WriterCustody.verified protectedReceipts", proof)
        self.assertIn("theorem custodyDeposit : WriterCustody.Evidence CustodyExamples.logs policy", proof)
        self.assertIn("CustodyExamples.deposit custodyReceipts (by decide +kernel)", proof)
        self.assertIn("theorem compiledCustody : CodeCustody.Checked bundle routes :=", proof)
        self.assertIn("CodeCustody.verified custodyReceipts", proof)
        self.assertIn("CodeCustody.deposit checked compiledCustody abiChecked bindingsChecked", proof)
        self.assertIn("N3xWriter.certified protectedReceipts (by decide +kernel)", proof)
        self.assertIn("SourceCertificate.verified abiChecked bindingsChecked calculationsChecked", proof)
        self.assertIn("SourceExamples.depositChecked sourceReplay (by decide +kernel)", proof)
        self.assertIn("SourceExamples.hubChecked sourceReplay (by decide +kernel)", proof)
        self.assertIn("SiteQuoted.hub replayedHub", proof)
        self.assertIn("import SoraSwap.BranchWindows", proof)
        self.assertIn("BranchWindows.roundTrip branchRecovery abiChecked bindingsChecked calculationsChecked", proof)
        self.assertIn("BranchCertificate.verified countedPaths liveRoutes validPrediction siteRecovery", proof)
        for name in ("depositChecked", "intentChecked"):
            self.assertIn(f"BranchExamples.{name} branchRecovery abiChecked bindingsChecked calculationsChecked", proof)
        self.assertIn("SourcePrivate.verified sourceReplay", proof)
        self.assertIn("EscrowWriter.verified scopedReplay (by decide +kernel)", proof)
        self.assertIn("SourceProtection.verified sourceReplay", proof)
        self.assertIn("SourceStatementExamples.verified protectedStatement (by decide +kernel)", proof)
        self.assertIn("SourceIssuance.checked (by decide +kernel)", proof)
        self.assertIn("open SoraSwap in\ntheorem compiledDeposit", proof)
        self.assertIn("theorem principalSettlement : PrincipalSettlement.Checked bundle routes AssetBindings.all :=", proof)
        self.assertIn("PrincipalSettlement.verified checked validPrediction", proof)
        self.assertIn("import SoraSwap.NoticeCoverage", proof)
        self.assertIn("theorem noticeCoverage : NoticeCoverage.Checked bundle routes AssetBindings.all :=", proof)
        self.assertIn("NoticeCoverage.verified checked validPrediction", proof)
        self.assertIn("import SoraSwap.OptionsClaims", proof)
        self.assertIn("theorem optionsRecorded : OptionsRecorded.Checked bundle routes AssetBindings.all :=", proof)
        self.assertIn("OptionsRecorded.verified noticeCoverage", proof)
        self.assertIn("import SoraSwap.OptionsAuthority", proof)
        self.assertIn("\n".join(access.options_oracle_declarations(snapshot)), proof)
        self.assertIn("theorem optionsOracle : OptionsOracle.signatures.Perm oracleSource", proof)
        self.assertIn("theorem optionsAuthority : OptionsAuthority.Checked bundle routes AssetBindings.all :=", proof)
        self.assertIn("OptionsAuthority.verified optionsRecorded", proof)
        self.assertIn("import SoraSwap.OptionsCheckpoint", proof)
        self.assertIn("theorem optionsCheckpoint : OptionsCheckpoint.Checked bundle routes AssetBindings.all :=", proof)
        self.assertIn("OptionsCheckpoint.verified optionsAuthority", proof)
        self.assertIn("theorem profileSettlement : ProfileSettlement.Checked bundle routes AssetBindings.all :=", proof)
        self.assertIn("ProfileSettlement.verified checked validPrediction", proof)
        self.assertIn("SourceValidity.verified abiChecked bindingsChecked routesChecked uniqueRules allPaths", proof)
        self.assertTrue(proof.endswith(access.theorem_audit((
            "writerReceipts", "signedDeposit", "compiledDeposit", "protectedReceipts", "custodyReceipts",
            "protectedDeposit", "custodyDeposit", "compiledCustody", "compiledCustodyDeposit", "protectedHub",
            "sourceReplay", "replayedDeposit", "replayedHub", "recoveredHub", "scopedReplay", "replayedIntent",
            "protectedStatement", "intentStatement", "replayedSale", "validPrediction", "principalSettlement",
            "noticeCoverage", "optionsRecorded", "optionsOracle", "optionsAuthority", "optionsCheckpoint", "profileSettlement",
            "countedPaths", "batchOutcomes", "siteCensus", "siteRecovery", "countedPredictions",
            "branchRecovery", "branchDeposit", "branchIntent", "branchWindows"))))

    def test_shared_native_bundle(self):
        snapshot = access.Snapshot.read(access.ROOT)
        nodes = access.graph(snapshot)
        expected = snapshot.origins()
        application = access.projection(nodes, expected)
        native = access.native_projection(nodes, expected)
        declarations = "\n".join(access.bundle_declarations(nodes, expected))
        self.assertIn(declarations, application)
        self.assertIn(declarations, native)
        joint = access.signed_native_projection(nodes, expected)
        self.assertIn(declarations, joint)
        emitted = [line.split()[1] for line in joint.splitlines() if line.startswith("theorem ")]
        self.assertCountEqual(emitted, access.JOINT_THEOREMS)
        self.assertTrue(joint.endswith(access.theorem_audit(access.JOINT_THEOREMS) + "\n"))
        self.assertIn("theorem nativeSpending : SoraSwap.NativeSpending.Checked bundle", joint)
        self.assertIn("SoraSwap.NativeSpending.verified checked", joint)
        self.assertIn("theorem nativePermits : SoraSwap.NativePermits.Checked bundle", joint)
        self.assertIn("SoraSwap.NativePermits.verified checked", joint)
        self.assertIn("SoraSwap.AmountCoverage.verified abiChecked (by decide +kernel)", joint)
        self.assertIn("SoraSwap.AmountBindingCoverage.verified (by decide +kernel)", joint)
        self.assertIn("SoraSwap.NativeRecalculation.verified nativeSignedOperations", joint)
        self.assertIn("SoraSwap.NativeRecalculationExample.verified nativeOperationExample", joint)
        self.assertIn("SoraSwap.NativeStateEvidence.verified nativeRecalculation", joint)
        self.assertIn("SoraSwap.NativeStateExample.verified nativeRecalculationExample", joint)
        self.assertIn("SoraSwap.NativeStateCatalog.verified nativeStateEvidence", joint)
        self.assertIn("import NativeOwnerPayment", joint)
        self.assertIn("theorem nativeOwnerPayment : SoraSwap.NativeOwnerPayment.Settled bundle", joint)
        self.assertIn("SoraSwap.NativeOwnerPayment.settled checked (by rw [exact_transfer]", joint)
        self.assertIn("theorem nativeOwnership : SoraSwap.NativeOwnership.Checked bundle", joint)
        self.assertIn("SoraSwap.NativeOwnership.verified checked", joint)
        self.assertIn("import NativeHandlerReceipt", joint)
        self.assertIn("theorem nativeRealization : SoraSwap.NativeRealization.Checked bundle", joint)
        self.assertIn("SoraSwap.NativeRealization.verified checked", joint)
        self.assertIn("theorem nativeHandlerReceipt : SoraSwap.NativeHandlerReceipt.Settled bundle", joint)
        self.assertIn("SoraSwap.NativeHandlerReceipt.settled checked (by rw [exact_transfer]", joint)
        self.assertIn("import NativeSignedCheck", joint)
        self.assertIn("theorem nativeSignedCheck : SoraSwap.NativeSignedCheck.Checked bundle", joint)
        self.assertIn("SoraSwap.NativeSignedCheck.verified checked", joint)
        self.assertIn("import NativeExact", joint)
        self.assertIn("theorem nativeExact : SoraSwap.NativeExact.Checked bundle", joint)
        self.assertIn("SoraSwap.NativeExact.verified checked", joint)
        self.assertIn("import NativeStorage", joint)
        self.assertIn("theorem nativeStorage : SoraSwap.NativeStorage.Checked bundle", joint)
        self.assertIn("SoraSwap.NativeStorage.verified checked", joint)
        self.assertIn("import NativePathExample", joint)
        self.assertIn("import NativeBinding", joint)
        self.assertIn("import NativeReviewExample", joint)
        self.assertIn("SoraSwap.NativeReview.verified checked routesChecked abiChecked bindingsChecked uniqueRules",
                      joint)
        self.assertIn("SoraSwap.NativeReview.Reserve.accepted_payment nativeIntentExample", joint)
        self.assertIn("import NativeContinuityExamples", joint)
        self.assertIn("import NativeFinite", joint)
        self.assertIn("SoraSwap.NativeFinite.Checked routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("import NativeDirectoryExample", joint)
        self.assertIn("import NativeShared", joint)
        self.assertIn("import NativeSharedExample", joint)
        self.assertIn("import NativeSharedOrder", joint)
        self.assertIn("import NativeSharedWallet", joint)
        self.assertIn("import NativeSharedWalletExample", joint)
        for unit in ("NativeSeries", "NativeSeriesOrigin", "NativeSeriesProof", "NativeSeriesCursor",
                     "NativeSeriesExample", "NativeSeriesReplay", "NativeLabels", "NativeLabelIssuer",
                     "NativeLabelPrivacy", "NativeLabelTrace", "NativeLabelExample", "NativeDebitCover", "NativePortfolio",
                     "NativePortfolioProof", "NativePortfolioExample", "NativeCredentials",
                     "NativeCredentialPrivacy", "NativeCredentialExample", "NativeCredentialReceipt",
                     "NativePrivateHistory", "NativePrivatePayment", "NativePrivateRelease", "NativePrivateExample",
                     "NativeInlineRelease", "NativeInlineExample", "NativeCurlPayment", "NativeCurlExample",
                     "NativeCurlEvidence", "NativeCurlDelivery",
                     "NativeFundingPeak", "NativeDelegatedPost", "NativeFundingReport", "NativeFundingExample",
                     "NativeFundingView", "NativeFundingPrivacy", "NativeFundingViewExample", "NativeEdPayment",
                     "NativeEdExample", "NativeEdVerify", "NativeHttpBody", "NativeEdChecked",
                     "NativeEdRelease", "NativeEdInlineExample", "NativeEdFileExample",
                     "NativeRequest", "NativeRequestExample",
                     "NativeOperationPaths", "NativeOperation", "NativeOperationAmounts", "NativeOperationOrder",
                     "NativeOperationReplay", "NativeOperationView", "NativeOperationStates",
                     "NativeSignedOperations", "NativeOperationReadings", "NativeOperationExample",
                     "NativeWalletMovements", "NativeWalletSelection", "NativeWalletAuthority",
                     "NativeWalletCuts", "NativeWalletLine", "NativeWalletDisclosure",
                     "NativeWalletStatement", "NativeWalletCheck", "NativeWalletCoverage",
                     "NativeWalletBalances", "NativeWalletTotals", "NativeWalletPortfolio",
                     "NativeWalletTwins", "NativeWalletExample"):
            self.assertIn(f"import {unit}\n", joint)
        self.assertIn("SoraSwap.NativeSeriesProof.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("NativeSeriesProof.verified checked routesChecked nativeShared nativeCompact nativeStorage", joint)
        self.assertIn("SoraSwap.NativeSeriesCursor.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeSeriesCursor.verified nativeSeries", joint)
        self.assertIn("SoraSwap.NativeSeriesExample.verified nativeSharedWalletExample", joint)
        self.assertIn("SoraSwap.NativeSeriesReplay.verified nativeSeriesExample nativeSeries", joint)
        self.assertIn("SoraSwap.NativeLabelIssuer.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeLabelIssuer.verified nativeSeries", joint)
        self.assertIn("SoraSwap.NativeLabelExample.verified nativeSeriesExample nativeLabelIssuer", joint)
        self.assertIn("SoraSwap.NativePortfolioProof.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativePortfolioProof.verified nativeLabelIssuer", joint)
        self.assertIn("SoraSwap.NativePortfolioExample.verified nativeSeriesExample nativeLabelIssuer nativePortfolio",
                      joint)
        self.assertIn("SoraSwap.NativeCredentials.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCredentials.verified nativePortfolio", joint)
        self.assertIn("SoraSwap.NativeCredentialReceipt.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCredentialReceipt.verified nativeCredentials", joint)
        self.assertIn("SoraSwap.NativePrivateHistory.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativePrivateHistory.verified nativeCredentialReceipt", joint)
        self.assertIn("SoraSwap.NativePrivatePayment.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativePrivatePayment.verified nativePrivateHistory", joint)
        self.assertIn("SoraSwap.NativePrivateRelease.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativePrivateRelease.verified nativePrivatePayment", joint)
        self.assertIn("SoraSwap.NativePrivateExample.verified nativePortfolioExample nativePrivateRelease", joint)
        self.assertIn("SoraSwap.NativeInlineRelease.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeInlineRelease.verified nativePrivateRelease", joint)
        self.assertIn("SoraSwap.NativeInlineExample.Example bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeInlineExample.verified nativePortfolioExample nativeInlineRelease", joint)
        self.assertIn("SoraSwap.NativeCurlPayment.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCurlPayment.verified nativeInlineRelease", joint)
        self.assertIn("SoraSwap.NativeCurlEvidence.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCurlEvidence.verified nativeCurlPayment", joint)
        self.assertIn("SoraSwap.NativeCurlEvidence.Example bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCurlEvidence.example_ok nativePortfolioExample nativeCurlEvidence", joint)
        self.assertIn("SoraSwap.NativeCurlDelivery.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCurlDelivery.verified nativeCurlEvidence", joint)
        self.assertIn("SoraSwap.NativeCurlDelivery.Example bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCurlDelivery.example_ok nativeCurlEvidenceExample", joint)
        self.assertIn("SoraSwap.NativeCurlDispatch.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCurlDispatch.verified nativeCurlDelivery", joint)
        self.assertIn("SoraSwap.NativeCurlDispatch.Example bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCurlDispatch.example_ok nativeCurlDeliveryExample", joint)
        self.assertIn("SoraSwap.NativeCurlExample.Example bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeCurlExample.verified nativePortfolioExample nativeCurlPayment", joint)
        self.assertIn("SoraSwap.FundingHistory.verified checked routesChecked", joint)
        self.assertIn("SoraSwap.NativeFundingReport.verified fundingHistory nativeSeries", joint)
        self.assertIn("SoraSwap.NativeFundingReport.attributed fundingHistory nativePrivatePayment", joint)
        self.assertIn("SoraSwap.NativeFundingExample.verified nativePortfolioExample privateFundingReport", joint)
        self.assertIn("SoraSwap.NativeFundingPrivacy.verified privateFundingReport nativeCurlPayment", joint)
        self.assertIn("SoraSwap.NativeFundingViewExample.verified nativePortfolioExample nativeFundingPrivacy", joint)
        self.assertIn("SoraSwap.NativeEdPayment.verified privateFundingReport", joint)
        self.assertIn("SoraSwap.NativeEdExample.verified nativePortfolioExample nativeEdPayment", joint)
        self.assertIn("SoraSwap.NativeEdVerify.verified nativeEdPayment", joint)
        self.assertIn("SoraSwap.NativeEdChecked.verified nativePortfolioExample nativeEdVerify", joint)
        self.assertIn("SoraSwap.NativeEdRelease.verified nativeEdVerify nativeInlineRelease", joint)
        self.assertIn("SoraSwap.NativeEdInlineExample.verified nativePortfolioExample nativeEdRelease", joint)
        self.assertIn("SoraSwap.NativeEdFileExample.verified nativePortfolioExample nativeEdRelease", joint)
        self.assertIn("SoraSwap.NativeRequest.verified nativeEdRelease", joint)
        self.assertIn("SoraSwap.NativeRequestExample.verified nativePortfolioExample nativeRequest", joint)
        self.assertIn("SoraSwap.NativeSignedOperations.verified abiChecked bindingsChecked nativeRequest", joint)
        self.assertIn("SoraSwap.NativeOperationReadings.checked nativeSignedOperations", joint)
        self.assertIn("SoraSwap.NativeOperationExample.verified abiChecked bindingsChecked nativeRequestExample", joint)
        self.assertIn("SoraSwap.NativeWalletCoverage.verified nativeOperationReadings", joint)
        self.assertIn("SoraSwap.NativeWalletPortfolio.verified nativeWalletStatement", joint)
        self.assertIn("SoraSwap.NativeWalletTwins.verified (by decide +kernel)", joint)
        self.assertIn("SoraSwap.NativeWalletExample.verified abiChecked bindingsChecked nativeRequestExample", joint)
        history = (access.ROOT / "formal/SoraSwap/FundingHistory.lean").read_text()
        delegated = history.split("def delegated : List String :=", 1)[1].split("]", 1)[0]
        self.assertCountEqual(re.findall(r'"([^"]+)"', delegated), access.DELEGATED_WRITES)
        self.assertIn("SoraSwap.NativeCredentialExample.verified nativePortfolioExample nativeCredentials", joint)
        self.assertIn("SoraSwap.NativeSharedWallet.Checked routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeSharedWallet.verified nativeCompact SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeSharedWalletExample.Example bundle routes", joint)
        self.assertIn("SoraSwap.NativeSharedWalletExample.verified nativeSharedExample nativeSharedWallet", joint)
        self.assertIn("SoraSwap.NativeShared.Checked bundle routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeShared.verified nativeContinuity", joint)
        self.assertIn("import NativeSourceExample", joint)
        self.assertIn("import NativeImageIndex", joint)
        self.assertIn("import NativeImageReplay", joint)
        self.assertIn("import NativeImageWallet", joint)
        self.assertIn("import NativeControlAudit", joint)
        self.assertIn("import NativeStatementExample", joint)
        self.assertIn("import NativeStatementIdle", joint)
        self.assertIn("import NativeStatementRecovery", joint)
        self.assertIn("SoraSwap.NativeStatementExample.verified nativeWalletExample", joint)
        self.assertIn("`nativeStatementExample", joint)
        self.assertIn("SoraSwap.NativeImageSigningExample.verified nativeRequestExample", joint)
        self.assertIn("`nativeImageSigningExample", joint)
        self.assertIn("SoraSwap.NativeImageDelivery.verified nativePortfolioExample nativeRequest", joint)
        self.assertIn("SoraSwap.NativeImageReserve.verified nativeImageDelivery", joint)
        self.assertIn("`nativeImageDelivery", joint)
        self.assertIn("`nativeImageReserve", joint)
        self.assertIn("SoraSwap.NativeImageReplay.verified nativeSourceReplay", joint)
        self.assertIn("SoraSwap.SourceProtection.verified nativeReplayInputs", joint)
        self.assertIn("NativeSourceReplay.verified nativeCompact nativeShared nativeReplayProtection", joint)
        self.assertIn("NativeSourceExample.verified nativeReviewExample nativeSourceReplay", joint)
        self.assertIn("import NativeBranchExample", joint)
        self.assertIn("NativeBranchReplay.verified nativeBranchInputs nativeSourceReplay", joint)
        self.assertIn("NativeBranchExample.verified countedPaths nativeReviewExample nativeBranchReplay", joint)
        self.assertIn("import NativeBranchStreamExample", joint)
        self.assertIn("import NativeBranchAccess", joint)
        self.assertIn("import NativeBranchAccessExample", joint)
        self.assertIn("NativeBranchAccessExample.verified nativeBranchStreamExample", joint)
        self.assertIn("import NativeEscrowExample", joint)
        self.assertIn("NativeEscrowProof.verified nativeCompact", joint)
        self.assertIn("NativeEscrowAccess.verified nativeEscrowProof nativeBranchAccess", joint)
        self.assertIn("NativeEscrowExample.verified nativeBranchAccessExample", joint)
        self.assertIn("NativeBranchAccess.verified nativeBranchStream", joint)
        self.assertIn("NativeBranchProof.verified nativeBranchReplay", joint)
        self.assertIn("NativeBranchStreamExample.verified nativeBranchExample", joint)
        for name in ("nativeReplayInputs", "nativeReplayProtection", "nativeSourceReplay", "nativeSourceExample",
                     "nativeBranchInputs", "nativeBranchReplay", "nativeBranchExample",
                     "nativeBranchStream", "nativeBranchStreamExample", "nativeBranchAccess",
                     "nativeBranchAccessExample", "nativeEscrowProof", "nativeEscrowAccess",
                     "nativeEscrowExample"):
            self.assertIn(name, access.JOINT_THEOREMS)
        self.assertIn("SoraSwap.NativeSharedExample.Example bundle routes", joint)
        self.assertIn("SoraSwap.NativeSharedExample.verified nativeReviewExample nativeContinuity", joint)
        self.assertIn("SoraSwap.NativeContinuity.verified nativeReview", joint)
        self.assertIn("SoraSwap.NativeDirectory.Checked routes SoraSwap.AssetBindings.all", joint)
        self.assertIn("SoraSwap.NativeDirectory.Reserve.verified nativeReviewExample nativeContinuity", joint)
        self.assertIn("\n".join(access.binding_declarations()), joint)
        self.assertIn("SoraSwap.NativeBinding.verified abiChecked bindingsChecked", joint)
        self.assertIn("import NativeIntentExample", joint)
        self.assertIn("SoraSwap.NativeSwapIntent.Checked bundle routes SoraSwap.AssetSignatures.all", joint)
        self.assertIn("SoraSwap.NativeSwapIntent.verified checked routesChecked abiChecked", joint)
        self.assertIn("SoraSwap.NativeIntentFocus.Checked routes SoraSwap.AssetSignatures.all", joint)
        self.assertIn("\n".join(access.abi_declarations()), joint)
        self.assertIn("SoraSwap.NativeIntent.Checked bundle routes SoraSwap.AssetSignatures.all", joint)
        self.assertIn("SoraSwap.NativeIntent.verified checked routesChecked abiChecked", joint)
        self.assertIn("SoraSwap.NativeIntent.Reserve.accepted_payment checked routesChecked abiChecked", joint)
        self.assertIn("theorem routesChecked : SoraSwap.AssetPath.Certified bundle routes", joint)
        self.assertIn("theorem liveRoutes : SoraSwap.AssetPath.Live bundle routes", joint)
        self.assertIn("import NativePathCounts", joint)
        self.assertIn("import NativePathPayment", joint)
        self.assertIn("import SoraSwap.SiteRecovery", joint)
        self.assertIn("SiteRecovery.verified bindingsChecked uniqueRules siteCensus", joint)
        self.assertIn("theorem countedPaths : SoraSwap.PathCounts.Checked bundle routes", joint)
        self.assertIn("SoraSwap.NativePathCounts.verified countedPaths nativePath", joint)
        self.assertIn("theorem batchOutcomes : SoraSwap.PathOutcomes.Classified bundle routes", joint)
        self.assertIn("theorem nativePath : SoraSwap.NativePath.Checked bundle routes", joint)
        self.assertIn("SoraSwap.NativePath.verified checked routesChecked", joint)
        self.assertIn("theorem nativePathExample : SoraSwap.NativePath.Reserve.Example bundle routes", joint)
        self.assertIn("SoraSwap.NativePath.Reserve.accepted_payment checked routesChecked", joint)
        self.assertIn("import NativeCompactExample", joint)
        self.assertIn("theorem nativeCompact : SoraSwap.NativeCompact.Checked bundle routes", joint)
        self.assertIn("SoraSwap.NativeCompact.verified checked routesChecked", joint)
        self.assertIn("theorem nativeCompactExample : SoraSwap.NativeCompact.Reserve.Example bundle routes", joint)
        self.assertIn("SoraSwap.NativeCompact.Reserve.accepted_payment checked routesChecked", joint)
        self.assertIn("import NativeInspection", joint)
        self.assertIn("theorem nativeInspection : ∀ out, SoraSwap.NativeCompact.inspect routes out", joint)
        self.assertIn("SoraSwap.NativeCompact.inspect_valid routesChecked", joint)
        self.assertIn("theorem nativeFocus : SoraSwap.NativeFocus.Checked routes", joint)
        self.assertIn("SoraSwap.NativeFocus.verified routes", joint)
        self.assertIn("import NativePhysical", joint)
        self.assertIn("theorem nativePhysical : SoraSwap.NativePhysical.Checked bundle", joint)
        self.assertIn("SoraSwap.NativePhysical.verified checked", joint)
        self.assertIn("theorem nativeReserveOrigin : SoraSwap.NativePhysical.Reserve.Example bundle", joint)
        self.assertIn("SoraSwap.NativePhysical.Reserve.accepted_payment checked (by rw [exact_transfer]", joint)
        self.assertIn("import NativeDisclosureExample", joint)
        self.assertIn("theorem nativeDisclosure : SoraSwap.NativeDisclosure.Checked bundle", joint)
        self.assertIn("SoraSwap.NativeDisclosure.verified checked", joint)
        self.assertIn("theorem nativeDisclosureExample : SoraSwap.NativeDisclosureExample.Example bundle", joint)
        self.assertIn("SoraSwap.NativeDisclosureExample.example_accepted checked (by rw [exact_transfer]", joint)
        self.assertIn("import NativeRestart", joint)
        self.assertIn("theorem nativeRestart : SoraSwap.NativeRestart.Checked bundle", joint)
        self.assertIn("SoraSwap.NativeRestart.verified checked", joint)
        self.assertIn("import NativePolicyExample", joint)
        self.assertIn("theorem nativePolicy : SoraSwap.NativePolicy.Checked bundle", joint)
        self.assertIn("SoraSwap.NativePolicy.verified checked", joint)
        self.assertIn("theorem nativeSchedule : SoraSwap.NativePolicy.Scheduled bundle", joint)
        self.assertIn("SoraSwap.NativePolicy.scheduled checked", joint)
        self.assertIn("theorem nativePolicyExample : SoraSwap.NativePolicyExample.Example bundle", joint)
        self.assertIn("SoraSwap.NativePolicyExample.example_accepted checked (by rw [exact_transfer]", joint)
        self.assertIn("import NativeDirectExample", joint)
        self.assertIn("theorem nativeDirect : SoraSwap.NativeDirect.Checked bundle", joint)
        self.assertIn("SoraSwap.NativeDirect.verified checked", joint)
        self.assertIn("theorem nativeDirectExample : SoraSwap.NativeDirectExample.Example bundle", joint)
        self.assertIn("SoraSwap.NativeDirectExample.example_accepted checked (by rw [exact_transfer]", joint)
        self.assertIn("theorem nativeSignedExample : SoraSwap.NativeSignedCheck.Example bundle", joint)
        self.assertIn("SoraSwap.NativeSignedCheck.example_accepted checked (by rw [exact_transfer]", joint)
        self.assertIn("theorem nativeFunding : SoraSwap.NativeFunding.Settled bundle", joint)
        self.assertIn("SoraSwap.NativeFunding.settled checked (by rw [exact_transfer]", joint)
        self.assertIn("theorem nativePrincipal : SoraSwap.NativeScale.Checked bundle", native)
        self.assertIn("SoraSwap.NativeScale.verified checked", native)
        self.assertIn("theorem nativeWallets : SoraSwap.NativeWallet.Checked bundle", native)
        self.assertIn("SoraSwap.NativeWallet.verified nativePrincipal", native)
        self.assertIn("theorem nativeOccurrences : SoraSwap.NativeOccurrence.Checked bundle", native)
        self.assertIn("SoraSwap.NativeOccurrence.verified checked", native)
        for op in access.WRITES:
            self.assertIn(f"theorem exact_{op} : origins", native)
        with self.assertRaisesRegex(ValueError, "incomplete principal"):
            access.native_projection(nodes, {"transfer": expected["transfer"]})

    def test_kernel_requires_order_even_with_correct_origins(self):
        name = "vaults.manager.deposit"
        nodes = {name: access.Function("kotoage", "assetOps", ["transfer", "mint"], [])}
        expected = {op: [name] if op in nodes[name].direct else [] for op in access.WRITES}
        ref = f"SoraSwap.AssetRoutes.«{name}»"
        source = "\n".join(["import SoraSwap.AssetRoutes", "import SoraSwap.AssetPathLive",
                            *access.bundle_declarations(nodes, expected, routes={name: ref})])
        project = access.ROOT / "formal"
        access.check_bundle(source, project)
        self.assertEqual(source.count(ref), 1)
        for body in (
            ".seq (.write 1 .mint) (.write 0 .transfer)",
            ".choice (.write 0 .transfer) (.write 1 .mint)",
            ".seq (.write 0 .transfer) (.loop 2 (.write 1 .mint))",
            ".seq (.write 0 .transfer) (.seq .ret (.write 1 .mint))",
            ".choice .skip (.seq (.write 0 .transfer) (.write 1 .mint))",
            ".skip",
        ):
            with self.subTest(body=body), self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                access.check_bundle(source.replace(ref, "(" + body + ")"), project)
        with self.assertRaisesRegex(ValueError, "inventory"):
            access.bundle_declarations(nodes, expected, routes={})
        with self.assertRaisesRegex(ValueError, "unexpected route"):
            access.bundle_declarations(nodes, expected, routes={name: ref.replace("deposit", "claim")})

    def test_unique_names_for_all_public_rules(self):
        project = access.ROOT / "formal"
        src = """import SoraSwap.AssetRuleIdentity
open SoraSwap.AssetRuleIdentity
example : ordered ["alpha","beta","gamma"] = true := by decide +kernel
"""
        access.check_bundle(src, project)
        for changed in ('"alpha","alpha","gamma"', '"alpha","beta","alpha"', '"beta","alpha"'):
            with self.subTest(names=changed), self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                access.check_bundle(src.replace('"alpha","beta","gamma"', changed), project)

    def test_kernel_matches_writer_abi_inventory(self):
        name = "cover.policy_manager.fund_reserve"
        other = "cover.policy_manager.quote"
        nodes = {name: access.Function("kotoage", "assetOps", ["transfer"], []),
                 other: access.Function("view", "anyone", [], [])}
        expected = {op: [name] if op == "transfer" else [] for op in access.WRITES}
        project = access.ROOT / "formal"
        signature = f'⟨"{name}", [⟨"amount", .quantity⟩]⟩'
        source = "\n".join(["import SoraSwap.AssetSignatures", *access.bundle_declarations(nodes, expected),
                            *access.abi_declarations()])

        def check(entries):
            access.check_bundle(source.replace("SoraSwap.AssetSignatures.all", f"[{entries}]"), project)

        check(signature)
        for altered in ("", signature + "," + signature, signature.replace(name, other),
                        signature.replace("amount", "am:ount"),
                        signature.replace(".quantity⟩", '.quantity⟩, ⟨"amount", .integer⟩')):
            with self.subTest(entries=altered), self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                check(altered)

    def test_kernel_pins_options_oracle_parameters_and_entry_roles(self):
        snapshot = access.Snapshot.read(access.ROOT)
        path = access.ROOT / "contracts/options/factory.ko"
        original = snapshot.sources[path].decode()
        expected = {op: [] for op in access.WRITES}

        def check(headers, entries):
            # Exercise the two halves separately. Keep the other projection unchanged.
            edited = replace(snapshot, sources={**snapshot.sources, path: headers.encode()})
            table = access.declarations(access.permission_tokens(entries))
            nodes = {f"options.factory.{fn}": access.Function(kind, role, [], [])
                     for fn, (kind, role, _) in table.items()}
            source = "\n".join(["import Lean", "import SoraSwap.OptionsOracle",
                                *access.bundle_declarations(nodes, expected), "open SoraSwap",
                                *access.options_oracle_declarations(edited), access.theorem_audit(("optionsOracle",))])
            access.check_bundle(source, access.ROOT / "formal")

        check(original, original)
        head, tail = original.split("kotoage fn settle_outperformance_series(")
        start = head + "kotoage fn settle_outperformance_series("
        for old, new in (("decimal final_quote_mark", "int final_quote_mark"),
                         ("int final_mark_bps", "int last_mark_bps"),
                         ("int base_return_bps,\n        int quote_return_bps",
                          "int quote_return_bps,\n        int base_return_bps")):
            self.assertIn(old, tail)
            with self.subTest(header=new), self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                check(start + tail.replace(old, new, 1), original)
        for old, new in (("authorize(Entry)", "authorize(AssetOps)"),
                         ("kotoage fn publish_shout_mark", "view fn publish_shout_mark"),
                         ("settle_shout_series", "settle_changed_series")):
            self.assertIn(old, tail)
            with self.subTest(entry=new), self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                check(original, start + tail.replace(old, new, 1))

    def test_kernel_excludes_syntactic_write_after_return(self):
        name = "cover.policy_manager.fund_reserve"
        nodes = {name: access.Function("kotoage", "assetOps", ["transfer"], [])}
        expected = {op: [name] if op == "transfer" else [] for op in access.WRITES}
        ref = f"SoraSwap.AssetRoutes.«{name}»"
        source = "\n".join(["import SoraSwap.AssetRoutes", "import SoraSwap.AssetPathLive",
                            *access.bundle_declarations(nodes, expected, routes={name: ref})])
        project = access.ROOT / "formal"
        access.check_bundle(source, project)
        dead = source.replace(ref, "(.seq .ret (.write 0 .transfer))")
        access.check_bundle(dead.split("theorem liveRoutes")[0], project)
        with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
            access.check_bundle(dead, project)

    def test_generated_theorems_need_independent_proofs(self):
        project = access.ROOT / "formal"
        audit = access.theorem_audit(("proofOfPayment",))
        access.check_bundle("import Lean\ntheorem proofOfPayment : True := by trivial\n" + audit, project)
        for body, expected in [
            ("", "proofOfPayment"),
            ("axiom proofOfPayment : True", "expected a theorem"),
            ("axiom trustedInput : True\ntheorem proofOfPayment : True := trustedInput", "unexpected axiom"),
        ]:
            with self.subTest(body=body), self.assertRaisesRegex(ValueError, expected):
                access.check_bundle("import Lean\n" + body + "\n" + audit, project)
        for names in [(), ("payment", "payment"), ("bad name",)]:
            with self.subTest(names=names), self.assertRaises(ValueError):
                access.theorem_audit(names)

    def test_public_endpoints_require_current_reads_or_reviewed_dispatch(self):
        snapshot = access.Snapshot.read(access.ROOT)
        imports = access.imports(access.graph(snapshot))
        self.assertEqual(access.check_endpoints(snapshot, imports), 80)
        root = "dlmm.dlmm_router.route_swap"
        with self.assertRaisesRegex(ValueError, "delegated principal paths"):
            access.check_endpoints(snapshot, {**imports, root: set()})
        with self.assertRaisesRegex(ValueError, "delegated principal paths"):
            access.check_endpoints(snapshot, {**imports, "farms.farm.claim": {root}})

        # An old(...) read, a proof inside the body or a quoted word
        # cannot stand in for either final ledger expression.
        source = """
        kotoage fn pay()
          ensures(old(ledger::asset::balance(account: who(), asset_definition: coin)) > 0)
          ensures(ledger::asset::total_supply(asset_definition: coin) ==
                  old(ledger::asset::total_supply(asset_definition: coin)))
          ensures("ledger::asset::balance(" != "")
        { prove(ledger::asset::balance(account: a, asset_definition: coin) > 0); }
        """
        self.assertEqual(access.final_reads(source), {"pay": {"total_supply"}})
        self.assertEqual(access.final_reads(source.replace("old(", "(", 1)),
                         {"pay": {"balance", "total_supply"}})

    def test_local_and_imported_calls_survive_branching_and_postconditions(self):
        source = """
        seiyaku DlmmRouter {
            kotoage fn run() authorize(AssetOps)
                ensures(match x { Option::some(v) => true, Option::none => false, })
            {
                // withdrawal(); "discarded"
                if x { pay(); } else { quote(); }
                DlmmPool::at(address: PoolContract).swap_exact_in_base();
            }
            fn pay() { ledger::asset::transfer(); }
            fn quote() { let msg = "pay();"; }
        }
        """
        def read(text):
            return access.extract("dlmm.dlmm_router", text, {"pay": ["transfer()"]})

        rows = read(source)
        self.assertEqual(rows["dlmm.dlmm_router.run"], access.Function(
            "kotoage", "assetOps", [],
            ["dlmm.dlmm_router.pay", "dlmm.dlmm_router.quote", "dlmm.dlmm_pool.swap_exact_in_base"]))
        self.assertEqual(rows["dlmm.dlmm_router.quote"].calls, [])
        self.assertEqual(rows["dlmm.dlmm_router.pay"].direct, ["transfer"])
        for before, after in (("PoolContract", "Alternate"), ("AssetOps", "AssetOps || anyone"),
                              ("AssetOps", "unknown"), ("pay();", "unknown();"),
                              ("transfer();", "mint();"), ("fn pay()", "fn other()")):
            with self.subTest(mutation=after), self.assertRaises(ValueError):
                read(source.replace(before, after))

    def test_unsupported_edges_stop_projection(self):
        root = access.Function("kotoage", "anyone", [], ["child.contract.f"])
        helper = access.Function("private", "initializer", [], [])
        for nodes in ({"root.contract.f": root},
                      {"root.contract.f": root, "child.contract.f": helper},
                      {"child.contract.f": root}):
            with self.assertRaises(ValueError):
                access.projection(nodes, {op: [] for op in access.WRITES})
            with self.assertRaises(ValueError):
                access.imports(nodes)

    def test_transitive_imports_in_actual_bundle(self):
        graph = access.graph(access.Snapshot.read(access.ROOT))
        dependencies = access.imports(graph)
        self.assertEqual(set(dependencies), {n for n, f in graph.items() if f.kind != "private"})
        # The hook calls a router through a local helper. The router calls
        # a pool through another helper, including a read-only quote path.
        self.assertEqual(dependencies["dlmm_hooks.hook_manager.native_twamm_tick"], {
            "dlmm.dlmm_router.router_config", "dlmm.dlmm_router.quote_direct",
            "dlmm.dlmm_router.route_exact_in_base", "dlmm.dlmm_router.route_exact_in_quote",
            "dlmm.dlmm_pool.quote_exact_in", "dlmm.dlmm_pool.swap_exact_in_base",
            "dlmm.dlmm_pool.swap_exact_in_quote",
        })
        self.assertEqual(dependencies["launchpad.sale_factory.finalize_sale_activation"], {
            "launchpad.liquidity_executor.executor_config",
            "launchpad.liquidity_executor.seed_liquidity",
            "dlmm.dlmm_pool.seed_launchpad_liquidity",
        })

    def test_signed_funding_needs_a_real_transfer_path(self):
        build_lean_modules("SoraSwap.PermitFunding")
        root = "cover.policy_manager.fund_reserve"
        helper = "cover.policy_manager.move_asset"
        nodes = {
            root: access.Function("kotoage", "assetOps", [], [helper]),
            helper: access.Function("private", "initializer", ["transfer"], []),
        }
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = [root]
        self.assertIn("theorem permitFunding : SoraSwap.PermitFunding.Settled bundle",
                      access.projection(nodes, expected))
        access.verify(nodes, expected)
        # Even a matching, empty inventory cannot supply the example's debit.
        nodes[root] = access.Function("kotoage", "assetOps", [], [])
        expected["transfer"] = []
        with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
            access.verify(nodes, expected)

    def test_n3x_journal_requires_exact_operations_and_tolerance_role(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit", "SoraSwap.N3xJournal")
        effects = {
            "burn_and_redeem": ["burn", "transfer"],
            "claim_fees": ["transfer"],
            "deposit_and_mint": ["transfer", "mint"],
            "set_target_tolerance_bps": [],
        }

        def projected(change=None, ops=None, role="assetOps"):
            nodes = {}
            expected = {op: [] for op in access.WRITES}
            for fn, original in effects.items():
                name = "n3x.n3x_hub." + fn
                writes = ops if fn == change else original
                nodes[name] = access.Function("kotoage", role if fn == change else "assetOps", writes, [])
                for op in writes:
                    expected[op].append(name)
            return nodes, expected

        self.assertIn("theorem n3xJournal : SoraSwap.N3xJournal.Checked bundle",
                      access.projection(*projected()))
        access.verify(*projected())
        for fn, writes in effects.items():
            for missing in writes:
                with self.subTest(fn=fn, missing=missing), self.assertRaisesRegex(
                        ValueError, "Lean asset access check failed"):
                    access.verify(*projected(fn, [op for op in writes if op != missing]))
        for ops, role in [(["transfer"], "assetOps"), ([], "anyone")]:
            with self.subTest(ops=ops, role=role), self.assertRaisesRegex(
                    ValueError, "Lean asset access check failed"):
                access.verify(*projected("set_target_tolerance_bps", ops, role))

    def test_vault_journal_needs_all_four_effects_even_with_matching_inventory(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit", "SoraSwap.VaultJournal")
        effects = {
            "vaults.manager.deposit": ["transfer", "mint"],
            "vaults.manager.request_redeem": ["burn"],
            "vaults.manager.claim_redeem": ["transfer"],
        }

        def projected(missing=None):
            nodes = {}
            expected = {op: [] for op in access.WRITES}
            for name in sorted(effects):
                keep = [op for op in effects[name] if (name, op) != missing]
                nodes[name] = access.Function("kotoage", "assetOps", keep, [])
                for op in keep:
                    expected[op].append(name)
            return nodes, expected

        self.assertIn("theorem vaultJournal : SoraSwap.VaultJournal.Checked bundle",
                      access.projection(*projected()))
        access.verify(*projected())
        for name, ops in effects.items():
            for op in ops:
                with self.subTest(name=name, op=op), self.assertRaisesRegex(
                        ValueError, "Lean asset access check failed"):
                    access.verify(*projected((name, op)))

    def test_escrow_journal_needs_each_venue_and_transfer_root(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit", "SoraSwap.EscrowJournal")
        names = (["escrow.conditional_escrow." + fn for fn in (
            "accept_escrow", "cancel_escrow", "native_by_call_settle", "open_escrow", "refund_expired")]
            + ["intents.settlement_router." + fn for fn in ("cancel_intent", "fill_intent", "open_intent")])
        nodes = {name: access.Function("kotoage", "assetOps", ["transfer"], []) for name in names}
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = names
        self.assertIn("theorem escrowJournal : SoraSwap.EscrowJournal.Checked bundle",
                      access.projection(nodes, expected))
        access.verify(nodes, expected)
        for missing in names:
            with self.subTest(missing=missing):
                incomplete = {**nodes, missing: access.Function("kotoage", "assetOps", [], [])}
                expected["transfer"] = [name for name in names if name != missing]
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    access.verify(incomplete, expected)

    def test_liquidation_pass_needs_both_transfer_roots(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit", "SoraSwap.LiquidationPass")
        names = ["perps.perps_engine.native_lifecycle_tick", "perps.perps_engine.run_liquidation_pass"]
        nodes = {name: access.Function("kotoage", "assetOps", ["transfer"], []) for name in names}
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = names
        self.assertIn("theorem liquidationPass : SoraSwap.LiquidationPass.Checked bundle",
                      access.projection(nodes, expected))
        access.verify(nodes, expected)
        for missing in names:
            with self.subTest(missing=missing):
                incomplete = {**nodes, missing: access.Function("kotoage", "assetOps", [], [])}
                expected["transfer"] = [name for name in names if name != missing]
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    access.verify(incomplete, expected)

    def test_farm_journal_needs_all_four_transfer_roots(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit", "SoraSwap.FarmBudget")
        names = ["farms.farm." + name for name in ("claim", "fund_rewards", "stake", "unstake")]
        nodes = {name: access.Function("kotoage", "assetOps", ["transfer"], []) for name in names}
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = names
        self.assertIn("theorem farmBudget : SoraSwap.FarmBudget.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem farmCalls : SoraSwap.FarmCalls.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem farmJournal : SoraSwap.FarmJournal.Checked bundle",
                      access.projection(nodes, expected))
        access.verify(nodes, expected)
        # Even if the declaration inventory follows a removed payment,
        # the proof still requires each real named root to reach a transfer.
        for missing in names:
            with self.subTest(missing=missing):
                incomplete = {**nodes, missing: access.Function("kotoage", "assetOps", [], [])}
                expected["transfer"] = [name for name in names if name != missing]
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    access.verify(incomplete, expected)

    def test_auction_journal_needs_a_settlement_transfer(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.AuctionEpoch", "SoraSwap.EffectAudit")
        root = "batch_amm.epoch_auction.settle_order"
        helper = "batch_amm.epoch_auction.move_asset"
        nodes = {
            root: access.Function("kotoage", "assetOps", [], [helper]),
            helper: access.Function("private", "initializer", ["transfer"], []),
        }
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = [root]
        self.assertIn("theorem auctionJournal : SoraSwap.AuctionJournal.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem auctionEpoch : SoraSwap.AuctionEpoch.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem screenedOperations : SoraSwap.SignerJournal.Checked bundle :=\n"
                      "  SoraSwap.SignerJournal.verified signedOperations", access.projection(nodes, expected))
        self.assertIn("theorem fragmentOperations : SoraSwap.FragmentJournal.Checked bundle :=\n"
                      "  SoraSwap.FragmentJournal.verified checked", access.projection(nodes, expected))
        self.assertIn("theorem checkedDebits : SoraSwap.CheckedDebits.Checked bundle :=\n"
                      "  SoraSwap.CheckedDebits.verified checked", access.projection(nodes, expected))
        self.assertIn("theorem principalAudit : SoraSwap.PrincipalAudit.Checked bundle :=\n"
                      "  SoraSwap.PrincipalAudit.verified checked", access.projection(nodes, expected))
        self.assertIn("theorem browserKnowledge : SoraSwap.BrowserKnowledge.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem timedHistory : SoraSwap.TimedHistory.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem signedBudget : SoraSwap.SignedBudget.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem multiSigner : SoraSwap.MultiSigner.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem jointBudget : SoraSwap.JointBudget.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem signerAudit : SoraSwap.SignerAudit.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem spendAudit : SoraSwap.SpendAudit.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem effectAudit : SoraSwap.EffectAudit.Checked bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem scaledAmounts : SoraSwap.ScaleHistory.Exact bundle",
                      access.projection(nodes, expected))
        self.assertIn("theorem journalReplay : SoraSwap.AssetReplay.Checked bundle",
                      access.projection(nodes, expected))
        access.verify(nodes, expected)
        # The empty inventory agrees with the changed plan. The settlement
        # theorem still needs a transfer reachable from this public root.
        nodes[helper].direct.clear()
        expected["transfer"] = []
        with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
            access.verify(nodes, expected)

    def test_kernel_requires_public_claims_across_imports(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit", "SoraSwap.AssetClaims",
                           "SoraSwap.GrantComparison")
        nodes = {
            "a.c.run": access.Function("kotoage", "assetOps", [], ["b.c.run", "b.c.quote"]),
            "b.c.run": access.Function("kotoage", "assetOps", [], ["c.c.pay"]),
            "b.c.quote": access.Function("view", "anyone", [], []),
            "c.c.pay": access.Function("kotoage", "assetOps", ["transfer"], []),
        }
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = ["a.c.run", "b.c.run", "c.c.pay"]
        counts = {fn: 1 for fn in expected["transfer"]}
        access.verify(nodes, expected, counts=counts)
        program = access.projection(nodes, expected, counts=counts, compared=list(nodes))
        self.assertIn("theorem comparedJournal : SoraSwap.AssetClaims.ComparedJournal", program)
        access.verify(nodes, expected, counts=counts, compared=list(nodes))
        # The read-only quote needs no asset claim, but must still be compared.
        with self.assertRaisesRegex(ValueError, "ComparedAssets.covers bundle compared"):
            access.verify(nodes, expected, counts=counts, compared=list(counts))
        for changed in ({"a.c.run": 1, "c.c.pay": 2}, {**counts, "b.c.run": 0}):
            with self.assertRaisesRegex(ValueError, "AssetClaims.covers bundle counts"):
                access.verify(nodes, expected, counts=changed)
        for bad in ({"a.c.run": -1}, {"a.c.run": True}, {"z.c.unknown": 1}):
            with self.assertRaises(ValueError):
                access.projection(nodes, expected, counts=bad)

    def test_kernel_requires_complete_ordered_return_groups(self):
        build_lean_modules("SoraSwap.AssetClauses", "SoraSwap.EffectAudit")
        root = "a.c.pay"
        nodes = {root: access.Function("kotoage", "assetOps", ["transfer"], [])}
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = [root]
        counts = {root: 4}

        def verify(ids):
            post = access.Postconditions((2, 3), ids, True, True, False)
            access.verify(nodes, expected, counts=counts, posts={root: post})

        verify((2, 3, 2, 3))
        for altered in ((2, 3, 3, 2), (2, 3, 2, 2), (2, 3)):
            with self.assertRaisesRegex(ValueError, "AssetClauses.covers counts clauses"):
                verify(altered)
        with self.assertRaisesRegex(ValueError, "positive postcondition counts"):
            access.projection(nodes, expected, counts=counts, posts={})

    def test_kernel_checks_compared_functions_and_imported_views(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit", "SoraSwap.GrantComparison")
        nodes = {
            "a.c.run": access.Function("kotoage", "assetOps", ["transfer"], ["b.c.quote"]),
            "b.c.quote": access.Function("view", "anyone", [], ["c.c.price"]),
            "c.c.price": access.Function("view", "anyone", [], []),
        }
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = ["a.c.run"]
        compared = list(nodes)
        program = access.projection(nodes, expected, compared=compared[::-1])
        self.assertIn("theorem grantComparison : SoraSwap.GrantComparison.Checked bundle compared", program)
        self.assertIn("theorem matchedPositions : SoraSwap.GrantComparison.Positions bundle", program)
        access.verify(nodes, expected, compared=compared[::-1])
        for changed in (compared[1:], compared[:-1], compared + ["a.c.run"],
                        ["a.c.run", "b.c.quote", "c.c.other"]):
            with self.subTest(names=changed), self.assertRaisesRegex(
                    ValueError, "ComparedAssets.covers bundle compared"):
                access.verify(nodes, expected, compared=changed)

    def test_kernel_checks_import_sets_per_root(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit")
        nodes = {
            "a.c.run": access.Function("kotoage", "assetOps", [], ["a.c.local", "a.c.quote"]),
            "a.c.local": access.Function("private", "initializer", [], ["b.c.run", "b.c.run"]),
            "a.c.quote": access.Function("view", "anyone", [], ["c.c.price"]),
            "b.c.run": access.Function("kotoage", "assetOps", [], ["b.c.helper"]),
            "b.c.helper": access.Function("private", "initializer", [], ["c.c.pay", "a.c.read"]),
            "c.c.pay": access.Function("kotoage", "assetOps", ["transfer"], []),
            "c.c.price": access.Function("view", "anyone", [], []),
            "a.c.read": access.Function("view", "anyone", [], []),
        }
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = ["a.c.run", "b.c.run", "c.c.pay"]
        reported = access.imports(nodes)
        self.assertEqual(reported, {
            "a.c.run": {"b.c.run", "c.c.price", "c.c.pay", "a.c.read"},
            "a.c.quote": {"c.c.price"}, "b.c.run": {"c.c.pay", "a.c.read"},
            "c.c.pay": set(), "c.c.price": set(), "a.c.read": set(),
        })
        access.verify(nodes, expected, reported)
        # All of these leave the set of public transfer origins unchanged.
        # Even a read-only method and a callback to the original contract
        # must be attributed to the correct root.
        for root, targets in (
            ("a.c.run", reported["a.c.run"] - {"c.c.pay"}),
            ("a.c.run", reported["a.c.run"] - {"a.c.read"}),
            ("a.c.run", reported["a.c.run"] | {"a.c.quote"}),
            ("a.c.quote", {"a.c.read"}),
        ):
            with self.subTest(root=root, targets=targets), self.assertRaisesRegex(
                    ValueError, "importsAgree bundle reported"):
                access.verify(nodes, expected, {**reported, root: targets})
        for bad in ({**reported, "a.c.run": {"b.c.helper"}},
                    {k: v for k, v in reported.items() if k != "a.c.read"}):
            with self.assertRaises(ValueError):
                access.projection(nodes, expected, bad)

    def test_kernel_refuses_an_unrestricted_nested_transfer(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit")
        # The imported contract can make the transfer. This caller cannot.
        nodes = {
            "root.contract.f": access.Function("kotoage", "anyone", [], ["root.contract.helper"]),
            "root.contract.helper": access.Function("private", "initializer", [], ["child.contract.pay"]),
            "child.contract.pay": access.Function("kotoage", "assetOps", ["transfer"], []),
        }
        with self.assertRaisesRegex(ValueError, "approved bundle = true.*is false"):
            access.verify(nodes, {op: [] for op in access.WRITES})

    def test_kernel_requires_the_exact_set_of_public_callers(self):
        build_lean_modules("SoraSwap.AssetReplay", "SoraSwap.EffectAudit")
        nodes = {
            "r.c.x": access.Function("kotoage", "assetOps", [], ["r.c.pay"]),
            "r.c.y": access.Function("kotoage", "assetOps", [], []),
            "r.c.pay": access.Function("private", "initializer", ["transfer"], []),
        }
        expected = {op: [] for op in access.WRITES}
        expected["transfer"] = ["r.c.x"]
        access.verify(nodes, expected)
        # The role policy already allows both entrypoints. Adding an edge or
        # moving the only edge must still invalidate the reviewed inventory.
        nodes["r.c.y"].calls.append("r.c.pay")
        for remove in (False, True):
            if remove:
                nodes["r.c.x"].calls.clear()
            with self.subTest(remove=remove), self.assertRaisesRegex(ValueError, "origins bundle"):
                access.verify(nodes, expected)


if __name__ == "__main__":
    unittest.main()
