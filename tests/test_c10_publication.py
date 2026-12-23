# SPDX-License-Identifier: Apache-2.0
"""Integrity of the public fixture inventory and generated Lean obligations."""
import os
import re
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_c10_publication as frames


class Publication(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.owners = ("vaults.manager", "dlmm.dlmm_pool")
        for index, name in enumerate(self.owners):
            folder = self.root / name
            folder.mkdir()
            (self.root / (name + ".norito")).write_bytes(bytes([index]) * 128)
            for j, field in enumerate(frames.FIELDS):
                (folder / (field + ".raw")).write_bytes(bytes([index, j]))

    def read(self):
        return frames.read(self.root, self.owners)

    def test_compiler_order_and_fields(self):
        first, second = self.read()
        self.assertEqual(first[0], bytes(128))
        self.assertEqual(second[1], tuple(bytes([1, j]) for j in range(14)))
        self.assertEqual(frames.read(self.root, self.owners[::-1]), (second, first))

    def test_inventory(self):
        for owners in ((), self.owners[:1], self.owners * 2, ("../bad",), ("extra.image",), ("Bad.owner",)):
            with self.subTest(owners=owners), self.assertRaises(ValueError):
                frames.read(self.root, owners)
        (self.root / self.owners[0] / "states.raw").unlink()
        with self.assertRaisesRegex(ValueError, "fields"):
            self.read()

    def test_empty_extra_and_oversized(self):
        fields = self.root / self.owners[1]
        (fields / "unknown.raw").write_bytes(b"X")
        with self.assertRaisesRegex(ValueError, "fields"):
            self.read()
        (fields / "unknown.raw").unlink()
        with patch.object(frames, "LIMIT", 127), self.assertRaisesRegex(ValueError, "bounded"):
            self.read()
        (fields / "permissions.raw").write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "bounded"):
            self.read()

    def test_no_substitution(self):
        path = self.root / self.owners[0] / "states.raw"
        path.unlink()
        path.symlink_to(path.parent / "permissions.raw")
        with self.assertRaisesRegex(ValueError, "bounded"):
            self.read()

    def test_bounds_and_lean_input(self):
        msg, fields = self.read()[0]
        raw = bytes(range(129))
        self.assertEqual(frames.octets(raw), "List.flatten [\n  CodeC10Header.octets 128 0x"
                         + raw[:128][::-1].hex() + ",\n  CodeC10Header.octets 1 0x80]")
        source = frames.module(3, (msg, fields))
        for term in ("compiled[3]?", "selectorTables[3]?", "registryCodes[3]?",
                     "NativeC10Envelope.frame packet = message", "NativeC10Envelope.parse 128 message",
                     "NativeC10Projection.project file code = some packet"):
            self.assertIn(term, source)
        self.assertNotIn("native_decide", source)
        self.assertNotIn("sorry", source)
        (self.root / self.owners[0] / "states.raw").write_bytes(msg)
        with self.assertRaisesRegex(ValueError, "cannot fit"):
            self.read()

    def test_entire_bundle(self):
        with self.assertRaises(ValueError):
            frames.bundle(0)
        source = frames.bundle(2)
        self.assertIn("NativeC10Archive.Verified compiled registryCodes", source)
        self.assertIn("import NativeC10Operations", source)
        self.assertIn("NativeC10Package.Sound compiled registryCodes bundle", source)
        self.assertIn("targetCalls selectors signingBytes :=", source)
        self.assertIn("NativeC10Package.sound imageCoverage everyMessage selectorCheck", source)
        self.assertIn("`paymentReceipts", source)
        self.assertIn("import NativeC10ByteReceipt", source)
        self.assertIn("NativeC10ByteReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10ByteReceipt.sound byteControl paymentReceipts", source)
        self.assertIn("`byteReceipts", source)
        self.assertIn("import NativeC10GuestReceipt", source)
        self.assertIn("NativeC10GuestReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10GuestReceipt.sound guestAssets byteReceipts", source)
        self.assertIn("`guestReceipts", source)
        self.assertIn("import NativeC10JournalReceipt", source)
        self.assertIn("import NativeC10ArgumentReceipt", source)
        self.assertIn("NativeC10ArgumentReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10ArgumentReceipt.sound writerArguments linkedChain journalReceipts", source)
        self.assertIn("`argumentReceipts", source)
        self.assertIn("import NativeC10ChildReceipt", source)
        self.assertIn("NativeC10ChildReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10ChildReceipt.sound childSchemas linkedChain argumentReceipts", source)
        self.assertIn("`childReceipts", source)
        self.assertIn("import NativeC10DeliveryReceipt", source)
        self.assertIn("NativeC10DeliveryReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10DeliveryReceipt.sound deliverySchemas linkedChain childReceipts", source)
        self.assertIn("`deliveryReceipts", source)
        self.assertIn("import NativeC10RollbackReceipt", source)
        self.assertIn("NativeC10RollbackReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10RollbackReceipt.sound outcomeCatalog byteControl deliveryReceipts", source)
        self.assertIn("`rollbackReceipts", source)
        self.assertIn("import NativeC10ReturnReceipt", source)
        self.assertIn("NativeC10ReturnReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10ReturnReceipt.sound rollbackReceipts", source)
        self.assertIn("`returnReceipts", source)
        self.assertIn("import NativeC10PrincipalReceipt", source)
        self.assertIn("NativeC10PrincipalReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10PrincipalReceipt.sound returnReceipts", source)
        self.assertIn("`principalReceipts", source)
        self.assertIn("import NativeC10PriceReceipt", source)
        self.assertIn("NativeC10PriceReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10PriceReceipt.sound principalReceipts", source)
        self.assertIn("`priceReceipts", source)
        self.assertIn("import NativeC10HostReceipt", source)
        self.assertIn("NativeC10HostReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10HostReceipt.sound priceReceipts", source)
        self.assertIn("`hostReceipts", source)
        self.assertIn("import NativeC10ReceiptOutput", source)
        self.assertIn("NativeC10ReceiptOutput.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10ReceiptOutput.sound imageCoverage hostReceipts", source)
        self.assertIn("`receiptOutputs", source)
        self.assertIn("import NativeC10PrincipalOutput", source)
        self.assertIn("NativeC10PrincipalOutput.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10PrincipalOutput.sound imageCoverage guestJournal hostReceipts", source)
        self.assertIn("`principalOutputs", source)
        self.assertIn("import NativeC10PrincipalPosition", source)
        self.assertIn("NativeC10PrincipalPosition.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10PrincipalPosition.sound principalOutputs", source)
        self.assertIn("`principalPositions", source)
        self.assertIn("import NativeC10AccountOutput", source)
        self.assertIn("NativeC10AccountOutput.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10AccountOutput.sound principalPositions", source)
        self.assertIn("`accountOutputs", source)
        self.assertIn("import NativeC10AccountStream", source)
        self.assertIn("NativeC10AccountStream.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10AccountStream.sound accountOutputs", source)
        self.assertIn("`accountStreams", source)
        self.assertIn("import NativeC10ResponsePrivacy", source)
        self.assertIn("NativeC10ResponsePrivacy.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10ResponsePrivacy.sound imageCoverage accountStreams", source)
        self.assertIn("`responsePrivacy", source)
        self.assertIn("import NativeC10Sale", source)
        for kind in ("auction", "bridge", "pool", "hooks", "escrow", "farm", "intents", "sale", "referral"):
            name = "guarded" + kind.capitalize()
            self.assertIn(f"theorem {name} : CodeC10Guarded.scan compiled .{kind} = true := by decide +kernel", source)
            self.assertIn("`" + name, source)
        self.assertIn("CodeC10Guarded.Bundle compiled", source)
        self.assertIn("NativeC10Sale.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10Sale.sound imageCoverage guardedPrograms receiptOutputs", source)
        self.assertIn("`guardedPrograms, `saleReceipts", source)
        self.assertIn("import SoraSwap.CodeC10MoveChecks", source)
        for kind in ("cover", "seed", "margin", "operators", "options", "perps"):
            name = "special" + kind.capitalize()
            self.assertIn(f"theorem {name} : CodeC10Special.scan compiled .{kind} = true := by decide +kernel", source)
            self.assertIn("`" + name, source)
        self.assertIn("CodeC10Moves.Bundle compiled := ⟨guardedPrograms,specialPrograms⟩", source)
        self.assertIn("CodeC10MoveChecks.visible movePrograms", source)
        self.assertIn("`specialPrograms, `movePrograms, `moveExamples", source)
        self.assertIn("import NativeC10MoveReceipt", source)
        self.assertIn("import SoraSwap.CodeC10MoveOpeningChecks", source)
        self.assertIn("import SoraSwap.CodeC10MoveReleaseExamples", source)
        self.assertIn("NativeC10MoveReceipt.sound imageCoverage movePrograms receiptOutputs", source)
        self.assertIn("CodeC10MoveOpeningChecks.examples movePrograms", source)
        self.assertIn("CodeC10MoveRelease.disclosure movePrograms", source)
        self.assertIn("import NativeC10Reserve", source)
        self.assertIn("import SoraSwap.CodeC10MoveStatePrivacyChecks", source)
        self.assertIn("NativeC10Reserve.sound movePrograms moveReceipts", source)
        self.assertIn("CodeC10MoveStatePrivacy.disclosure movePrograms", source)
        self.assertIn("CodeC10MoveStatePrivacyChecks.examples movePrograms", source)
        self.assertIn("import NativeC10Hub", source)
        self.assertIn("NativeC10Hub.sound moveReceipts", source)
        self.assertIn("CodeC10HubChecks.accepted", source)
        self.assertIn("`moveStateExamples, `hubReceipts, `hubEconomics, `assetHistories", source)
        self.assertIn("`moveDisclosure, `reserveReceipts, `moveStatePrivacy, `moveStateExamples", source)
        self.assertIn("`moveExamples, `moveReceipts, `moveOpenings, `moveDisclosure", source)
        self.assertIn("NativeC10JournalReceipt.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10JournalReceipt.sound guestJournal guestReceipts", source)
        self.assertIn("`journalReceipts", source)
        self.assertIn("NativeC10Operations.Sound compiled registryCodes bundle", source)
        self.assertIn("NativeC10Operations.sound imageCoverage everyMessage", source)
        self.assertIn("`assetHistories", source)
        self.assertIn("import NativeC10WriterStream", source)
        self.assertIn("CodeC10WriterInventory.checked", source)
        self.assertIn("NativeC10Writer.sound moveReceipts", source)
        self.assertIn("NativeC10WriterStream.sound abiChecked", source)
        self.assertIn("NativeC10Funding.sound assetHistories", source)
        self.assertIn("`assetHistories, `writerInventory, `writerReceipts, `writerStreams, `fundedHistories, `writerHistories", source)
        self.assertIn("NativeC10WriterHistory.sound fundedHistories writerStreams", source)
        self.assertIn("`writerHistories, `dlmmWriters, `dlmmPayments", source)
        self.assertIn("NativeC10DlmmReceipt.sound writerHistories writerStreams", source)
        self.assertIn("List.range compiled.length", source)
        self.assertIn("PublicC100.message, PublicC101.message", source)
        self.assertIn("collectAxioms", source)
        for i in (0, 1):
            self.assertIn(f"import Published{i}", source)
            for obligation in ("extracted", "settings", "image"):
                self.assertIn(f"PublicC10{i}.{obligation}", source)

    def test_cover_routes(self):
        public = SimpleNamespace(kind="kotoage")
        name = "cover.policy_manager.fund_reserve"
        target = f"SoraSwap.AssetRoutes.«{name}»"
        nodes = {name: public, "a.b.z": public, "a.b.c": SimpleNamespace(kind="private")}
        routes = {name: target, "a.b.z": ".skip", "a.b.c": ".skip"}
        with patch.object(frames.access.asset_routes, "references", return_value=routes):
            text = frames.cover_routes(nodes, SimpleNamespace())
            self.assertIn("List.zipWith AssetPath.Rule.mk bundle", text)
            self.assertIn(f".skip,\n  {target}]", text)
            self.assertEqual(text.count(".skip"), 1)
            routes[name] = "SoraSwap.AssetRoutes.«a.b.z»"
            with self.assertRaisesRegex(ValueError, "invalid C10 route"):
                frames.cover_routes(nodes, SimpleNamespace())
            del routes[name]
            with self.assertRaisesRegex(ValueError, "inventory"):
                frames.cover_routes(nodes, SimpleNamespace())
            routes.clear()
            with self.assertRaisesRegex(ValueError, "empty C10"):
                frames.cover_routes({}, SimpleNamespace())

    def test_custody_theorem_guards(self):
        formal = Path(__file__).resolve().parents[1] / "formal"
        for module in ("C10PrincipalCustody", "C10PrincipalChain", "C10PrincipalPrivacy",
                       "C10PrincipalRollback",
                       "C10WriterCuts", "C10NativeScope", "C10VaultReserves", "C10VaultCustody",
                       "C10DlmmCustody", "C10FeeHistory", "C10BridgeRetirement", "C10BridgeControl", "C10BridgeComparison", "C10BridgeStorage", "C10KeyedState",
                       "C10GrantAddress", "C10GrantRecord", "C10GrantSeries",
                       "C10GrantWriter", "C10GrantLayout", "C10GrantReview",
                       "C10GrantPayment", "C10GrantDebit", "C10GrantOwner",
                       "C10GrantServer", "C10GrantPrivacy",
                       "C10LifeRegistration", "C10LifeReader",
                       "C10ExportPath", "C10ExportWriter", "C10ExportServer",
                       "C10ExportReader", "C10ExportWallet",
                       "C10EmissionReader", "C10EmissionOperations", "C10EmissionWallet", "C10ReceiptWallet",
                       "C10HubCustody", "C10CustodyExamples", "C10CustodyPrivacy",
                       "C10VaultDepositLeg", "C10VaultInFlight",
                       "C10FrameReceipts", "C10FramePayments",
                       "C10OwnerReceipts", "C10OwnerPayments", "C10OwnerCover",
                       "C10ScrubReceipts", "C10ScrubCover", "C10ScrubTransfer",
                       "C10ScrubReplayed", "C10ScrubWrites",
                       "C10TagReceipts", "C10TagCover",
                       "C10InputReceipts", "C10InputCover",
                       "C10NativeLegs", "C10NativeCushion", "C10DlmmLegs",
                       "C10DlmmFlow", "C10DlmmInFlight", "C10DlmmLegPrivacy",
                       "C10DlmmLegRelease", "C10DlmmLegExamples", "C10UserLegs",
                       "C10NumericReceipts", "C10NumericCover", "C10SeedReceipts",
                       "C10WalletRegistry", "C10WalletScreen", "C10WalletTotals",
                       "C10WalletHistory", "C10WalletBalance", "C10WalletExamples", "C10WalletAdmission",
                       "C10WalletSources", "C10WalletSlice", "C10WalletActivity",
                       "C10WalletPositions", "C10WalletDisclosure", "C10WalletIntervalsExample",
                       "C10WireRecords", "C10WireHistory", "C10WireOrder",
                       "C10WirePayments", "C10WirePrivacy", "C10WireTrace",
                       "C10WireTaira", "C10WireExamples", "C10WireCover",
                       "C10WireLocation", "C10WireEffects", "C10WireOperations",
                       "C10WireAdmission", "C10WireCertificate",
                       "C10EarlierSend", "C10EarlierValid", "C10AttemptGate",
                       "C10AttemptSigner", "C10AttemptOperation", "C10AttemptOutcome",
                       "C10AttemptSecurity", "C10AttemptExamples", "C10AttemptFixture",
                       "C10AttemptScreen", "C10AttemptNoPayment", "C10AttemptSend",
                       "C10SerialGate", "C10SerialChronology", "C10SerialRun",
                       "C10SerialRelease", "C10SerialTrace", "C10SerialOperation",
                       "C10SerialSecurity", "C10SerialRecovery", "C10SerialExamples",
                       "C10PrincipalPayment", "C10ProfileOutputs", "C10PrincipalRelease",
                       "C10PrincipalEvent", "C10ProfileEvent", "C10ProfilePair",
                       "C10SerialRetry", "C10SerialFragments", "C10SerialFixture", "C10PrincipalDenial", "C10ProfileFixture",
                       "C10CarrierAttempts", "C10CarrierGate", "C10CarrierSequence",
                       "C10CarrierOperation", "C10CarrierRejection", "C10CarrierRace",
                       "C10CarrierDisclosure", "C10CarrierExamples", "C10CarrierFixture",
                       "C10CarrierMarks", "C10CarrierArchive", "C10CarrierArchiveScreen",
                       "C10CarrierArchiveFixture"):
            with self.subTest(module=module):
                source = (formal / (module + ".lean")).read_text(encoding="utf-8")
                definitions, guard = source.split("run_elab do")
                namespace, = re.findall(r"^namespace (\S+)", definitions, re.M)
                names = re.findall(r"^theorem (\S+)", definitions, re.M)
                self.assertTrue(names)
                self.assertCountEqual(re.findall(r"`" + namespace + r"\.([\w.]+)", guard), names)
                self.assertIn("collectAxioms", guard)

    def test_recheck_after_lean(self):
        def change(source, iroha, *, after):
            with TemporaryDirectory() as output:
                after(Path(output), dict(os.environ))
            (self.root / self.owners[0] / "states.raw").write_bytes(b"changed")

        with (patch.object(frames.access, "check_signed_native", side_effect=change),
              patch.object(frames.access, "signed_native_projection", return_value="joint"),
              patch.object(frames, "cover_routes", return_value="table"),
              patch.object(frames.bounded_run, "run") as run,
              patch("builtins.print"),
              self.assertRaisesRegex(ValueError, "changed during")):
            frames.replay("image", self.owners, self.root, self.root, SimpleNamespace(origins=dict), {})
        self.assertEqual([Path(c.args[0][-1]).stem for c in run.call_args_list],
                         ["C10Authority", "C10GuestExamples", "C10ArgumentExamples", "C10ChildExamples",
                          "C10DeliveryExamples", "C10RollbackExamples", "C10ReturnContext", "C10ReturnExamples",
                          "C10PrincipalContext", "C10PrincipalExamples",
                          "C10PriceExamples",
                          "C10CoverContext", "C10CoverExamples", "C10CoverGas",
                          "C10CoverWire", "C10CoverBrowser", "C10CoverBody",
                          "C10CoverPermit", "C10CoverLaunch", "C10CoverHistory",
                          "C10CoverSignatures", "C10CoverBalances", "C10CoverTrace",
                          "C10CoverObservation", "C10CoverReceipt", "C10CoverJournal",
                          "C10CoverModel", "C10CoverFunding", "C10CoverSource", "C10CoverRoutes",
                          "C10CoverInventory", "C10CoverOperands", "C10CoverReads",
                          "C10CoverCapture", "C10CoverDisclosure", "C10CoverFresh",
                          "C10CoverReady", "C10CoverEffects", "C10CoverAutomatic",
                          "C10CoverResponse", "C10CoverCustody", "C10CoverOutput",
                          "C10CoverInspection", "C10CoverAccounts",
                          "Published0", "Published1", "C10Publication",
                          "C10PrincipalCustody", "C10PrincipalChain", "C10PrincipalPrivacy",
                          "C10PrincipalRollback", "C10CoverMove",
                          "C10CoverPoints", "C10CoverEdges", "C10CoverFrames", "C10CoverState",
                          "C10ReserveCredentials", "C10HubStateTree", "C10HubStateHistory", "C10HubCaller",
                          "C10WriterChecks", "C10WriterCredentials", "C10DlmmCredentials", "C10DlmmStorage", "C10DlmmBookExamples", "C10DlmmBooks",
                          "C10WriterChannels", "C10VaultHistory", "C10VaultRelease", "C10VaultExamples",
                          "C10WriterCuts", "C10NativeScope", "C10VaultReserves",
                          "C10VaultCustody", "C10DlmmCustody", "C10FeeHistory", "C10BridgeRetirement", "C10BridgeControl", "C10BridgeComparison", "C10BridgeStorage", "C10KeyedState",
                          "C10GrantAddress", "C10GrantRecord", "C10GrantSeries",
                          "C10GrantWriter", "C10GrantLayout", "C10GrantReview",
                          "C10GrantPayment", "C10GrantDebit", "C10GrantOwner",
                          "C10GrantServer", "C10GrantPrivacy",
                          "C10LifeRegistration", "C10LifeReader",
                          "C10ExportPath", "C10ExportWriter", "C10ExportServer",
                          "C10ExportReader", "C10ExportWallet",
                          "C10EmissionReader", "C10EmissionOperations", "C10EmissionWallet", "C10ReceiptWallet",
                          "C10HubCustody",
                          "C10CustodyExamples", "C10CustodyPrivacy",
                          "C10VaultDepositLeg", "C10VaultInFlight",
                          "C10FrameReceipts", "C10FramePayments",
                          "C10OwnerReceipts", "C10OwnerPayments", "C10OwnerCover",
                          "C10ScrubReceipts", "C10ScrubCover", "C10ScrubTransfer",
                          "C10ScrubReplayed", "C10ScrubWrites",
                          "C10TagReceipts", "C10TagCover",
                          "C10InputReceipts", "C10InputCover",
                          "C10NativeLegs", "C10NativeCushion", "C10DlmmLegs",
                          "C10DlmmFlow", "C10DlmmInFlight", "C10DlmmLegPrivacy",
                          "C10DlmmLegRelease", "C10DlmmLegExamples", "C10UserLegs",
                          "C10NumericReceipts", "C10NumericCover", "C10SeedReceipts",
                          "C10WalletRegistry", "C10WalletScreen", "C10WalletTotals",
                          "C10WalletHistory", "C10WalletBalance", "C10WalletExamples", "C10WalletAdmission",
                          "C10WalletSources", "C10WalletSlice", "C10WalletActivity",
                          "C10WalletPositions", "C10WalletDisclosure", "C10WalletIntervalsExample",
                          "C10WireRecords", "C10WireHistory", "C10WireOrder",
                          "C10WirePayments", "C10WirePrivacy", "C10WireTrace",
                          "C10WireTaira", "C10WireExamples", "C10WireCover",
                          "C10WireLocation", "C10WireEffects", "C10WireOperations",
                          "C10WireAdmission", "C10WireCertificate",
                          "C10EarlierSend", "C10EarlierValid", "C10AttemptGate",
                          "C10AttemptSigner", "C10AttemptOperation", "C10AttemptOutcome",
                          "C10AttemptSecurity", "C10AttemptExamples", "C10AttemptFixture",
                          "C10AttemptScreen", "C10AttemptNoPayment", "C10AttemptSend",
                          "C10SerialGate", "C10SerialChronology", "C10SerialRun",
                          "C10SerialRelease", "C10SerialTrace", "C10SerialOperation",
                          "C10SerialSecurity", "C10SerialRecovery", "C10SerialExamples",
                          "C10PrincipalPayment", "C10ProfileOutputs", "C10PrincipalRelease",
                          "C10PrincipalEvent", "C10ProfileEvent", "C10ProfilePair",
                          "C10SerialRetry", "C10SerialFragments", "C10SerialFixture", "C10PrincipalDenial", "C10ProfileFixture",
                          "C10CarrierAttempts", "C10CarrierGate", "C10CarrierSequence",
                          "C10CarrierOperation", "C10CarrierRejection", "C10CarrierRace",
                          "C10CarrierDisclosure", "C10CarrierExamples", "C10CarrierFixture",
                          "C10CarrierMarks", "C10CarrierArchive", "C10CarrierArchiveScreen",
                          "C10CarrierArchiveFixture"])
        self.assertFalse(any("limit" in c.kwargs for c in run.call_args_list))
