# SPDX-License-Identifier: Apache-2.0
"""Replay public C10 signature vectors in the same Lean environment as the handler proofs."""
from __future__ import annotations

from pathlib import Path
import re

import bounded_run
import check_asset_access as access
from verify_contract_proofs import ROOT, Snapshot

FIELDS = (
    "seiyaku_name", "code_hash", "abi_hash", "compiler_fingerprint", "features_bitmap",
    "access_set_hints", "permissions", "events", "entrypoints", "states", "error_types",
    "enum_types", "error_messages", "kotoba",
)
LIMIT = 16 * 1024 * 1024  # Fixture ceiling shared with c10_publication_vectors.rs.
Vector = tuple[bytes, tuple[bytes, ...]]


def read(root: Path, owners: tuple[str, ...]) -> tuple[Vector, ...]:
    if not owners or len(owners) != len(set(owners)) or not all(
            re.fullmatch(r"[a-z0-9_]+\.[a-z0-9_]+", name) for name in owners):
        raise ValueError("invalid C10 publication inventory")
    expected = {item for name in owners for item in (name, name + ".norito")}
    if {p.name for p in root.iterdir()} != expected:
        raise ValueError("publication vector inventory differs from compiled images")

    def load(path: Path) -> bytes:
        if path.is_symlink() or not path.is_file() or not 0 < path.stat().st_size <= LIMIT:
            raise ValueError(f"expected a bounded publication vector at {path}")
        return path.read_bytes()

    result = []
    for name in owners:
        fields = root / name
        if fields.is_symlink() or {p.name for p in fields.iterdir()} != {f + ".raw" for f in FIELDS}:
            raise ValueError(f"{name}: wrong C10 signing fields")
        message = load(root / (name + ".norito"))
        values = tuple(load(fields / (f + ".raw")) for f in FIELDS)
        if sum(map(len, values)) >= len(message):
            raise ValueError(f"{name}: signing fields cannot fit in frame")
        result.append((message, values))
    return tuple(result)


def octets(data: bytes) -> str:
    # The generated text contains only lengths and numerals from the vector.
    # Short chunks keep the kernel's cost of shifting long integers bounded.
    parts = []
    for i in range(0, len(data), 128):
        chunk = data[i:i+128]
        parts.append(f"  CodeC10Header.octets {len(chunk)} 0x{chunk[::-1].hex()}")
    return "List.flatten [\n" + ",\n".join(parts) + "]"


def module(index: int, vector: Vector) -> str:
    raw, values = vector
    fields = "".join(f"def field{i} : List UInt8 := {octets(val)}\n" for i, val in enumerate(values))
    slots = ",".join(f"field{i}" for i in range(len(values)))
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
import C10Authority
import NativeC10Projection
open SoraSwap
set_option maxHeartbeats 100000000
set_option maxRecDepth 393216
namespace PublicC10{index}
{fields}
def packet : NativeC10Envelope.Slots := ⟨{slots}⟩
def message : List UInt8 := {octets(raw)}
theorem basis : (NativeC10Compact.Fits (NativeC10Envelope.slots packet) ∧
    NativeC10Compact.sizeOK (NativeC10Compact.fields (NativeC10Envelope.slots packet)) ∧
    message.length = {len(raw)}) := by decide +kernel
theorem bytes : NativeC10Envelope.frame packet = message := by decide +kernel
theorem extracted : NativeC10Envelope.parse {len(raw)} message = some packet :=
  NativeC10Envelope.exact.mpr ⟨Nat.le_of_eq basis.2.2,basis.2.1,basis.1,bytes.symm⟩
theorem settings : (selectorTables[{index}]?.any fun tab =>
    registryCodes[{index}]?.any fun code =>
      decide (NativeC10Descriptors.projection packet = some (NativeC10Manifest.expected ⟨9,code⟩ tab))) = true := by
  decide +kernel
theorem image : (compiled[{index}]?.any fun file =>
    registryCodes[{index}]?.any fun code =>
      decide (NativeC10Projection.project file code = some packet)) = true := by
  decide +kernel
#print axioms extracted
#print axioms settings
#print axioms image
end PublicC10{index}
"""


def bundle(count: int) -> str:
    if count < 1:
        raise ValueError("no C10 publication vectors")
    cases = [
        f"  · exact ⟨PublicC10{i}.message,rfl,NativeC10Fixture.checked registryCheck PublicC10{i}.extracted "
        f"PublicC10{i}.settings PublicC10{i}.image⟩" for i in range(count)
    ]
    indices = list(range(count))
    helpers = ("auction", "bridge", "pool", "hooks", "escrow", "farm", "intents", "sale", "referral")
    guards = tuple("guarded" + kind.capitalize() for kind in helpers)
    specialized = ("cover", "seed", "margin", "operators", "options", "perps")
    moves = tuple("special" + kind.capitalize() for kind in specialized)
    return "\n".join([
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "import NativeC10Operations",
        "import NativeC10ByteReceipt",
        "import NativeC10GuestReceipt",
        "import NativeC10JournalReceipt",
        "import NativeC10ArgumentReceipt",
        "import NativeC10ChildReceipt",
        "import NativeC10DeliveryReceipt",
        "import NativeC10RollbackReceipt",
        "import NativeC10ReturnReceipt",
        "import NativeC10PrincipalReceipt",
        "import NativeC10PriceReceipt",
        "import NativeC10HostReceipt",
        "import NativeC10ReceiptOutput",
        "import NativeC10PrincipalOutput",
        "import NativeC10PrincipalPosition",
        "import NativeC10AccountOutput",
        "import NativeC10AccountStream",
        "import NativeC10ResponsePrivacy",
        "import NativeC10Sale",
        "import SoraSwap.CodeC10MoveChecks",
        "import NativeC10MoveReceipt",
        "import SoraSwap.CodeC10MoveOpeningChecks",
        "import SoraSwap.CodeC10MoveReleaseExamples",
        "import NativeC10Reserve",
        "import SoraSwap.CodeC10MoveStatePrivacyChecks",
        "import NativeC10Hub",
        "import SoraSwap.CodeC10HubChecks",
        "import SoraSwap.CodeC10HubReturnChecks",
        "import SoraSwap.CodeC10HubCellChecks",
        "import SoraSwap.CodeC10HubPrivacyChecks",
        "import NativeC10Funding",
        "import NativeC10WriterStream",
        "import NativeC10WriterHistory",
        "import SoraSwap.FundingChecks",
        "import NativeC10DlmmReceipt",
        "import SoraSwap.DlmmVerifyExamples",
        *(f"import Published{i}" for i in indices),
        "open SoraSwap",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 4000000",
        "def signingBytes : List SigningFiles.Bytes := [",
        ", ".join(f"PublicC10{i}.message" for i in indices) + "]",
        "theorem everyMessage : NativeC10Archive.Verified compiled registryCodes",
        "    selectorTables signingBytes := by",
        "  refine ⟨registryCheck,by decide +kernel,?_⟩",
        "  intro i inside",
        f"  have cases : i ∈ {indices} := by",
        f"    rw [show {indices} = List.range compiled.length by decide +kernel]",
        "    exact List.mem_range.mpr inside",
        "  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases",
        "  rcases cases with " + "|".join(["rfl"] * count),
        *cases,
        "theorem publishedImages : CodeC10Coverage.Verified compiled bundle targetCalls ∧",
        "    CodeC10Registry.Verified compiled registryCodes ∧",
        "    CodeC10Selectors.Verified compiled bundle selectors ∧",
        "    NativeC10Archive.Verified compiled registryCodes selectorTables signingBytes :=",
        "  ⟨imageCoverage,registryCheck,selectorCheck,everyMessage⟩",
        "theorem paymentReceipts : NativeC10Package.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10Package.sound imageCoverage everyMessage selectorCheck",
        "theorem byteReceipts : NativeC10ByteReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10ByteReceipt.sound byteControl paymentReceipts",
        "theorem guestReceipts : NativeC10GuestReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10GuestReceipt.sound guestAssets byteReceipts",
        "theorem journalReceipts : NativeC10JournalReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10JournalReceipt.sound guestJournal guestReceipts",
        "theorem argumentReceipts : NativeC10ArgumentReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10ArgumentReceipt.sound writerArguments linkedChain journalReceipts",
        "theorem childReceipts : NativeC10ChildReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10ChildReceipt.sound childSchemas linkedChain argumentReceipts",
        "theorem deliveryReceipts : NativeC10DeliveryReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10DeliveryReceipt.sound deliverySchemas linkedChain childReceipts",
        "theorem rollbackReceipts : NativeC10RollbackReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10RollbackReceipt.sound outcomeCatalog byteControl deliveryReceipts",
        "theorem returnReceipts : NativeC10ReturnReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10ReturnReceipt.sound rollbackReceipts",
        "theorem principalReceipts : NativeC10PrincipalReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10PrincipalReceipt.sound returnReceipts",
        "theorem priceReceipts : NativeC10PriceReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10PriceReceipt.sound principalReceipts",
        "theorem hostReceipts : NativeC10HostReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10HostReceipt.sound priceReceipts",
        "theorem receiptOutputs : NativeC10ReceiptOutput.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10ReceiptOutput.sound imageCoverage hostReceipts",
        "theorem principalOutputs : NativeC10PrincipalOutput.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10PrincipalOutput.sound imageCoverage guestJournal hostReceipts",
        "theorem principalPositions : NativeC10PrincipalPosition.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10PrincipalPosition.sound principalOutputs",
        "theorem accountOutputs : NativeC10AccountOutput.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10AccountOutput.sound principalPositions",
        "theorem accountStreams : NativeC10AccountStream.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10AccountStream.sound accountOutputs",
        "theorem responsePrivacy : NativeC10ResponsePrivacy.Sound compiled registryCodes bundle",
        "    targetCalls selectors :=",
        "  NativeC10ResponsePrivacy.sound imageCoverage accountStreams",
        "section",
        "set_option maxHeartbeats 40000000",
        *(f"theorem {name} : CodeC10Guarded.scan compiled .{kind} = true := by decide +kernel"
          for name, kind in zip(guards, helpers, strict=True)),
        "theorem guardedPrograms : CodeC10Guarded.Bundle compiled := by",
        "  apply CodeC10Guarded.bundled",
        "  simp only [CodeC10Guarded.kinds,List.all_cons,List.all_nil,",
        "    " + ",".join(guards[:5]) + ",",
        "    " + ",".join(guards[5:]) + "]",
        "  rfl",
        "end",
        "theorem saleReceipts : NativeC10Sale.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10Sale.sound imageCoverage guardedPrograms receiptOutputs",
        "section",
        "set_option maxHeartbeats 40000000",
        *(f"theorem {name} : CodeC10Special.scan compiled .{kind} = true := by decide +kernel"
          for name, kind in zip(moves, specialized, strict=True)),
        "theorem specialPrograms : CodeC10Special.Bundle compiled := by",
        "  apply CodeC10Special.bundled",
        "  simp only [CodeC10Special.kinds,List.all_cons,List.all_nil,",
        "    " + ",".join(moves) + "]",
        "  rfl",
        "end",
        "theorem movePrograms : CodeC10Moves.Bundle compiled := ⟨guardedPrograms,specialPrograms⟩",
        "theorem moveExamples : CodeC10MoveChecks.Paid compiled ∧ CodeC10MoveChecks.Refused compiled ∧",
        "    CodeC10MoveChecks.Errors compiled :=",
        "  ⟨CodeC10MoveChecks.complete movePrograms,CodeC10MoveChecks.denied movePrograms,",
        "   CodeC10MoveChecks.visible movePrograms⟩",
        "theorem moveReceipts : NativeC10MoveReceipt.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10MoveReceipt.sound imageCoverage movePrograms receiptOutputs",
        "theorem moveOpenings : CodeC10MoveOpeningChecks.Examples compiled :=",
        "  CodeC10MoveOpeningChecks.examples movePrograms",
        "theorem moveDisclosure : CodeC10MoveRelease.Disclosure compiled :=",
        "  CodeC10MoveRelease.disclosure movePrograms",
        "theorem reserveReceipts : NativeC10Reserve.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10Reserve.sound movePrograms moveReceipts",
        "theorem moveStatePrivacy : CodeC10MoveStatePrivacy.Disclosure compiled :=",
        "  CodeC10MoveStatePrivacy.disclosure movePrograms",
        "theorem moveStateExamples : CodeC10MoveStatePrivacyChecks.Examples compiled :=",
        "  CodeC10MoveStatePrivacyChecks.examples movePrograms",
        "theorem hubReceipts : NativeC10Hub.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10Hub.sound moveReceipts",
        "theorem hubEconomics : CodeC10HubChecks.issue.isSome ∧ CodeC10HubChecks.redeem.isSome ∧",
        "    CodeC10HubChecks.collect.isSome :=",
        "  CodeC10HubChecks.accepted",
        "theorem assetHistories : NativeC10Operations.Sound compiled registryCodes bundle",
        "    targetCalls signingBytes :=",
        "  NativeC10Operations.sound imageCoverage everyMessage",
        "theorem writerInventory : CodeC10WriterInventory.check = true := CodeC10WriterInventory.checked",
        "theorem writerReceipts : NativeC10Writer.Sound compiled registryCodes bundle",
        "    targetCalls selectors signingBytes :=",
        "  NativeC10Writer.sound moveReceipts",
        "theorem writerStreams : NativeC10WriterStream.Sound := NativeC10WriterStream.sound abiChecked",
        "theorem fundedHistories : NativeC10Funding.Sound compiled registryCodes bundle",
        "    targetCalls signingBytes :=",
        "  NativeC10Funding.sound assetHistories",
        "theorem writerHistories : NativeC10WriterHistory.Sound compiled registryCodes bundle",
        "    targetCalls signingBytes :=",
        "  NativeC10WriterHistory.sound fundedHistories writerStreams",
        "theorem dlmmWriters : SoraSwap.DlmmRules.names.length = 11 :=",
        "  SoraSwap.DlmmRules.writers.2.1",
        "theorem dlmmPayments : NativeC10DlmmReceipt.Sound compiled registryCodes bundle",
        "    targetCalls signingBytes :=",
        "  NativeC10DlmmReceipt.sound writerHistories writerStreams",
        access.theorem_audit(("everyMessage", "publishedImages", "paymentReceipts", "byteReceipts",
                              "guestReceipts", "journalReceipts", "argumentReceipts",
                              "childReceipts", "deliveryReceipts", "rollbackReceipts", "returnReceipts",
                              "principalReceipts",
                              "priceReceipts", "hostReceipts", "receiptOutputs",
                              "principalOutputs", "principalPositions", "accountOutputs",
                              "accountStreams", "responsePrivacy", *guards,
                              "guardedPrograms", "saleReceipts", *moves, "specialPrograms",
                              "movePrograms", "moveExamples", "moveReceipts", "moveOpenings",
                              "moveDisclosure", "reserveReceipts", "moveStatePrivacy",
                              "moveStateExamples", "hubReceipts", "hubEconomics",
                              "assetHistories", "writerInventory", "writerReceipts",
                              "writerStreams", "fundedHistories", "writerHistories",
                              "dlmmWriters", "dlmmPayments")),
        "",
    ])


def cover_routes(nodes: dict[str, access.Function], snapshot: Snapshot) -> str:
    """Attach the reviewed source routes to C10Authority's sorted public bundle."""
    routes = access.asset_routes.references(snapshot, nodes)
    if routes.keys() != nodes.keys():
        raise ValueError("C10 route inventory differs from the access graph")
    bodies = []
    for name, node in sorted(nodes.items()):
        if node.kind == "private":
            continue
        if (not re.fullmatch(r"\w+\.\w+\.\w+", name)
                or routes[name] not in (".skip", f"SoraSwap.AssetRoutes.«{name}»")):
            raise ValueError(f"invalid C10 route reference for {name}")
        bodies.append(routes[name])
    if not bodies:
        raise ValueError("empty C10 public route inventory")
    return ("import C10CoverModel\n\nnamespace CoverPayment\nopen SoraSwap\n"
            "def table : List AssetPath.Rule := List.zipWith AssetPath.Rule.mk bundle [\n  "
            + ",\n  ".join(bodies) + "]\nend CoverPayment\n")


def replay(authority: str, owners: tuple[str, ...], frames: Path, iroha: Path,
           snapshot: Snapshot, nodes: dict[str, access.Function]) -> None:
    vectors = read(frames, owners)

    def build(output: Path, env: dict[str, str]) -> None:
        def compile_unit(name: str, source: str) -> None:
            path = output / f"{name}.lean"
            path.write_text(source)
            # Bound a search that starts from a stale address. See check_signed_native.
            bounded_run.run(
                ["lake", "env", "lean", "-s262144", "-DwarningAsError=true",
                 f"--root={output}", "-o", str(output / f"{name}.olean"), str(path)],
                cwd=ROOT / "formal", env=dict(env, LEAN_NUM_THREADS="1"),
            )

        # The aggregate certificate includes every image, including any without
        # incoming calls. Reuse its .olean in separate processes for peak memory.
        compile_unit("C10Authority", authority)
        compile_unit("C10GuestExamples", (ROOT / "formal/C10GuestExamples.lean").read_text())
        compile_unit("C10ArgumentExamples", (ROOT / "formal/C10ArgumentExamples.lean").read_text())
        compile_unit("C10ChildExamples", (ROOT / "formal/C10ChildExamples.lean").read_text())
        compile_unit("C10DeliveryExamples", (ROOT / "formal/C10DeliveryExamples.lean").read_text())
        compile_unit("C10RollbackExamples", (ROOT / "formal/C10RollbackExamples.lean").read_text())
        compile_unit("C10ReturnContext", (ROOT / "formal/C10ReturnContext.lean").read_text())
        compile_unit("C10ReturnExamples", (ROOT / "formal/C10ReturnExamples.lean").read_text())
        compile_unit("C10PrincipalContext", (ROOT / "formal/C10PrincipalContext.lean").read_text())
        compile_unit("C10PrincipalExamples", (ROOT / "formal/C10PrincipalExamples.lean").read_text())
        compile_unit("C10PriceExamples", (ROOT / "formal/C10PriceExamples.lean").read_text())
        for unit in (
            "C10CoverContext", "C10CoverExamples", "C10CoverGas", "C10CoverWire",
            "C10CoverBrowser", "C10CoverBody", "C10CoverPermit", "C10CoverLaunch",
            "C10CoverHistory", "C10CoverSignatures", "C10CoverBalances", "C10CoverTrace",
            "C10CoverObservation", "C10CoverReceipt", "C10CoverJournal", "C10CoverModel",
            "C10CoverFunding", "C10CoverSource",
        ):
            compile_unit(unit, (ROOT / "formal" / f"{unit}.lean").read_text())
        compile_unit("C10CoverRoutes", cover_routes(nodes, snapshot))
        for unit in (
            "C10CoverInventory", "C10CoverOperands", "C10CoverReads",
            "C10CoverCapture", "C10CoverDisclosure", "C10CoverFresh",
            "C10CoverReady", "C10CoverEffects", "C10CoverAutomatic",
            "C10CoverResponse", "C10CoverCustody", "C10CoverOutput",
            "C10CoverInspection", "C10CoverAccounts",
        ):
            compile_unit(unit, (ROOT / "formal" / f"{unit}.lean").read_text())
        for index, vector in enumerate(vectors):
            print(f"Checking C10 signing bytes for {owners[index]}", flush=True)
            compile_unit(f"Published{index}", module(index, vector))
        compile_unit("C10Publication", bundle(len(vectors)))
        for unit in (
            "C10PrincipalCustody", "C10PrincipalChain", "C10PrincipalPrivacy",
            "C10PrincipalRollback",
            "C10CoverMove", "C10CoverPoints", "C10CoverEdges",
            "C10CoverFrames", "C10CoverState", "C10ReserveCredentials",
            "C10HubStateTree", "C10HubStateHistory", "C10HubCaller",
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
            "C10CarrierArchiveFixture",
        ):
            compile_unit(unit, (ROOT / "formal" / f"{unit}.lean").read_text())

    access.check_signed_native(
        access.signed_native_projection(nodes, snapshot.origins(), snapshot), iroha, after=build)
    if vectors != read(frames, owners):
        raise ValueError("C10 publication vectors changed during replay")
    print(f"Lean checked {len(vectors)} C10 signing frames against their compiler images")
