#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check an offline public contract observation against local artifacts in Lean."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import tomllib

import c10_header
import check_asset_access as access
from image_evidence import Capture, parse
from iroha_canonical_request_auth import canonical_network_id_bytes
from verify_contract_proofs import Images, ROOT, Snapshot


@dataclass(frozen=True)
class Observation:
    path: Path
    raw: bytes
    expected: bytes
    data: Capture

    @classmethod
    def read(cls, path: Path, images: Images, network: str) -> Observation:
        raw = path.read_bytes()
        return cls(path, raw, canonical_network_id_bytes(network), parse(raw, images, network))

    def verify_current(self) -> None:
        if self.raw != self.path.read_bytes():
            raise ValueError("image evidence changed during replay")

    def summary(self) -> str:
        return (f"Lean checked {len(self.data.instances)} offline instances and "
                f"{len(self.data.artifacts)} artifact replies. Observation provenance, "
                "freshness and execution remain external.")


def sequence(items) -> str:
    return "[\n  " + ",\n  ".join(items) + "]"


def headers(images: Images) -> list[str]:
    bodies = []
    for file in images.files.values():
        code = file["artifact_hex"]
        if len(code) < 104 or len(code) % 2 or not re.fullmatch(r"[0-9a-f]+", code):
            raise ValueError("incomplete or noncanonical artifact header")
        raw = bytes.fromhex(code)
        c10_header.parse(raw)
        if raw[6] != 0:
            raise ValueError("expected ordinary C10 production mode")
        # Lean supplies the 48-byte header and CNTR marker independently.
        bodies.append(json.dumps(code[104:]))
    return [
        "def imageBodies : List String := " + sequence(bodies),
        "theorem fileHeaders : SoraSwap.ImageHeader.Reviewed files :=",
        "  SoraSwap.ImageHeader.reviewed imageBodies rfl",
    ]


def capture(images: Images, obs: Observation) -> list[str]:
    # Only normalized fields from parse() reach Lean. Replies and files
    # are emitted from separate inputs even when the byte strings agree.
    rows = []
    for i in obs.data.instances:
        slots = ", ".join(f'("{key}", "{target}")' for key, target in i.imports)
        rows.append(f'⟨⟨"{i.address}", "{i.contract}", {i.space}, '
                    f'⟨"{i.code_hash}", "{i.abi_hash}"⟩⟩, [{slots}]⟩')
    # Unary labels reduce by length inside the kernel, without a decimal parser.
    labels = {f["artifact_hex"]: "x" * index for index, f in enumerate(images.files.values())}
    indexed = Images({key: dict(path=f["path"], artifact_hex=labels[f["artifact_hex"]])
                      for key, f in images.files.items()}, images.dependencies)
    replies, indices = [], []
    for r in obs.data.artifacts:
        prefix = f'⟨{list(r.network)}, {r.space}, "{r.code_hash}", '
        replies.append(prefix + Images.lean_hex(r.code.hex()) + "⟩")
        indices.append(prefix + json.dumps(labels[r.code.hex()]) + "⟩")
    return [
        "def observation : SoraSwap.ImageData.Capture :=",
        f"  ⟨{list(obs.data.network)}, {sequence(rows)}, {sequence(replies)}⟩",
        f"theorem networkChecked : observation.network = {list(obs.expected)} := rfl",
        indexed.file_declaration().replace("def files ", "def shortFiles "),
        "def shortCapture : SoraSwap.ImageData.Capture :=",
        f"  ⟨observation.network, observation.bindings, {sequence(indices)}⟩",
        "def lookupImage (label : String) : String :=",
        '  ((files.map SoraSwap.ComparedImages.Image.hex)[label.length]?).getD ""',
        "theorem referenceChecked : SoraSwap.ImageData.Verified catalog shortFiles shortCapture :=",
        "  SoraSwap.ImageData.verify_iff.mp (by decide +kernel)",
        "theorem captureChecked : SoraSwap.ImageHeader.Verified catalog files observation :=",
        "  SoraSwap.ImageHeader.verify (SoraSwap.ImageExpansion.verified lookupImage referenceChecked rfl rfl)",
        "    fileHeaders (by decide +kernel)",
    ]


def preflight(images: Images, obs: Observation) -> str:
    """No comparison reports or method coverage are assumed for this check."""
    return "\n".join([
        "import Lean", "import SoraSwap.ImageHeader", "import SoraSwap.ImageExpansion",
        "set_option maxRecDepth 8192", "set_option maxHeartbeats 4000000",
        images.plan(), images.file_declaration(),
        "theorem wellFormed : SoraSwap.ImageCatalog.check catalog = true := by decide +kernel",
        "theorem paths : files.map SoraSwap.ComparedImages.Image.path =",
        "    catalog.map SoraSwap.ImageCatalog.Spec.path := rfl",
        *headers(images), *capture(images, obs),
        access.theorem_audit(("wellFormed", "paths", "fileHeaders", "networkChecked", "referenceChecked", "captureChecked")),
    ])


def public_ports(nodes: dict[str, access.Function], compared: list[str]) -> str:
    # Retain multiplicity. Sort the qualified names in the same order as
    # the separately extracted plans. Split only at the method separator.
    if sorted(compared) != sorted(name for name, f in nodes.items() if f.kind != "private"):
        raise ValueError("compared public methods differ from the source graph")
    ports = []
    for name in sorted(compared):
        if not re.fullmatch(r"[a-z0-9_]+\.[a-z0-9_]+\.[a-zA-Z0-9_]+", name):
            raise ValueError("invalid public method identifier")
        owner, method = name.rsplit(".", 1)
        ports.append(f'⟨"{owner}", "{method}"⟩')
    return "def ports : List SoraSwap.ImageImports.Port := " + sequence(ports)


def projection(images: Images, subjects: dict[str, dict], snapshot: Snapshot,
               nodes: dict[str, access.Function], compared: list[str],
               obs: Observation | None = None, *, native: bool = False) -> str:
    image_import, declarations = images.projection(subjects).split("\n", 1)
    lines = [
        "import Lean", image_import, "import SoraSwap.ImageHeader", "import SoraSwap.ImageExpansion",
        "import SoraSwap.ImageProtection", "import SoraSwap.ImagePrivate",
    ]
    if native:
        # One environment and one copy of the declarations used by both
        # proofs. This includes the source-table checks and the native audit.
        lines.append("import NativeBranchOrigin")
        lines.append(access.signed_native_projection(nodes, snapshot.origins(), snapshot))
    else:
        access.asset_abi.check(snapshot, nodes)
        access.asset_bindings.check(snapshot, nodes)
        access.asset_maps.check(snapshot, nodes)
        access.amount_maps.check(snapshot, nodes)
        routes = access.asset_routes.references(snapshot, nodes)
        lines += [
            "import SoraSwap.AssetRoutes", "import SoraSwap.AssetPathLive", "import SoraSwap.PathPayments",
            "import SoraSwap.PathOutcomes", "import SoraSwap.SiteRecovery", "import SoraSwap.AssetSignatures", "import SoraSwap.AssetBindings",
            "import SoraSwap.AmountBindingCoverage", "import SoraSwap.AssetRuleIdentity",
            *access.bundle_declarations(nodes, snapshot.origins(), routes=routes),
            *access.abi_declarations(), *access.binding_declarations(),
        ]
    lines += [
        "set_option maxRecDepth 8192",
        declarations, *headers(images), public_ports(nodes, compared),
        "theorem validPrediction : SoraSwap.SourceValidity.Checked bundle routes SoraSwap.AssetBindings.all :=",
        "  SoraSwap.SourceValidity.verified abiChecked bindingsChecked routesChecked uniqueRules allPaths",
        "theorem countedPredictions : SoraSwap.PathPayments.Checked bundle routes SoraSwap.AssetBindings.all :=",
        "  SoraSwap.PathPayments.verified countedPaths validPrediction",
        "theorem checkedGraph : SoraSwap.ImageFrames.Graph catalog SoraSwap.AssetBindings.all :=",
        "  SoraSwap.ImageFrames.check_iff.mp (by decide +kernel)",
        "theorem publicMethods : SoraSwap.ImageMethods.Checked catalog files compared ports bundle :=",
        "  SoraSwap.ImageMethods.verified namedImages checked (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem pinnedPrediction : SoraSwap.ImagePrediction.Checked catalog files compared",
        "    bundle routes SoraSwap.AssetBindings.all :=",
        "  SoraSwap.ImagePrediction.verified namedImages checkedGraph validPrediction",
        "theorem imageJournal : SoraSwap.ImageJournal.Checked catalog files compared ports",
        "    bundle routes SoraSwap.AssetBindings.all :=",
        "  SoraSwap.ImageJournal.verified namedImages publicMethods pinnedPrediction",
        "theorem privateJournal : SoraSwap.ImagePrivate.Checked catalog files compared ports",
        "    bundle routes SoraSwap.AssetBindings.all :=",
        "  SoraSwap.ImagePrivate.verified namedImages pinnedPrediction",
        "theorem protectedJournal : SoraSwap.ImageProtection.Checked catalog files compared ports",
        "    bundle routes SoraSwap.AssetBindings.all :=",
        "  SoraSwap.ImageProtection.verified",
        "    (SoraSwap.SourceCertificate.verified abiChecked bindingsChecked calculationsChecked)",
        "    imageJournal",
    ]
    audit = ("allImages", "namedImages", "fileHeaders", "validPrediction", "countedPaths", "batchOutcomes",
             "siteCensus", "siteRecovery", "countedPredictions", "checkedGraph",
             "publicMethods", "pinnedPrediction", "imageJournal", "privateJournal", "protectedJournal")
    if native:
        lines += [
            "theorem nativeImages : ∀ x, SoraSwap.ImageEvidence.check catalog files x = true →",
            "    SoraSwap.NativeImageReplay.At catalog files compared ports",
            "      bundle routes SoraSwap.AssetBindings.all x :=",
            "  fun x accepted => nativeImageReplay (protectedJournal x accepted)",
            "theorem branchImages : ∀ x, SoraSwap.ImageEvidence.check catalog files x = true →",
            "    SoraSwap.NativeBranchOrigin.At catalog files compared ports",
            "      bundle routes SoraSwap.AssetBindings.all x :=",
            "  fun x accepted => SoraSwap.NativeBranchOrigin.verified nativeBranchReplay (nativeImages x accepted)",
            "theorem signedImages : ∀ x, SoraSwap.ImageEvidence.check catalog files x = true →",
            "    SoraSwap.NativeImageRelease.At catalog files compared ports",
            "      bundle routes SoraSwap.AssetBindings.all x :=",
            "  fun x accepted => SoraSwap.NativeImageRelease.verified namedImages",
            "    (SoraSwap.ImageEvidence.check_iff.mp accepted) (nativeImages x accepted) nativeWalletStatement",
            "theorem stateImages : ∀ x, SoraSwap.ImageEvidence.check catalog files x = true →",
            "    SoraSwap.NativeImageState.At catalog files compared ports",
            "      bundle routes SoraSwap.AssetBindings.all x :=",
            "  fun x accepted => SoraSwap.NativeImageState.verified",
            "    (SoraSwap.ImageEvidence.check_iff.mp accepted) nativeStateCatalog (signedImages x accepted)",
            "theorem auditedImages : SoraSwap.NativeImageState.Checked catalog files compared ports",
            "    bundle routes SoraSwap.AssetBindings.all :=",
            "  SoraSwap.NativeImageState.checked stateImages",
            "theorem walletImages : SoraSwap.NativeImageWallet.Checked catalog files compared ports",
            "    bundle routes SoraSwap.AssetBindings.all :=",
            "  SoraSwap.NativeImageWallet.verified auditedImages",
            "theorem controlledImages : SoraSwap.NativeControlAudit.Checked catalog files compared ports",
            "    bundle routes SoraSwap.AssetBindings.all :=",
            "  SoraSwap.NativeControlAudit.verified auditedImages walletImages",
            "theorem readerImages : SoraSwap.NativeStatementReader.Checked catalog files compared ports",
            "    bundle routes SoraSwap.AssetBindings.all :=",
            "  SoraSwap.NativeStatementReader.verified controlledImages",
            "theorem paymentRows : SoraSwap.NativePathPayment.Checked catalog files compared ports",
            "    bundle routes SoraSwap.AssetBindings.all :=",
            "  SoraSwap.NativePathPayment.verified countedPaths siteRecovery readerImages",
            "theorem idleReader : SoraSwap.NativeStatementIdle.Example catalog files compared ports",
            "    bundle routes SoraSwap.AssetBindings.all :=",
            "  SoraSwap.NativeStatementIdle.verified readerImages",
            "theorem retryReader : SoraSwap.NativeStatementRecovery.Checked catalog files compared ports",
            "    bundle routes SoraSwap.AssetBindings.all :=",
            "  SoraSwap.NativeStatementRecovery.verified readerImages",
            "theorem retryIdle : SoraSwap.NativeStatementRecovery.Example catalog files",
            "    bundle routes SoraSwap.AssetBindings.all :=",
            "  SoraSwap.NativeStatementRecovery.exampleChecked",
        ]
        audit += ("nativeImages", "branchImages", "signedImages", "stateImages", "auditedImages", "walletImages",
                  "controlledImages", "readerImages", "paymentRows", "idleReader", "retryReader", "retryIdle")
    if obs is not None:
        lines += [
            *capture(images, obs),
            "theorem observedJournal : SoraSwap.ImageProtection.At catalog files compared ports",
            "    bundle routes SoraSwap.AssetBindings.all (SoraSwap.ImageData.snapshot observation) :=",
            "  SoraSwap.ImageProtection.observed protectedJournal captureChecked.evidence",
        ]
        audit += ("networkChecked", "referenceChecked", "captureChecked", "observedJournal")
        if native:
            lines += [
                "theorem observedNative : SoraSwap.NativeImageReplay.At catalog files compared ports",
                "    bundle routes SoraSwap.AssetBindings.all (SoraSwap.ImageData.snapshot observation) :=",
                "  nativeImageReplay observedJournal",
                "theorem observedBranches : SoraSwap.NativeBranchOrigin.At catalog files compared ports",
                "    bundle routes SoraSwap.AssetBindings.all (SoraSwap.ImageData.snapshot observation) :=",
                "  SoraSwap.NativeBranchOrigin.verified nativeBranchReplay observedNative",
                "theorem observedSigned : SoraSwap.NativeImageRelease.At catalog files compared ports",
                "    bundle routes SoraSwap.AssetBindings.all (SoraSwap.ImageData.snapshot observation) :=",
                "  signedImages _ (SoraSwap.ImageEvidence.check_iff.mpr captureChecked.evidence.accepted)",
                "theorem observedState : SoraSwap.NativeImageState.At catalog files compared ports",
                "    bundle routes SoraSwap.AssetBindings.all (SoraSwap.ImageData.snapshot observation) :=",
                "  stateImages _ (SoraSwap.ImageEvidence.check_iff.mpr captureChecked.evidence.accepted)",
            ]
            audit += ("observedNative", "observedBranches", "observedSigned", "observedState")
    return "\n".join([*lines, access.theorem_audit(audit)])


def verify_images(images: Images, subjects: dict[str, dict], snapshot: Snapshot,
                  nodes: dict[str, access.Function], compared: list[str],
                  obs: Observation | None, checker: Path) -> None:
    access.check_signed_native(
        projection(images, subjects, snapshot, nodes, compared, obs, native=True), checker)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("--network-id", required=True, help="independently expected network")
    args = parser.parse_args()
    snapshot = Snapshot.read(ROOT)
    contracts = tomllib.loads(snapshot.manifest.decode())["contracts"]
    images = Images.read(contracts, ROOT)
    observation = Observation.read(args.capture, images, args.network_id)
    access.check_bundle(preflight(images, observation), ROOT / "formal")
    snapshot.verify_current(ROOT)
    if images != Images.read(contracts, ROOT):
        raise ValueError("local artifacts changed during replay")
    observation.verify_current()
    print(observation.summary())


if __name__ == "__main__":
    main()
