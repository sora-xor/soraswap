"""Check principal write permissions and transitive imports at every public root."""
from __future__ import annotations

import argparse
from collections.abc import Callable
from dataclasses import dataclass
import json
import os
import re
import subprocess
import tempfile
import tomllib
from pathlib import Path

import asset_abi
import asset_bindings
import asset_maps
import amount_maps
import asset_routes
import bounded_run
from proof_clauses import Postconditions, annotations
from verify_contract_proofs import (
    DELEGATIONS, MANIFEST, ROOT, WRITES, Snapshot, contract_set, load_project, permission_tokens,
)

ROLES = {"Admin": "admin", "AssetOps": "assetOps", "Entry": "entry", "Oracle": "oracle",
         "anyone": "anyone"}
SYNTAX = {"forall", "if", "implies", "invariant", "let", "old", "prove", "range", "require", "return"}


@dataclass
class Function:
    kind: str
    role: str
    direct: list[str]
    calls: list[str]


def declarations(words: list[str]) -> dict[str, tuple[str, str, list[str]]]:
    """Recognize this bundle's syntax. Braces inside ensures(match ...) belong to the header."""
    table = {}
    depth = 0
    for i, word in enumerate(words):
        depth += int(word == "{") - int(word == "}")
        if depth != 1 or word not in ("fn", "hajimari", "kaizen"):
            continue
        if word == "fn":
            fn = words[i+1]
            kind = words[i-1] if words[i-1] in ("view", "kotoage") else "private"
        else:
            fn, kind = word, word
        if fn in table or not re.fullmatch(r"[a-zA-Z_]\w*", fn):
            raise ValueError(f"unexpected declaration {fn}")
        start = i
        parens = 0
        while parens or words[start] != "{":
            parens += int(words[start] == "(") - int(words[start] == ")")
            start += 1
        end = start + 1
        braces = 1
        while braces:
            braces += int(words[end] == "{") - int(words[end] == "}")
            end += 1
        header = words[i:start]
        role = "initializer"
        if header.count("authorize") != int(kind in ("view", "kotoage")):
            raise ValueError(f"{fn}: unexpected role count")
        if "authorize" in header:
            j = header.index("authorize")
            if header[j+1] != "(" or header[j+3] != ")" or header[j+2] not in ROLES:
                raise ValueError(f"{fn}: unknown permission")
            role = ROLES[header[j+2]]
        table[fn] = kind, role, words[start+1:end-1]
    if (depth or not table or words.count("fn") + words.count("hajimari") + words.count("kaizen")
            != len(table)):
        raise ValueError("unclassified function declaration")
    return table


def extract(name: str, source: str, effects: dict[str, list[str]]) -> dict[str, Function]:
    """Retain both arms, repeated calls, and every reviewed external dispatch."""
    words = permission_tokens(source)
    table = declarations(words)
    out = {}
    imported = 0
    for fn, (kind, role, body) in table.items():
        calls = []
        direct = []
        for i, word in enumerate(body):
            if (body[i+1:i+2] == ["("] and body[i-1] not in (".", "::") and
                    re.fullmatch(r"\w+", word) and word not in SYNTAX):
                if word not in table:
                    raise ValueError(f"{name}.{fn}: unknown local call {word}")
                calls.append(f"{name}.{word}")
            if body[i:i+4] == ["ledger", "::", "asset", "::"]:
                op = body[i+4]
                if op not in ("balance", "total_supply"):
                    direct.append(op)
            if body[i:i+2] == ["::", "at"]:
                d = DELEGATIONS.get(name)
                if (not d or body[i-1:i+8] != [d.alias, "::", "at", "(", "address", ":",
                                              d.target, ")", "."] or body[i+9] != "("):
                    raise ValueError(f"{name}.{fn}: changed dispatch binding")
                imported += 1
                calls.append(f"{d.callee}.{body[i+8]}")
        if [v.partition("(")[0] for v in effects.get(fn, [])] != direct:
            raise ValueError(f"{name}.{fn}: write sites differ from the reviewed inventory")
        out[name + "." + fn] = Function(kind, role, direct, calls)
    if (not effects.keys() <= table.keys() or
            imported != sum(words[i:i+2] == ["::", "at"] for i in range(len(words)))):
        raise ValueError(f"{name}: unaccounted write or dispatch")
    return out


def graph(snapshot: Snapshot) -> dict[str, Function]:
    policy = tomllib.loads(snapshot.policy.decode())
    _, contracts = load_project(ROOT / MANIFEST)
    contract_set(snapshot.sources, contracts, policy)
    nodes = {}
    for item in contracts:
        name = item["name"]
        nodes.update(extract(name, snapshot.sources[item["source"]].decode(), policy[name]["effects"]))
    return nodes


def imports(nodes: dict[str, Function]) -> dict[str, set[str]]:
    """Enumerate imported functions per entry, including views and calls via local helpers.

    Classify each edge relative to its immediate caller. A nested call back
    into a different function of the root contract is also an import.
    """
    memo: dict[str, set[str]] = {}
    visiting = set()

    def visit(name):
        if name in memo:
            return memo[name]
        if name in visiting or name not in nodes:
            raise ValueError(f"unknown or recursive call {name}")
        visiting.add(name)
        targets = set()
        for child in nodes[name].calls:
            targets.update(visit(child))
            if name.rpartition(".")[0] != child.rpartition(".")[0]:
                if nodes[child].kind not in ("view", "kotoage"):
                    raise ValueError(f"{name}: dispatch to nonpublic {child}")
                targets.add(child)
        visiting.remove(name)
        memo[name] = targets
        return targets

    return {name: visit(name) for name, node in nodes.items() if node.kind != "private"}


# These are the seven public callers covered by DelegatedBalances.lean.
# A new import must not silently exempt another public caller.
DELEGATED_WRITES = {
    "dlmm.dlmm_router.route_swap",
    "dlmm.dlmm_router.route_exact_in_base",
    "dlmm.dlmm_router.route_exact_in_quote",
    "dlmm_hooks.hook_manager.native_twamm_tick",
    "launchpad.liquidity_executor.seed_liquidity",
    "launchpad.sale_factory.seed_liquidity",
    "launchpad.sale_factory.finalize_sale_activation",
}


def final_reads(source: str) -> dict[str, set[str]]:
    """Find post-state ledger reads. An old input balance alone is insufficient."""
    found = {}
    for clause in annotations(source).values():
        if clause.kind != "ensures":
            continue
        body = clause.body
        depth = 0
        for i, word in enumerate(body):
            if word == "(" and (depth or (i and body[i - 1] == "old")):
                depth += 1
            elif word == ")" and depth:
                depth -= 1
            elif not depth and body[i:i+4] == ("ledger", "::", "asset", "::"):
                if body[i+4:i+6] in (("balance", "("), ("total_supply", "(")):
                    found.setdefault(clause.owner, set()).add(body[i+4])
    return found


def check_endpoints(snapshot: Snapshot, reported: dict[str, set[str]]) -> int:
    """Check the scope of the public clauses separately from their proof replay."""
    roots = set().union(*snapshot.origins().values())
    delegated = {root for root in roots if reported[root] & roots}
    if delegated != DELEGATED_WRITES:
        raise ValueError(f"review delegated principal paths: {sorted(delegated ^ DELEGATED_WRITES)}")
    fields = {}
    for item in tomllib.loads(snapshot.manifest.decode())["contracts"]:
        source = snapshot.sources[ROOT / item["source"]].decode()
        for fn, read in final_reads(source).items():
            fields[f"{item['name']}.{fn}"] = read
    for name in sorted(roots - delegated):
        missing = {"balance", "total_supply"} - fields.get(name, set())
        if missing:
            raise ValueError(f"{name}: missing final ledger reads {sorted(missing)}")
    return len(roots - delegated)


def bundle_declarations(nodes: dict[str, Function], expected: dict[str, list[str]], *,
                        routes: dict[str, str] | None = None) -> list[str]:
    """Compile the same public plans and exact origin sets under both pinned Lean versions."""
    lines = ["open SoraSwap.AssetAccess",
             "set_option maxRecDepth 4096", "set_option maxHeartbeats 4000000"]
    plans = {}
    active = set()

    def plan(name):
        if name in plans:
            return plans[name]
        if name in active or name not in nodes:
            raise ValueError(f"unknown or recursive call {name}")
        active.add(name)
        node = nodes[name]
        if not set(node.direct) <= WRITES:
            raise ValueError(f"{name}: unexpected operation")
        parts = [f"(.write .{op})" for op in node.direct]
        for child in node.calls:
            nested = plan(child)
            if child.rpartition(".")[0] != name.rpartition(".")[0]:
                if nodes[child].kind not in ("view", "kotoage"):
                    raise ValueError(f"{name}: dispatch to nonpublic {child}")
                nested = f'(.via "{child}" {nested})'
            parts.append(nested)
        expr = parts.pop() if parts else ".none"
        while parts:
            expr = f"(.both {parts.pop()} {expr})"
        ref = f"plan{len(plans)}"
        lines.append(f"def {ref} : Plan := {expr}")
        plans[name] = ref
        active.remove(name)
        return ref

    entries = []
    for name, node in sorted(nodes.items()):
        if not re.fullmatch(r"\w+\.\w+\.\w+", name) or node.role not in {*ROLES.values(), "initializer"}:
            raise ValueError("unexpected source identifier or role")
        ref = plan(name)
        if node.kind != "private":
            writes = "true" if node.kind == "kotoage" else "false"
            entries.append(f'⟨"{name}", {writes}, .{node.role}, {ref}⟩')
    if not entries:
        raise ValueError("no public roots")
    lines += ["def bundle : List Entry := [\n  " + ",\n  ".join(entries) + "]",
              "theorem checked : approved bundle = true := by decide +kernel",
              "theorem allPaths : ∀ e ∈ bundle, ∀ op, Reach e.plan op → admit e op = true :=",
              "  approved_iff.mp checked"]
    if expected.keys() != WRITES:
        raise ValueError("incomplete principal operation inventory")
    for op, names in sorted(expected.items()):
        if any(name not in nodes or nodes[name].kind == "private" for name in names):
            raise ValueError(f"{op}: expected a public function")
        lines.append(f"theorem exact_{op} : origins bundle .{op} = {json.dumps(names)} := by decide +kernel")
    if routes is not None:
        if routes.keys() != nodes.keys():
            raise ValueError("ordered route inventory differs from access graph")
        public = [name for name, node in sorted(nodes.items()) if node.kind != "private"]
        rules = []
        for entry, name in zip(entries, public, strict=True):
            if routes[name] not in (".skip", f"SoraSwap.AssetRoutes.«{name}»"):
                raise ValueError(f"{name}: unexpected route reference")
            rules.append(f"⟨{entry}, {routes[name]}⟩")
        lines += ["def routes : List SoraSwap.AssetPath.Rule := [\n  " + ",\n  ".join(rules) + "]",
                  "theorem routesChecked : SoraSwap.AssetPath.Certified bundle routes := by",
                  "  constructor",
                  "  · rfl",
                  "  · decide +kernel",
                  "theorem liveRoutes : SoraSwap.AssetPath.Live bundle routes :=",
                  "  SoraSwap.AssetPath.live routesChecked (by decide +kernel)"]
    return lines


def abi_declarations() -> list[str]:
    return ["theorem abiChecked : SoraSwap.AssetABI.Complete bundle SoraSwap.AssetSignatures.all :=",
            "  SoraSwap.AssetABI.checked (by decide +kernel)"]


def binding_declarations() -> list[str]:
    return ["theorem uniqueRules : SoraSwap.AssetRuleIdentity.Unique routes :=",
            "  SoraSwap.AssetRuleIdentity.verified (by decide +kernel)",
            "theorem countedPaths : SoraSwap.PathCounts.Checked bundle routes :=",
            "  ⟨routesChecked,uniqueRules,by decide +kernel⟩",
            "theorem batchOutcomes : SoraSwap.PathOutcomes.Classified bundle routes :=",
            "  SoraSwap.PathOutcomes.classified countedPaths liveRoutes (by decide +kernel)",
            "theorem bindingsChecked : SoraSwap.AssetBinding.Complete routes",
            "    SoraSwap.AssetSignatures.all SoraSwap.AssetBindings.all :=",
            "  SoraSwap.AssetBinding.checked (by decide +kernel)",
            "theorem siteCensus : SoraSwap.SiteCensus.Checked routes := by decide +kernel",
            "theorem siteRecovery : SoraSwap.SiteRecovery.Checked bundle routes SoraSwap.AssetBindings.all :=",
            "  SoraSwap.SiteRecovery.verified bindingsChecked uniqueRules siteCensus",
            "theorem operandsChecked : SoraSwap.AssetOperandCoverage.Checked routes",
            "    SoraSwap.AssetSignatures.all SoraSwap.AssetBindings.all :=",
            "  SoraSwap.AssetOperandCoverage.verified abiChecked (by decide +kernel)",
            "theorem amountsChecked : SoraSwap.AmountCoverage.Checked routes",
            "    SoraSwap.AssetSignatures.all SoraSwap.AssetBindings.all :=",
            "  SoraSwap.AmountCoverage.verified abiChecked (by decide +kernel)",
            "theorem calculationsChecked : SoraSwap.AmountBindingCoverage.Checked routes",
            "    SoraSwap.AssetSignatures.all SoraSwap.AssetBindings.all :=",
            "  SoraSwap.AmountBindingCoverage.verified (by decide +kernel)"]


def options_oracle_declarations(snapshot: Snapshot) -> list[str]:
    """Check every mutable factory Entry except the separate backlog heartbeat."""
    factory = "contracts/options/factory.ko"
    contracts = tomllib.loads(snapshot.manifest.decode())["contracts"]
    if [c["source"] for c in contracts if c["name"] == "options.factory"] != [factory]:
        raise ValueError("unexpected options factory source")
    words = permission_tokens(snapshot.sources[ROOT / factory].decode())
    table = declarations(words)
    rows = []
    for i, token in enumerate(words):
        if token != "fn":
            continue
        fn = words[i+1]
        if table[fn][:2] != ("kotoage", "entry") or fn == "heartbeat":
            continue
        root = f"options.factory.{fn}"
        if words[i+2] != "(":
            raise ValueError(f"{root}: expected oracle parameter list")
        params = asset_abi._parameters(root, words[i+3:words.index(")", i+3)])
        args = ", ".join(f'⟨"{k}", .{asset_abi.KINDS[ty][0]}⟩' for k, ty in params)
        rows.append(f'⟨"{root}", [{args}]⟩')
    return ["def oracleSource : List AssetABI.Signature := [\n  " + ",\n  ".join(rows) + "]",
            "theorem optionsOracle : OptionsOracle.signatures.Perm oracleSource ∧",
            "    (OptionsOracle.signatures.map AssetABI.Signature.root).Perm",
            "      ((bundle.filter fun e => e.name.startsWith \"options.factory.\" &&",
            "        e.name != \"options.factory.heartbeat\" && e.mutable && decide (e.role = .entry)).map Entry.name) := by",
            "  exact ⟨List.isPerm_iff.mp (by decide +kernel), List.isPerm_iff.mp (by decide +kernel)⟩"]


def writer_projection(nodes: dict[str, Function], expected: dict[str, list[str]],
                      routes: dict[str, str], snapshot: Snapshot) -> str:
    """Specialize signed journal receipts to this source snapshot."""
    return "\n".join(["import Lean", "import SoraSwap.SourceExamples", "import SoraSwap.PathPayments",
                        "import SoraSwap.PrincipalSettlement", "import SoraSwap.ProfileSettlement",
                        "import SoraSwap.CodeJournalExamples", "import SoraSwap.NoticeCoverage",
                        "import SoraSwap.OptionsClaims", "import SoraSwap.OptionsAuthority",
                        "import SoraSwap.OptionsCheckpoint", "import SoraSwap.CodeCustody",
                        "import SoraSwap.PathOutcomes", "import SoraSwap.SiteRecovery", "import SoraSwap.SourceValidity", "import SoraSwap.EscrowWriter",
                        "import SoraSwap.SourceStatementExamples", "import SoraSwap.SourceIssuance",
                        "import SoraSwap.SiteQuoted", "import SoraSwap.BranchWindows",
                        "import SoraSwap.AssetRoutes", "import SoraSwap.AssetPathLive",
                        "import SoraSwap.AssetSignatures", "import SoraSwap.AssetBindings",
                        "import SoraSwap.AmountBindingCoverage", "import SoraSwap.AssetRuleIdentity",
                        *bundle_declarations(nodes, expected, routes=routes), *abi_declarations(),
                        *binding_declarations(),
                        "theorem writerReceipts : SoraSwap.WriterAmounts.Checked bundle routes",
                        "    SoraSwap.AssetBindings.all :=",
                        "  SoraSwap.WriterAmounts.verified abiChecked bindingsChecked calculationsChecked",
                        "theorem signedDeposit : SoraSwap.WriterExample.Witness bundle routes :=",
                        "  SoraSwap.WriterExample.verified writerReceipts (by decide +kernel)",
                        "open SoraSwap in",
                        "theorem compiledDeposit {files : List CodePolicy.Loaded}",
                        "    {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}",
                        "    (verified : CodeOrigins.Result files bundle hash dir) :",
                        "    CodeJournalExamples.Deposit files bundle routes :=",
                        "  CodeJournalExamples.deposit verified abiChecked bindingsChecked",
                        "    calculationsChecked (by decide +kernel)",
                        "theorem protectedReceipts : SoraSwap.WriterCertified.Checked bundle routes",
                        "    SoraSwap.AssetBindings.all :=",
                        "  SoraSwap.WriterCertified.verified abiChecked writerReceipts",
                        "theorem custodyReceipts : SoraSwap.WriterCustody.Checked bundle routes",
                        "    SoraSwap.AssetBindings.all :=",
                        "  SoraSwap.WriterCustody.verified protectedReceipts",
                        "open SoraSwap SoraSwap.WriterExample SoraSwap.DlmmAuditExamples",
                        "theorem protectedDeposit : WriterCertified.Evidence policy (model bundle routes)",
                        "    LiquidityPostedExamples.opening history [] row [] :=",
                        "  WriterExample.certified protectedReceipts (by decide +kernel)",
                        "theorem custodyDeposit : WriterCustody.Evidence CustodyExamples.logs policy (model bundle routes)",
                        "    LiquidityPostedExamples.opening history [] row [] :=",
                        "  CustodyExamples.deposit custodyReceipts (by decide +kernel)",
                        "theorem compiledCustody : CodeCustody.Checked bundle routes :=",
                        "  CodeCustody.verified custodyReceipts",
                        "theorem compiledCustodyDeposit {files : List CodePolicy.Loaded}",
                        "    {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}",
                        "    (checked : CodeOrigins.Result files bundle hash dir) :",
                        "    CodeCustody.Deposit files bundle routes :=",
                        "  CodeCustody.deposit checked compiledCustody abiChecked bindingsChecked",
                        "    calculationsChecked (by decide +kernel)",
                        "theorem protectedHub : N3xWriter.Witness bundle routes :=",
                        "  N3xWriter.certified protectedReceipts (by decide +kernel)",
                        "theorem sourceReplay : SourceCertificate.Checked bundle routes AssetBindings.all :=",
                        "  SourceCertificate.verified abiChecked bindingsChecked calculationsChecked",
                        "theorem replayedDeposit : SourceExamples.Deposit bundle routes :=",
                        "  SourceExamples.depositChecked sourceReplay (by decide +kernel)",
                        "theorem replayedHub : SourceExamples.Hub bundle routes :=",
                        "  SourceExamples.hubChecked sourceReplay (by decide +kernel)",
                        "theorem recoveredHub : SiteQuoted.Result bundle routes :=",
                        "  SiteQuoted.hub replayedHub",
                        "theorem scopedReplay : SourcePrivate.Checked bundle routes AssetBindings.all :=",
                        "  SourcePrivate.verified sourceReplay",
                        "theorem replayedIntent : EscrowWriter.Witness bundle routes :=",
                        "  EscrowWriter.verified scopedReplay (by decide +kernel)",
                        "theorem protectedStatement : SourceProtection.Checked bundle routes AssetBindings.all :=",
                        "  SourceProtection.verified sourceReplay",
                        "theorem intentStatement : SourceStatementExamples.Result bundle routes :=",
                        "  SourceStatementExamples.verified protectedStatement (by decide +kernel)",
                        "theorem replayedSale : SourceIssuance.Result bundle routes :=",
                        "  SourceIssuance.checked (by decide +kernel)",
                        "theorem validPrediction : SourceValidity.Checked bundle routes AssetBindings.all :=",
                        "  SourceValidity.verified abiChecked bindingsChecked routesChecked uniqueRules allPaths",
                        "theorem principalSettlement : PrincipalSettlement.Checked bundle routes AssetBindings.all :=",
                        "  PrincipalSettlement.verified checked validPrediction",
                        "theorem noticeCoverage : NoticeCoverage.Checked bundle routes AssetBindings.all :=",
                        "  NoticeCoverage.verified checked validPrediction",
                        "theorem optionsRecorded : OptionsRecorded.Checked bundle routes AssetBindings.all :=",
                        "  OptionsRecorded.verified noticeCoverage",
                        *options_oracle_declarations(snapshot),
                        "theorem optionsAuthority : OptionsAuthority.Checked bundle routes AssetBindings.all :=",
                        "  OptionsAuthority.verified optionsRecorded",
                        "theorem optionsCheckpoint : OptionsCheckpoint.Checked bundle routes AssetBindings.all :=",
                        "  OptionsCheckpoint.verified optionsAuthority",
                        "theorem profileSettlement : ProfileSettlement.Checked bundle routes AssetBindings.all :=",
                        "  ProfileSettlement.verified checked validPrediction",
                        "theorem countedPredictions : PathPayments.Checked bundle routes AssetBindings.all :=",
                        "  PathPayments.verified countedPaths validPrediction",
                        "theorem branchRecovery : BranchCertificate.Checked bundle routes AssetBindings.all :=",
                        "  BranchCertificate.verified countedPaths liveRoutes validPrediction siteRecovery",
                        "theorem branchDeposit : BranchExamples.Deposit bundle routes :=",
                        "  BranchExamples.depositChecked branchRecovery abiChecked bindingsChecked calculationsChecked",
                        "    (by decide +kernel)",
                        "theorem branchIntent : BranchExamples.Intent bundle routes :=",
                        "  BranchExamples.intentChecked branchRecovery abiChecked bindingsChecked calculationsChecked",
                        "    (by decide +kernel)",
                        "theorem branchWindows : ∀ f, BranchWindows.RoundTrip bundle routes f :=",
                        "  BranchWindows.roundTrip branchRecovery abiChecked bindingsChecked calculationsChecked",
                        "    (by decide +kernel)",
                        theorem_audit(("writerReceipts", "signedDeposit", "compiledDeposit", "protectedReceipts",
                                       "custodyReceipts", "protectedDeposit", "custodyDeposit", "compiledCustody",
                                       "compiledCustodyDeposit", "protectedHub", "sourceReplay",
                                       "replayedDeposit", "replayedHub", "recoveredHub",
                                       "scopedReplay", "replayedIntent",
                                       "protectedStatement", "intentStatement", "replayedSale",
                                       "validPrediction", "principalSettlement", "noticeCoverage",
                                       "optionsRecorded", "optionsOracle", "optionsAuthority", "optionsCheckpoint", "profileSettlement",
                                       "countedPaths", "batchOutcomes", "siteCensus", "siteRecovery",
                                       "countedPredictions", "branchRecovery", "branchDeposit", "branchIntent", "branchWindows"))])


def native_projection(nodes: dict[str, Function], expected: dict[str, list[str]]) -> str:
    lines = ["import NativeWallet", "import NativeOccurrence", *bundle_declarations(nodes, expected),
             "theorem nativePrincipal : SoraSwap.NativeScale.Checked bundle :=",
             "  SoraSwap.NativeScale.verified checked",
             "theorem nativeWallets : SoraSwap.NativeWallet.Checked bundle :=",
             "  SoraSwap.NativeWallet.verified nativePrincipal",
             "theorem nativeOccurrences : SoraSwap.NativeOccurrence.Checked bundle :=",
             "  SoraSwap.NativeOccurrence.verified checked"]
    return "\n".join(lines) + "\n"


# Keep the expected theorem set independent of the text emitted below.
# NativeAudit checks the imported proofs. These declarations only exist
# after the current caller graph has been projected into the same file.
JOINT_THEOREMS = (
    "checked", "allPaths", "exact_burn", "exact_mint", "exact_register", "exact_transfer",
    "routesChecked", "liveRoutes", "countedPaths", "batchOutcomes", "siteCensus", "siteRecovery",
    "nativeCountedPaths", "nativePath", "nativePathExample", "nativeCompact", "nativeCompactExample",
    "nativeEscrowProof", "nativeEscrowAccess", "nativeEscrowExample",
    "nativeInspection", "nativeFocus", "abiChecked", "nativeIntent", "nativeIntentExample", "nativeIntentFocus", "nativeSwapIntent",
    "uniqueRules", "bindingsChecked", "nativeBinding", "operandsChecked", "amountsChecked", "calculationsChecked", "nativeReview", "nativeReviewExample",
    "nativeContinuity", "nativeDirectory", "nativeFinite", "nativeDirectoryExample",
    "nativeReplayInputs", "nativeReplayProtection", "nativeSourceReplay", "nativeImageReplay", "nativeSourceExample",
    "nativeBranchInputs", "nativeBranchReplay", "nativeBranchExample",
    "nativeBranchStream", "nativeBranchStreamExample", "nativeBranchAccess", "nativeBranchAccessExample",
    "nativeShared", "nativeSharedExample", "nativeSharedWallet", "nativeSharedWalletExample",
    "nativeSeries", "nativeSeriesCursor", "nativeSeriesExample", "nativeSeriesReplay",
    "nativeLabelIssuer", "nativeLabelExample", "nativePortfolio", "nativePortfolioExample",
    "nativeCredentials", "nativeCredentialReceipt", "nativeCredentialExample",
    "nativePrivateHistory", "nativePrivatePayment", "nativePrivateRelease", "nativePrivateExample",
    "nativeInlineRelease", "nativeInlineExample",
    "nativeCurlPayment", "nativeCurlExample", "nativeCurlEvidence", "nativeCurlEvidenceExample",
    "nativeCurlDelivery", "nativeCurlDeliveryExample", "nativeCurlDispatch", "nativeCurlDispatchExample",
    "fundingHistory", "nativeFundingReport", "privateFundingReport", "nativeFundingExample",
    "nativeFundingPrivacy", "nativeFundingViewExample",
    "nativeEdPayment", "nativeEdExample",
    "nativeEdVerify", "nativeEdChecked",
    "nativeEdRelease", "nativeEdInlineExample", "nativeEdFileExample",
    "nativeRequest", "nativeRequestExample", "nativeImageSigningExample",
    "nativeImageDelivery", "nativeImageReserve", "nativeSignedOperations",
    "nativeOperationReadings", "nativeOperationExample", "nativeRecalculation", "nativeRecalculationExample",
    "nativeStateEvidence", "nativeStateExample", "nativeStateCatalog",
    "nativeWalletStatement", "nativeWalletPortfolio", "nativeWalletTwins", "nativeWalletExample",
    "nativeStatementExample",
    "nativeSpending", "nativePermits", "nativeOwnership", "nativeRealization",
    "nativeHandlerReceipt", "nativeSignedCheck", "nativeExact", "nativeDirect",
    "nativePolicy", "nativeSchedule", "nativeRestart", "nativeDisclosure",
    "nativeDisclosureExample", "nativePhysical", "nativeStorage", "nativeReserveOrigin", "nativePolicyExample",
    "nativeDirectExample", "nativeSignedExample", "nativeOwnerPayment", "nativeFunding",
)


def theorem_audit(names: tuple[str, ...]) -> str:
    if not names or len(set(names)) != len(names) or any(
            not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", name) for name in names):
        raise ValueError("invalid generated theorem inventory")
    identifiers = ", ".join("`" + name for name in names)
    return """open Lean in
run_elab do
  for name in #[%s] do
    let decl ← getConstInfo name
    unless decl.isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in generated theorem {name}"
""" % identifiers


def signed_native_projection(nodes: dict[str, Function], expected: dict[str, list[str]],
                             snapshot: Snapshot | None = None) -> str:
    snapshot = snapshot or Snapshot.read(ROOT)
    asset_abi.check(snapshot, nodes)
    asset_bindings.check(snapshot, nodes)
    asset_maps.check(snapshot, nodes)
    amount_maps.check(snapshot, nodes)
    routes = asset_routes.references(snapshot, nodes)
    lines = ["import NativeOwnerPayment", "import NativeHandlerReceipt", "import NativeSignedCheck",
             "import NativeExact", "import NativeDirectExample", "import NativePolicyExample",
             "import NativeRestart", "import NativeDisclosureExample", "import NativePhysical",
             "import NativeStorage", "import NativePathExample", "import NativeCompactExample",
             "import NativePathCounts", "import NativePathPayment", "import SoraSwap.PathPayments",
             "import SoraSwap.PathOutcomes", "import SoraSwap.SiteRecovery",
             "import NativeInspection", "import SoraSwap.AssetRoutes", "import SoraSwap.AssetPathLive",
             "import NativeIntentExample", "import NativeIntentFocus", "import NativeSwapIntent",
             "import NativeBinding", "import SoraSwap.AssetBindings", "import NativeReviewExample",
             "import NativeContinuityExamples", "import NativeFinite", "import NativeDirectoryExample",
             "import NativeShared", "import NativeSharedExample",
             "import NativeSourceReview", "import NativeSourceTrace",
             "import NativeControlAudit", "import NativeStatementExample", "import NativeStatementIdle",
             "import NativeStatementRecovery",
             "import NativeImageSigningExample", "import NativeImageWallet", "import NativeImageReserve",
             "import NativeBranchReplay", "import NativeBranchExample",
             "import NativeBranchProof", "import NativeBranchStreamExample",
             "import NativeBranchAccess", "import NativeBranchAccessExample",
             "import NativeEscrowProof", "import NativeEscrowAccess", "import NativeEscrowExample",
             "import NativeSourceReplay", "import NativeImageIndex", "import NativeImageReplay",
             "import NativeSourceExample",
             "import NativeSharedOrder", "import NativeSharedWallet", "import NativeSharedWalletExample",
             "import NativeSeries", "import NativeSeriesOrigin", "import NativeSeriesProof",
             "import NativeSeriesCursor", "import NativeSeriesExample", "import NativeSeriesReplay",
             "import NativeLabels", "import NativeLabelIssuer", "import NativeLabelPrivacy",
             "import NativeLabelTrace", "import NativeLabelExample",
             "import NativeDebitCover", "import NativePortfolio", "import NativePortfolioProof",
             "import NativePortfolioExample",
             "import NativeCredentials", "import NativeCredentialPrivacy", "import NativeCredentialExample",
             "import NativeCredentialReceipt", "import NativePrivateHistory",
             "import NativePrivatePayment", "import NativePrivateRelease", "import NativePrivateExample",
             "import NativeInlineRelease", "import NativeInlineExample",
             "import NativeCurlPayment", "import NativeCurlExample", "import NativeCurlEvidence",
             "import NativeCurlDelivery", "import NativeCurlDispatch",
             "import NativeFundingPeak", "import NativeDelegatedPost",
             "import NativeFundingReport", "import NativeFundingExample",
             "import NativeFundingView", "import NativeFundingPrivacy", "import NativeFundingViewExample",
             "import NativeEdPayment", "import NativeEdExample",
             "import NativeEdVerify", "import NativeHttpBody", "import NativeEdChecked",
             "import NativeEdRelease", "import NativeEdInlineExample", "import NativeEdFileExample",
             "import NativeRequest", "import NativeRequestExample",
             "import NativeOperationPaths", "import NativeOperation", "import NativeOperationAmounts",
             "import NativeOperationOrder", "import NativeOperationReplay", "import NativeOperationView",
             "import NativeOperationStates", "import NativeSignedOperations",
             "import NativeOperationReadings", "import NativeOperationExample",
             "import SoraSwap.AmountBindingCoverage", "import NativeRecalculationExample",
             "import NativeStateEvidence", "import NativeStateExample", "import NativeStateCatalog",
             "import NativeWalletMovements", "import NativeWalletSelection", "import NativeWalletAuthority",
             "import NativeWalletCuts", "import NativeWalletLine", "import NativeWalletDisclosure",
             "import NativeWalletStatement", "import NativeWalletCheck", "import NativeWalletCoverage",
             "import NativeWalletBalances", "import NativeWalletTotals", "import NativeWalletPortfolio",
             "import NativeWalletTwins", "import NativeWalletExample",
             *bundle_declarations(nodes, expected, routes=routes), *abi_declarations(), *binding_declarations(),
             "theorem nativeBinding : SoraSwap.NativeBinding.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeBinding.verified abiChecked bindingsChecked",
             "theorem nativeIntent : SoraSwap.NativeIntent.Checked bundle routes SoraSwap.AssetSignatures.all :=",
             "  SoraSwap.NativeIntent.verified checked routesChecked abiChecked",
             "theorem nativeIntentExample : SoraSwap.NativeIntent.Reserve.Example bundle routes :=",
             "  SoraSwap.NativeIntent.Reserve.accepted_payment checked routesChecked abiChecked (by decide +kernel)",
             "theorem nativeReview : SoraSwap.NativeReview.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeReview.verified checked routesChecked abiChecked bindingsChecked uniqueRules",
             "theorem nativeReviewExample : SoraSwap.NativeReview.Reserve.Example bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeReview.Reserve.accepted_payment nativeIntentExample (by decide +kernel)",
             "theorem nativeContinuity : SoraSwap.NativeContinuity.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeContinuity.verified nativeReview",
             "theorem nativeDirectory : SoraSwap.NativeDirectory.Checked routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeDirectory.verified _ _",
             "theorem nativeFinite : SoraSwap.NativeFinite.Checked routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeFinite.verified _ _",
             "theorem nativeDirectoryExample : SoraSwap.NativeDirectory.Reserve.Example bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeDirectory.Reserve.verified nativeReviewExample nativeContinuity",
             "theorem nativeShared : SoraSwap.NativeShared.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeShared.verified nativeContinuity",
             "theorem nativeSharedExample : SoraSwap.NativeSharedExample.Example bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSharedExample.verified nativeReviewExample nativeContinuity",
             "theorem nativeIntentFocus : SoraSwap.NativeIntentFocus.Checked routes SoraSwap.AssetSignatures.all :=",
             "  SoraSwap.NativeIntentFocus.verified _ _",
             "theorem nativeSwapIntent : SoraSwap.NativeSwapIntent.Checked bundle routes SoraSwap.AssetSignatures.all :=",
             "  SoraSwap.NativeSwapIntent.verified checked routesChecked abiChecked",
             "theorem nativeSpending : SoraSwap.NativeSpending.Checked bundle :=",
             "  SoraSwap.NativeSpending.verified checked",
             "theorem nativePermits : SoraSwap.NativePermits.Checked bundle :=",
             "  SoraSwap.NativePermits.verified checked",
             "theorem nativeOwnership : SoraSwap.NativeOwnership.Checked bundle :=",
             "  SoraSwap.NativeOwnership.verified checked",
             "theorem nativeRealization : SoraSwap.NativeRealization.Checked bundle :=",
             "  SoraSwap.NativeRealization.verified checked",
             "theorem nativeHandlerReceipt : SoraSwap.NativeHandlerReceipt.Settled bundle :=",
             "  SoraSwap.NativeHandlerReceipt.settled checked (by rw [exact_transfer]; decide +kernel)",
             "theorem nativeSignedCheck : SoraSwap.NativeSignedCheck.Checked bundle :=",
             "  SoraSwap.NativeSignedCheck.verified checked",
             "theorem nativeExact : SoraSwap.NativeExact.Checked bundle :=",
             "  SoraSwap.NativeExact.verified checked",
             "theorem nativeDirect : SoraSwap.NativeDirect.Checked bundle :=",
             "  SoraSwap.NativeDirect.verified checked",
             "theorem nativePolicy : SoraSwap.NativePolicy.Checked bundle :=",
             "  SoraSwap.NativePolicy.verified checked",
             "theorem nativeSchedule : SoraSwap.NativePolicy.Scheduled bundle :=",
             "  SoraSwap.NativePolicy.scheduled checked",
             "theorem nativeRestart : SoraSwap.NativeRestart.Checked bundle :=",
             "  SoraSwap.NativeRestart.verified checked",
             "theorem nativeDisclosure : SoraSwap.NativeDisclosure.Checked bundle :=",
             "  SoraSwap.NativeDisclosure.verified checked",
             "theorem nativeDisclosureExample : SoraSwap.NativeDisclosureExample.Example bundle :=",
             "  SoraSwap.NativeDisclosureExample.example_accepted checked (by rw [exact_transfer]; decide +kernel)",
             "theorem nativePhysical : SoraSwap.NativePhysical.Checked bundle :=",
             "  SoraSwap.NativePhysical.verified checked",
             "theorem nativeStorage : SoraSwap.NativeStorage.Checked bundle :=",
             "  SoraSwap.NativeStorage.verified checked",
             "theorem nativePath : SoraSwap.NativePath.Checked bundle routes :=",
             "  SoraSwap.NativePath.verified checked routesChecked",
             "theorem nativeCountedPaths : SoraSwap.NativePathCounts.Checked bundle routes :=",
             "  SoraSwap.NativePathCounts.verified countedPaths nativePath",
             "theorem nativePathExample : SoraSwap.NativePath.Reserve.Example bundle routes :=",
             "  SoraSwap.NativePath.Reserve.accepted_payment checked routesChecked (by decide +kernel)",
             "theorem nativeCompact : SoraSwap.NativeCompact.Checked bundle routes :=",
             "  SoraSwap.NativeCompact.verified checked routesChecked",
             "theorem nativeReplayInputs : SoraSwap.SourceCertificate.Checked bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.SourceCertificate.verified abiChecked bindingsChecked calculationsChecked",
             "theorem nativeReplayProtection : SoraSwap.SourceProtection.Checked bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.SourceProtection.verified nativeReplayInputs",
             "theorem nativeSourceReplay : SoraSwap.NativeSourceReplay.Checked bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSourceReplay.verified nativeCompact nativeShared nativeReplayProtection",
             "theorem nativeBranchInputs : SoraSwap.NativeBranchReplay.Ready bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  ⟨⟨countedPaths, SoraSwap.SourceValidity.verified abiChecked bindingsChecked routesChecked",
             "      uniqueRules allPaths, siteRecovery⟩, abiChecked, bindingsChecked, calculationsChecked⟩",
             "theorem nativeBranchReplay : SoraSwap.NativeBranchReplay.Checked bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeBranchReplay.verified nativeBranchInputs nativeSourceReplay",
             "theorem nativeBranchExample : SoraSwap.NativeBranchExample.Example bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeBranchExample.verified countedPaths nativeReviewExample nativeBranchReplay",
             "theorem nativeBranchStream : SoraSwap.NativeBranchProof.Checked bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeBranchProof.verified nativeBranchReplay",
             "theorem nativeBranchAccess : SoraSwap.NativeBranchAccess.Checked bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeBranchAccess.verified nativeBranchStream",
             "theorem nativeBranchStreamExample : SoraSwap.NativeBranchStreamExample.Example bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeBranchStreamExample.verified nativeBranchExample",
             "theorem nativeBranchAccessExample : SoraSwap.NativeBranchAccessExample.Example bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeBranchAccessExample.verified nativeBranchStreamExample",
             "theorem nativeEscrowProof : SoraSwap.NativeEscrowProof.Checked bundle routes :=",
             "  SoraSwap.NativeEscrowProof.verified nativeCompact",
             "theorem nativeEscrowAccess : SoraSwap.NativeEscrowAccess.Checked bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeEscrowAccess.verified nativeEscrowProof nativeBranchAccess",
             "theorem nativeEscrowExample : SoraSwap.NativeEscrowExample.Example bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeEscrowExample.verified nativeBranchAccessExample",
             "theorem nativeImageReplay : SoraSwap.NativeImageReplay.Checked bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeImageReplay.verified nativeSourceReplay",
             "theorem nativeSourceExample : SoraSwap.NativeSourceExample.Example bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSourceExample.verified nativeReviewExample nativeSourceReplay",
             "theorem nativeSharedWallet : SoraSwap.NativeSharedWallet.Checked routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSharedWallet.verified nativeCompact SoraSwap.AssetBindings.all",
             "theorem nativeSharedWalletExample : SoraSwap.NativeSharedWalletExample.Example bundle routes",
             "    SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSharedWalletExample.verified nativeSharedExample nativeSharedWallet",
             "theorem nativeSeries : SoraSwap.NativeSeriesProof.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSeriesProof.verified checked routesChecked nativeShared nativeCompact nativeStorage",
             "theorem nativeSeriesCursor : SoraSwap.NativeSeriesCursor.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSeriesCursor.verified nativeSeries",
             "theorem nativeSeriesExample : SoraSwap.NativeSeriesExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSeriesExample.verified nativeSharedWalletExample",
             "theorem nativeSeriesReplay : SoraSwap.NativeSeriesReplay.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSeriesReplay.verified nativeSeriesExample nativeSeries",
             "theorem nativeLabelIssuer : SoraSwap.NativeLabelIssuer.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeLabelIssuer.verified nativeSeries",
             "theorem nativeLabelExample : SoraSwap.NativeLabelExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeLabelExample.verified nativeSeriesExample nativeLabelIssuer",
             "theorem nativePortfolio : SoraSwap.NativePortfolioProof.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativePortfolioProof.verified nativeLabelIssuer",
             "theorem nativePortfolioExample : SoraSwap.NativePortfolioExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativePortfolioExample.verified nativeSeriesExample nativeLabelIssuer nativePortfolio",
             "theorem nativeCredentials : SoraSwap.NativeCredentials.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCredentials.verified nativePortfolio",
             "theorem nativeCredentialReceipt : SoraSwap.NativeCredentialReceipt.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCredentialReceipt.verified nativeCredentials",
             "theorem nativePrivateHistory : SoraSwap.NativePrivateHistory.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativePrivateHistory.verified nativeCredentialReceipt",
             "theorem nativePrivatePayment : SoraSwap.NativePrivatePayment.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativePrivatePayment.verified nativePrivateHistory",
             "theorem nativePrivateRelease : SoraSwap.NativePrivateRelease.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativePrivateRelease.verified nativePrivatePayment",
             "theorem nativePrivateExample : SoraSwap.NativePrivateExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativePrivateExample.verified nativePortfolioExample nativePrivateRelease",
             "theorem nativeInlineRelease : SoraSwap.NativeInlineRelease.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeInlineRelease.verified nativePrivateRelease",
             "theorem nativeInlineExample : SoraSwap.NativeInlineExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeInlineExample.verified nativePortfolioExample nativeInlineRelease",
             "theorem nativeCurlPayment : SoraSwap.NativeCurlPayment.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCurlPayment.verified nativeInlineRelease",
             "theorem nativeCurlEvidence : SoraSwap.NativeCurlEvidence.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCurlEvidence.verified nativeCurlPayment",
             "theorem nativeCurlEvidenceExample : SoraSwap.NativeCurlEvidence.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCurlEvidence.example_ok nativePortfolioExample nativeCurlEvidence",
             "theorem nativeCurlDelivery : SoraSwap.NativeCurlDelivery.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCurlDelivery.verified nativeCurlEvidence",
             "theorem nativeCurlDeliveryExample : SoraSwap.NativeCurlDelivery.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCurlDelivery.example_ok nativeCurlEvidenceExample",
             "theorem nativeCurlDispatch : SoraSwap.NativeCurlDispatch.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCurlDispatch.verified nativeCurlDelivery",
             "theorem nativeCurlDispatchExample : SoraSwap.NativeCurlDispatch.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCurlDispatch.example_ok nativeCurlDeliveryExample",
             "theorem nativeCurlExample : SoraSwap.NativeCurlExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCurlExample.verified nativePortfolioExample nativeCurlPayment",
             "theorem fundingHistory : SoraSwap.FundingHistory.Checked bundle :=",
             "  SoraSwap.FundingHistory.verified checked routesChecked",
             "theorem nativeFundingReport : SoraSwap.NativeFundingReport.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeFundingReport.verified fundingHistory nativeSeries",
             "theorem privateFundingReport : SoraSwap.NativeFundingReport.Private bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeFundingReport.attributed fundingHistory nativePrivatePayment",
             "theorem nativeFundingExample : SoraSwap.NativeFundingExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeFundingExample.verified nativePortfolioExample privateFundingReport",
             "theorem nativeFundingPrivacy : SoraSwap.NativeFundingPrivacy.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeFundingPrivacy.verified privateFundingReport nativeCurlPayment",
             "theorem nativeFundingViewExample : SoraSwap.NativeFundingViewExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeFundingViewExample.verified nativePortfolioExample nativeFundingPrivacy",
             "theorem nativeEdPayment : SoraSwap.NativeEdPayment.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeEdPayment.verified privateFundingReport",
             "theorem nativeEdExample : SoraSwap.NativeEdExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeEdExample.verified nativePortfolioExample nativeEdPayment",
             "theorem nativeEdVerify : SoraSwap.NativeEdVerify.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeEdVerify.verified nativeEdPayment",
             "theorem nativeEdChecked : SoraSwap.NativeEdChecked.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeEdChecked.verified nativePortfolioExample nativeEdVerify",
             "theorem nativeEdRelease : SoraSwap.NativeEdRelease.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeEdRelease.verified nativeEdVerify nativeInlineRelease",
             "theorem nativeEdInlineExample : SoraSwap.NativeEdInlineExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeEdInlineExample.verified nativePortfolioExample nativeEdRelease",
             "theorem nativeEdFileExample : SoraSwap.NativeEdFileExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeEdFileExample.verified nativePortfolioExample nativeEdRelease",
             "theorem nativeRequest : SoraSwap.NativeRequest.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeRequest.verified nativeEdRelease",
             "theorem nativeRequestExample : SoraSwap.NativeRequestExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeRequestExample.verified nativePortfolioExample nativeRequest",
             "theorem nativeImageSigningExample : SoraSwap.NativeImageSigningExample.Example",
             "    bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeImageSigningExample.verified nativeRequestExample",
             "theorem nativeImageDelivery : SoraSwap.NativeImageDelivery.Example",
             "    bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeImageDelivery.verified nativePortfolioExample nativeRequest",
             "theorem nativeImageReserve : SoraSwap.NativeImageReserve.Example",
             "    bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeImageReserve.verified nativeImageDelivery",
             "theorem nativeSignedOperations : SoraSwap.NativeSignedOperations.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeSignedOperations.verified abiChecked bindingsChecked nativeRequest",
             "theorem nativeOperationReadings : SoraSwap.NativeOperationReadings.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeOperationReadings.checked nativeSignedOperations",
             "theorem nativeOperationExample : SoraSwap.NativeOperationExample.Example bundle routes :=",
             "  SoraSwap.NativeOperationExample.verified abiChecked bindingsChecked nativeRequestExample",
             "theorem nativeRecalculation : SoraSwap.NativeRecalculation.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeRecalculation.verified nativeSignedOperations",
             "theorem nativeRecalculationExample : SoraSwap.NativeRecalculationExample.Example bundle routes :=",
             "  SoraSwap.NativeRecalculationExample.verified nativeOperationExample",
             "theorem nativeStateEvidence : SoraSwap.NativeStateEvidence.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeStateEvidence.verified nativeRecalculation",
             "theorem nativeStateExample : SoraSwap.NativeStateExample.Example bundle routes :=",
             "  SoraSwap.NativeStateExample.verified nativeRecalculationExample",
             "theorem nativeStateCatalog : SoraSwap.NativeStateCatalog.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeStateCatalog.verified nativeStateEvidence",
             "theorem nativeWalletStatement : SoraSwap.NativeWalletCoverage.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeWalletCoverage.verified nativeOperationReadings",
             "theorem nativeWalletPortfolio : SoraSwap.NativeWalletPortfolio.Checked bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeWalletPortfolio.verified nativeWalletStatement",
             "theorem nativeWalletTwins : SoraSwap.NativeWalletTwins.Example routes :=",
             "  SoraSwap.NativeWalletTwins.verified (by decide +kernel)",
             "theorem nativeWalletExample : SoraSwap.NativeWalletExample.Example bundle routes :=",
             "  SoraSwap.NativeWalletExample.verified abiChecked bindingsChecked nativeRequestExample",
             "theorem nativeStatementExample : SoraSwap.NativeStatementExample.Example bundle routes :=",
             "  SoraSwap.NativeStatementExample.verified nativeWalletExample",
             "theorem nativeCredentialExample : SoraSwap.NativeCredentialExample.Example bundle routes SoraSwap.AssetBindings.all :=",
             "  SoraSwap.NativeCredentialExample.verified nativePortfolioExample nativeCredentials",
             "theorem nativeCompactExample : SoraSwap.NativeCompact.Reserve.Example bundle routes :=",
             "  SoraSwap.NativeCompact.Reserve.accepted_payment checked routesChecked (by decide +kernel)",
             "theorem nativeInspection : ∀ out, SoraSwap.NativeCompact.inspect routes out = true ↔",
             "    SoraSwap.NativeCompact.Valid bundle routes out :=",
             "  fun _ => SoraSwap.NativeCompact.inspect_valid routesChecked",
             "theorem nativeFocus : SoraSwap.NativeFocus.Checked routes :=",
             "  SoraSwap.NativeFocus.verified routes",
             "theorem nativeReserveOrigin : SoraSwap.NativePhysical.Reserve.Example bundle :=",
             "  SoraSwap.NativePhysical.Reserve.accepted_payment checked (by rw [exact_transfer]; decide +kernel)",
             "theorem nativePolicyExample : SoraSwap.NativePolicyExample.Example bundle :=",
             "  SoraSwap.NativePolicyExample.example_accepted checked (by rw [exact_transfer]; decide +kernel)",
             "theorem nativeDirectExample : SoraSwap.NativeDirectExample.Example bundle :=",
             "  SoraSwap.NativeDirectExample.example_accepted checked (by rw [exact_transfer]; decide +kernel)",
             "theorem nativeSignedExample : SoraSwap.NativeSignedCheck.Example bundle :=",
             "  SoraSwap.NativeSignedCheck.example_accepted checked (by rw [exact_transfer]; decide +kernel)",
             "theorem nativeOwnerPayment : SoraSwap.NativeOwnerPayment.Settled bundle :=",
             "  SoraSwap.NativeOwnerPayment.settled checked (by rw [exact_transfer]; decide +kernel)",
             "theorem nativeFunding : SoraSwap.NativeFunding.Settled bundle :=",
             "  SoraSwap.NativeFunding.settled checked (by rw [exact_transfer]; decide +kernel)",
             theorem_audit(JOINT_THEOREMS)]
    return "\n".join(lines) + "\n"


def projection(nodes: dict[str, Function], expected: dict[str, list[str]],
               reported: dict[str, set[str]] | None = None, *,
               compared: list[str] | None = None, counts: dict[str, int] | None = None,
               posts: dict[str, Postconditions] | None = None) -> str:
    """Lean checks writes and the reported import relation against expanded plans."""
    lines = ["import Lean", "import SoraSwap.AssetReplay", "import SoraSwap.BrowserKnowledge",
             "import SoraSwap.PrincipalAudit",
             "import SoraSwap.EffectAudit", "import SoraSwap.ScaleHistory", *bundle_declarations(nodes, expected)]
    lines += ["theorem allTransactions : SoraSwap.AssetTrace.Accountable bundle :=",
              "  SoraSwap.AssetTrace.accountable checked",
              "theorem allTotals : SoraSwap.AssetHistory.Exact bundle :=",
              "  SoraSwap.AssetHistory.exact_history checked",
              "theorem scaledAmounts : SoraSwap.ScaleHistory.Exact bundle :=",
              "  SoraSwap.ScaleHistory.exact_history checked",
              "theorem journalReplay : SoraSwap.AssetReplay.Checked bundle :=",
              "  SoraSwap.AssetReplay.checked checked",
              "theorem signedOperations : SoraSwap.SignedHistory.Checked bundle :=",
              "  SoraSwap.SignedHistory.checked checked",
              "theorem screenedOperations : SoraSwap.SignerJournal.Checked bundle :=",
              "  SoraSwap.SignerJournal.verified signedOperations",
              "theorem fragmentOperations : SoraSwap.FragmentJournal.Checked bundle :=",
              "  SoraSwap.FragmentJournal.verified checked",
              "theorem checkedDebits : SoraSwap.CheckedDebits.Checked bundle :=",
              "  SoraSwap.CheckedDebits.verified checked",
              "theorem principalAudit : SoraSwap.PrincipalAudit.Checked bundle :=",
              "  SoraSwap.PrincipalAudit.verified checked",
              theorem_audit(("screenedOperations", "fragmentOperations", "checkedDebits", "principalAudit")),
              "theorem browserOperations : SoraSwap.BrowserHistory.Checked bundle :=",
              "  SoraSwap.BrowserHistory.checked checked",
              "theorem browserKnowledge : SoraSwap.BrowserKnowledge.Checked bundle :=",
              "  SoraSwap.BrowserKnowledge.checked checked",
              "theorem timedHistory : SoraSwap.TimedHistory.Checked bundle :=",
              "  SoraSwap.TimedHistory.checked checked",
              "theorem signedBudget : SoraSwap.SignedBudget.Checked bundle :=",
              "  SoraSwap.SignedBudget.checked checked",
              "theorem multiSigner : SoraSwap.MultiSigner.Checked bundle :=",
              "  SoraSwap.MultiSigner.checked checked",
              "theorem jointBudget : SoraSwap.JointBudget.Checked bundle :=",
              "  SoraSwap.JointBudget.checked checked",
              "theorem signerAudit : SoraSwap.SignerAudit.Checked bundle :=",
              "  SoraSwap.SignerAudit.checked checked",
              "theorem spendAudit : SoraSwap.SpendAudit.Checked bundle :=",
              "  SoraSwap.SpendAudit.checked checked",
              "theorem effectAudit : SoraSwap.EffectAudit.Checked bundle :=",
              "  SoraSwap.EffectAudit.checked checked"]
    if "cover.policy_manager.fund_reserve" in nodes:
        lines.insert(0, "import SoraSwap.PermitFunding")
        lines += ["theorem signedFunding : SoraSwap.SignedFunding.Settled bundle :=",
                  "  SoraSwap.SignedFunding.settled checked (by rw [exact_transfer]; decide +kernel)",
                  "theorem browserFunding : SoraSwap.BrowserFunding.Settled bundle :=",
                  "  SoraSwap.BrowserFunding.settled checked (by rw [exact_transfer]; decide +kernel)",
                  "theorem permitFunding : SoraSwap.PermitFunding.Settled bundle :=",
                  "  SoraSwap.PermitFunding.settled checked (by rw [exact_transfer]; decide +kernel)"]
    if "batch_amm.epoch_auction.settle_order" in nodes:
        lines.insert(0, "import SoraSwap.AuctionEpoch")
        lines += ["theorem auctionJournal : SoraSwap.AuctionJournal.Checked bundle :=",
                  "  SoraSwap.AuctionJournal.checked checked (by rw [exact_transfer]; decide +kernel)",
                  "theorem auctionEpoch : SoraSwap.AuctionEpoch.Checked bundle :=",
                  "  SoraSwap.AuctionEpoch.checked checked (by rw [exact_transfer]; decide +kernel)"]
    if any(name.startswith(("escrow.conditional_escrow.", "intents.settlement_router.")) for name in nodes):
        lines.insert(0, "import SoraSwap.EscrowJournal")
        lines += ["theorem escrowJournal : SoraSwap.EscrowJournal.Checked bundle :=",
                  "  SoraSwap.EscrowJournal.checked checked (by rw [exact_transfer]; decide +kernel)"]
    if any(name.startswith("n3x.n3x_hub.") for name in nodes):
        lines.insert(0, "import SoraSwap.N3xJournal")
        lines += ["theorem n3xJournal : SoraSwap.N3xJournal.Checked bundle :=",
                  "  SoraSwap.N3xJournal.checked checked (by decide +kernel)"]
    if any(name.startswith("vaults.manager.") for name in nodes):
        lines.insert(0, "import SoraSwap.VaultJournal")
        lines += ["theorem vaultJournal : SoraSwap.VaultJournal.Checked bundle :=",
                  "  SoraSwap.VaultJournal.checked checked (by decide +kernel)",
                  "    (by rw [exact_burn]; decide +kernel) (by rw [exact_transfer]; decide +kernel)"]
    if any(name.startswith("perps.perps_engine.") for name in nodes):
        lines.insert(0, "import SoraSwap.LiquidationPass")
        lines += ["theorem liquidationPass : SoraSwap.LiquidationPass.Checked bundle :=",
                  "  SoraSwap.LiquidationPass.checked checked (by rw [exact_transfer]; decide +kernel)"]
    if any(name.startswith("farms.farm.") for name in nodes):
        lines.insert(0, "import SoraSwap.FarmBudget")
        lines += ["theorem farmJournal : SoraSwap.FarmJournal.Checked bundle :=",
                  "  SoraSwap.FarmJournal.checked checked (by rw [exact_transfer]; decide +kernel)",
                  "theorem farmCalls : SoraSwap.FarmCalls.Checked bundle :=",
                  "  SoraSwap.FarmCalls.checked checked (by rw [exact_transfer]; decide +kernel)",
                  "theorem farmBudget : SoraSwap.FarmBudget.Checked bundle :=",
                  "  SoraSwap.FarmBudget.checked checked (by rw [exact_transfer]; decide +kernel)"]
    if reported is None:
        reported = imports(nodes)
    public = {name for name, node in nodes.items() if node.kind != "private"}
    if reported.keys() != public:
        raise ValueError("import report must cover exactly the public roots")
    pairs = []
    for root, targets in sorted(reported.items()):
        if not isinstance(targets, set) or not targets <= public:
            raise ValueError(f"{root}: expected a set of public import targets")
        pairs.extend(f'("{root}", "{target}")' for target in sorted(targets))
    lines += ["def reported : List (String × String) := [\n  " + ",\n  ".join(pairs) + "]",
              "theorem checkedImports : importsAgree bundle reported = true := by decide +kernel",
              "theorem exactImports : ∀ root target, (root, target) ∈ reported ↔",
              "    ∃ e ∈ bundle, e.name = root ∧ Imported e.plan target :=",
              "  (importsAgree_iff reported).mp checkedImports"]
    if counts is not None:
        if not counts.keys() <= public or any(type(n) is not int or n < 0 for n in counts.values()):
            raise ValueError("invalid public postcondition report")
        rows = [f'("{name}", {n})' for name, n in sorted(counts.items())]
        lines.insert(0, "import SoraSwap.AssetClaims")
        lines += [
            "def counts : SoraSwap.AssetClaims.Counts := [\n  " + ",\n  ".join(rows) + "]",
            "theorem hasClaims : SoraSwap.AssetClaims.covers bundle counts = true := by decide +kernel",
            "theorem checkedClaims : SoraSwap.AssetClaims.Checked bundle counts :=",
            "  SoraSwap.AssetClaims.checked hasClaims",
            "theorem journalClaims : SoraSwap.AssetClaims.Journal bundle counts :=",
            "  SoraSwap.AssetClaims.journal checkedClaims journalReplay",
        ]
    if posts is not None:
        if counts is None or posts.keys() != {f for f, n in counts.items() if n > 0}:
            raise ValueError("public clause rows do not match positive postcondition counts")
        entries = []
        for name, post in sorted(posts.items()):
            if any(type(i) is not int or i < 1 for i in (*post.declared, *post.proved)):
                raise ValueError("invalid postcondition location")
            entries.append(f'⟨"{name}", {list(post.declared)}, {list(post.proved)}⟩')
        lines.insert(0, "import SoraSwap.AssetClauses")
        lines += [
            "def clauses : List SoraSwap.AssetClauses.Row := [\n  " + ",\n  ".join(entries) + "]",
            "theorem allClauses : SoraSwap.AssetClauses.covers counts clauses = true := by decide +kernel",
            "theorem journalClauses : SoraSwap.AssetClauses.Journal bundle clauses :=",
            "  SoraSwap.AssetClauses.journal journalClaims allClauses",
        ]
    if compared is not None:
        if not all(re.fullmatch(r"\w+\.\w+\.\w+", name) for name in compared):
            raise ValueError("invalid bytecode comparison name")
        # Keep duplicates and take names from the successful comparison
        # units. Lean checks them against the separate call-plan extraction.
        lines.insert(0, "import SoraSwap.GrantComparison")
        lines += [
            "def compared : List String := " + json.dumps(sorted(compared)),
            "theorem coverage : SoraSwap.ComparedAssets.covers bundle compared = true := by decide +kernel",
            "theorem checkedAssets : SoraSwap.ComparedAssets.Checked bundle compared :=",
            "  SoraSwap.ComparedAssets.checked checked coverage",
            "theorem grantComparison : SoraSwap.GrantComparison.Checked bundle compared :=",
            "  SoraSwap.GrantComparison.checked checked coverage",
            "theorem matchedPositions : SoraSwap.GrantComparison.Positions bundle :=",
            "  SoraSwap.GrantComparison.positions journalReplay grantComparison",
        ]
        if counts is not None:
            lines += [
                "theorem comparedJournal : SoraSwap.AssetClaims.ComparedJournal bundle counts compared reported :=",
                "  SoraSwap.AssetClaims.comparedJournal journalClaims checkedAssets checkedImports",
            ]
    return "\n".join(lines) + "\n"


def verify(nodes: dict[str, Function], expected: dict[str, list[str]],
           reported: dict[str, set[str]] | None = None, *,
           compared: list[str] | None = None, counts: dict[str, int] | None = None,
           posts: dict[str, Postconditions] | None = None) -> None:
    source = projection(nodes, expected, reported, compared=compared, counts=counts, posts=posts)
    check_bundle(source, ROOT / "formal")


def check_bundle(source: str, project: Path, *, env: dict[str, str] | None = None) -> None:
    with tempfile.TemporaryDirectory(prefix="soraswap-access-") as directory:
        path = Path(directory) / "Bundle.lean"
        path.write_text(source)
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(path)], cwd=project, env=env,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode:
            raise ValueError("Lean asset access check failed. " + " ".join(result.stdout.split()))


def check_signed_native(source: str, iroha: Path, *,
                        after: Callable[[Path, dict[str, str]], None] | None = None) -> None:
    """Rebuild Iroha's handler sources alongside SoraSwap's signing models."""
    project = ROOT / "formal"
    with tempfile.TemporaryDirectory(prefix="lean-signed-native-", dir=ROOT / "tmp") as directory:
        output = Path(directory)
        # The caller's LEAN_PATH belongs to the other toolchain. Never import
        # those compiled modules into the application environment. Use an
        # isolated Lake project, leaving the upstream project untouched.
        host = output / "host"
        host.mkdir()
        (host / "Iroha").symlink_to(iroha.resolve() / "Iroha", target_is_directory=True)
        (host / "lean-toolchain").write_bytes((project / "lean-toolchain").read_bytes())
        # Upstream proofs use the older do elaborator and if_pos / if_neg.
        (host / "lakefile.toml").write_text(
            'name = "jointHandler"\n\n[[lean_lib]]\nname = "Iroha"\n'
            'moreLeanArgs = ["-M6144", "-Dbackward.do.legacy=true", '
            '"-Dlinter.deprecated=false", "-DwarningAsError=true"]\n'
        )
        subprocess.run(
            ["lake", "build", "Iroha.Isi.Asset.NumericTransfer", "Iroha.Isi.Asset.NumericMint",
             "Iroha.Isi.Asset.NumericBurn", "Iroha.Isi.Registry.LifecycleDefinition"],
            cwd=host, env=dict(os.environ, LEAN_PATH=""), check=True,
        )
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(host / ".lake/build/lib/lean"), str(output)]))

        def compile_unit(base: Path, unit: str, *options: str) -> None:
            # A stale address in a replayed call can make the kernel search without end.
            # Stop at 16 GB instead of exhausting the machine.
            bounded_run.run(
                ["lake", "env", "lean", "-DwarningAsError=true", *options, f"--root={base}",
                 "-o", str(output / f"{unit}.olean"), str(base / f"{unit}.lean")],
                cwd=project, env=env,
            )

        compile_unit(project, "NativeEffects")
        for unit in ("NativeLedger", "NativeHandlerSegments"):
            compile_unit(project, unit, "-Dlinter.deprecated=false")
        for unit in ("NativeQuantities", "NativeScale", "NativeC10Host", "NativeWallet", "NativeOccurrence",
                     "NativeSpending", "NativePermits", "NativeOwnerRules", "NativeOwnership",
                     "NativeOwnerExamples", "NativeScaleExamples", "NativeFunding",
                     "NativeOwnerDelivery", "NativeOwnerPayment", "NativePosting", "NativeEffectCheck",
                     "NativeAdmissions", "NativeEffectPrivacy", "NativeRealization",
                     "NativeHandlerPayment", "NativeHandlerFee", "NativeHandlerIssuance",
                     "NativeHandlerReceipt", "NativeSignedCheck", "NativeAuxiliary", "NativeExact",
                     "NativeActors", "NativeDirect", "NativeDelegatedPayment", "NativeDirectExample",
                     "NativeRegistration", "NativeMintFrame", "NativeProgram", "NativeBudget",
                     "NativeCommit", "NativeProgramExample", "NativePolicy", "NativePolicyExample",
                     "NativeSale", "NativeRestart", "NativeReadSet", "NativeInput", "NativeDisclosure",
                     "NativeDisclosureExample", "NativePhysicalTrace", "NativePhysical", "NativeStored",
                     "NativeTransactionFees", "NativeFeeDelivery", "NativeFeeRejection", "NativeSponsor", "NativeSponsorVault",
                     "NativeFeeQueue", "NativeQueueMixed", "NativeQueuePublication",
                     "NativeStorage", "NativePath", "NativePathExample", "NativePathPosted",
                     "NativeSlice", "NativePathCounts", "NativeCompact", "NativeCompactResult", "NativeFocus",
                     "NativeCompactExample", "NativeInspection", "NativeIntent", "NativeIntentExample",
                     "NativeIntentFocus", "NativeSwapIntent", "NativeBinding", "NativeReview",
                     "NativeReviewExample", "NativeKeyScope", "NativeContinuity", "NativeContinuityExamples",
                     "NativeDirectory", "NativeFinite", "NativeDirectoryExample",
                     "NativeShared", "NativeSharedExample", "NativeSharedOrder",
                     "NativeSharedWallet", "NativeSharedWalletExample",
                     "NativeSeries", "NativeSeriesOrigin", "NativeSeriesProof", "NativeSeriesCursor",
                     "NativeSeriesExample", "NativeSeriesReplay",
                     "NativeLabels", "NativeLabelIssuer", "NativeLabelPrivacy",
                     "NativeLabelTrace", "NativeLabelExample",
                     "NativeDebitCover", "NativePortfolio", "NativePortfolioProof",
                     "NativePortfolioExample", "NativeCredentials", "NativeCredentialPrivacy",
                     "NativeCredentialExample", "NativeCredentialReceipt",
                     "NativePrivateHistory", "NativePrivatePayment", "NativePrivateRelease",
                     "NativePrivateExample", "NativeInlineRelease", "NativeInlineExample",
                     "NativeCurlPayment", "NativeCurlExample", "NativeCurlEvidence",
                     "NativeCurlDelivery", "NativeCurlDispatch",
                     "NativeFundingPeak", "NativeDelegatedPost",
                     "NativeFundingReport", "NativeFundingExample",
                     "NativeFundingView", "NativeFundingPrivacy", "NativeFundingViewExample",
                     "NativeEdPayment", "NativeEdExample", "NativeEdVerify",
                     "NativeHttpBody", "NativeEdChecked",
                     "NativeEdRelease", "NativeEdInlineExample", "NativeEdFileExample",
                     "NativeRequest", "NativeRequestExample",
                     "NativeOperationPaths", "NativeOperation", "NativeOperationAmounts", "NativeOperationOrder",
                     "NativeOperationReplay", "NativeOperationView", "NativeOperationStates",
                     "NativeSignedOperations", "NativeOperationReadings", "NativeOperationExample",
                     "NativeProductScope", "NativeRecalculation", "NativeRecalculationExample",
                     "NativeStateEvidence", "NativeStateExample", "NativeStateCatalog",
                     "NativeWalletMovements", "NativeWalletSelection", "NativeWalletAuthority",
                     "NativeWalletCuts", "NativeWalletLine", "NativeWalletDisclosure",
                     "NativeWalletStatement", "NativeWalletCheck", "NativeWalletCoverage",
                     "NativeWalletBalances", "NativeWalletTotals", "NativeWalletPortfolio",
                     "NativeWalletTwins", "NativeWalletExample", "NativeSourceReview",
                     "NativeSourceTrace", "NativeSourceReplay", "NativeImageIndex", "NativeImageReplay",
                     "NativeImageSeries", "NativeImagePosition", "NativeSignerSource",
                     "NativeImageSigning", "NativeImageSigningExample", "NativeImageRelease",
                     "NativeImageState", "NativeImageWallet", "NativeImageDelivery", "NativeImageReserve",
                     "NativeControl", "NativeControlLeg", "NativeControlReceipt",
                     "NativeControlJournal", "NativeControlAudit",
                     "NativeStatementTicket", "NativeStatementDebit", "NativeStatementReader", "NativePathPayment",
                     "NativeStatementExample", "NativeStatementIdle", "NativeStatementRecovery",
                     "NativeImageIndexExample", "NativeSourceExample",
                     "NativeBranchGroups", "NativeBranchBooks", "NativeBranchCapture",
                     "NativeBranchReplay", "NativeBranchExample", "NativeBranchOrigin",
                     "NativeBranchStream", "NativeBranchAttribution", "NativeBranchStatement",
                     "NativeBranchProof", "NativeBranchStreamExample",
                     "NativeBranchAccess", "NativeBranchAccessExample",
                     "NativeEscrowGuards", "NativeEscrowChain", "NativeEscrowLedger",
                     "NativeEscrowProof", "NativeEscrowAccess", "NativeEscrowExample",
                     "NativeEscrowVisibility",
                     "NativeC10Routing", "NativeC10Handlers", "NativeC10Settlement",
                     "NativeC10Audit", "NativeC10Transaction", "NativeC10Scope",
                     "NativeC10Release", "NativeC10Example", "NativeC10Privacy",
                     "NativeC10PrivacyExample", "NativeC10Charges", "NativeC10Debits",
                     "NativeC10Owners", "NativeC10Protection", "NativeC10ProtectionExample",
                     "NativeC10Verification", "NativeC10VerificationExample",
                     "NativeC10Grants", "NativeC10Identity", "NativeC10Chain",
                     "NativeC10Authority", "NativeC10Live", "NativeC10Selection",
                     "NativeC10Requests", "NativeC10Gate", "NativeC10Journal",
                     "NativeC10Revocation", "NativeC10Deployment", "NativeC10Single",
                     "NativeC10Route", "NativeC10Invocation", "NativeC10Disclosure",
                     "NativeC10AuthorityExample",
                     "NativeC10Address", "NativeC10AddressExample", "NativeC10Lifecycle",
                     "NativeC10Manifest", "NativeC10Registry", "NativeC10Admission",
                     "NativeC10Backed", "NativeC10Registered", "NativeC10Refusal",
                     "NativeC10RegistryExample",
                     "NativeC10Footprint", "NativeC10Noninterference",
                     "NativeC10Completion", "NativeC10CompletionExample", "NativeC10Hook",
                     "NativeC10HookPrivacy", "NativeC10HookExample",
                     "NativeC10Compact", "NativeC10Values",
                     "NativeC10Envelope", "NativeC10Descriptors",
                     "NativeC10StateSchema", "NativeC10StateExample",
                     "NativeC10Projection", "NativeC10Publisher",
                     "NativeC10Fixture", "NativeC10Provenance",
                     "NativeC10Unpublished",
                     "NativeC10Controller", "NativeC10ControllerPrivacy",
                     "NativeC10ControllerExample",
                     "NativeC10Archive",
                     "NativeC10DebitPosition", "NativeC10Consent",
                     "NativeC10Approval", "NativeC10Delegation",
                     "NativeC10DelegationExample", "NativeC10GrantCheck",
                     "NativeC10PaymentExample", "NativeC10EdPublisher",
                     "NativeC10Delegated", "NativeC10Payment",
                     "NativeC10Deposit", "NativeC10PaymentPrivacy",
                     "NativeC10UserSet", "NativeC10User",
                     "NativeC10Batch", "NativeC10Series",
                     "NativeC10Fresh", "NativeC10FreshExample",
                     "NativeC10Output", "NativeC10OutputExample",
                     "NativeC10Package", "NativeC10ByteReceipt", "NativeC10GuestReceipt",
                     "NativeC10JournalReceipt", "NativeC10ArgumentReceipt", "NativeC10ChildReceipt",
                     "NativeC10DeliveryReceipt", "NativeC10RollbackReceipt", "NativeC10ReturnReceipt",
                     "NativeC10PrincipalReceipt",
                     "NativeC10PriceReceipt", "NativeC10HostReceipt",
                     "NativeC10FailureOutput", "NativeC10ReceiptOutput",
                     "NativeC10PrincipalOutput", "NativeC10PrincipalPosition", "NativeC10AccountOutput",
                     "NativeC10Sale", "NativeC10MoveReceipt", "NativeC10Reserve", "NativeC10Hub", "NativeC10Stream",
                     "NativeC10AccountStream", "NativeC10ResponsePrivacy", "NativeC10History",
                     "NativeC10HistoryApproval", "NativeC10Conservation",
                     "NativeC10Issuance", "NativeC10Operations",
                     "NativeC10Funding", "NativeC10Writer", "NativeC10WriterStream",
                     "NativeC10WriterHistory",
                     "NativeC10DlmmRead", "NativeC10DlmmHistory", "NativeC10DlmmReceipt",
                     "NativeAudit"):
            compile_unit(project, unit)
        check_bundle(source, project, env=env)
        if after is not None:
            after(output, env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    native = parser.add_mutually_exclusive_group()
    native.add_argument("--native-lean", type=Path,
                        help="Iroha Lean project, with NativeWallet and NativeOccurrence built on LEAN_PATH")
    native.add_argument("--native-plans", type=Path,
                        help="check only the Iroha-toolchain projection before joint bytecode replay")
    args = parser.parse_args()
    snapshot = Snapshot.read(ROOT)
    nodes = graph(snapshot)
    expected = snapshot.origins()
    reported = imports(nodes)
    local = check_endpoints(snapshot, reported)
    if args.native_lean or args.native_plans:
        check_bundle(native_projection(nodes, expected), args.native_lean or args.native_plans)
        if args.native_plans:
            snapshot.verify_current(ROOT)
            print("Lean checked the Iroha call plans. Joint handler proofs run with bytecode comparison.")
            raise SystemExit(0)
        check_signed_native(signed_native_projection(nodes, expected, snapshot), args.native_lean)
        snapshot.verify_current(ROOT)
        print("Lean checked Iroha handler traces, gross payments, spending limits and ordered permits "
              f"for {len(set().union(*expected.values()))} asset callers")
        raise SystemExit(0)
    routes = asset_routes.references(snapshot, nodes)
    writers = asset_abi.check(snapshot, nodes)
    bindings = asset_bindings.check(snapshot, nodes)
    selectors = asset_maps.check(snapshot, nodes)
    amounts = amount_maps.check(snapshot, nodes)
    source = writer_projection(nodes, expected, routes, snapshot)
    check_bundle(source, ROOT / "formal")
    verify(nodes, expected, reported)
    snapshot.verify_current(ROOT)
    public = sum(n.kind != "private" for n in nodes.values())
    print(f"Checked final balance and supply reads for {local} callers and "
          f"{len(DELEGATED_WRITES)} delegated principal paths.")
    print(f"Lean checked quantity calculations and route legs including {amounts} amount map selectors")
    print(f"Lean matched call sites to source arguments across {bindings} writer functions")
    print(f"Lean checked the source and type of every account and asset slot including {selectors} map selectors")
    print(f"Lean checked argument signatures for {writers} public asset writers")
    print("Lean reconstructed committed operations, principal balances and supply from signed requests and source evidence")
    print("Lean checked the server profile guard for signed principal settlements")
    print("Lean linked journal entries to signer descriptor histories and checked a synthetic DLMM deposit")
    print("Lean checked the conditional link from signer evidence to the same compiled write and operands")
    print("Lean checked signed call outcomes, including empty commits, against the source inventory")
    print("Lean checked a single signed options history across series settlement and shout marks")
    print("Lean matched oracle requests to the mutable Entry methods and parameters of the options factory")
    print("Lean checked every prefix of a combined options review and the remaining receipts and approvals")
    print("Lean checked prediction validity, per-request replay, wallet statements and one-time sale issuance")
    print("Lean linked audited rows to signed source operands for DLMM, n3x and the intent router")
    print("Lean checked exact instruction counts, operation order and quoted swap and tick payments")
    print(f"Lean checked asset access at {public} roots across {len(nodes)} functions")
    print(f"Extracted {sum(ref != '.skip' for ref in routes.values())} writer bodies including helpers")
    print(f"Lean witnessed {sum(map(len, expected.values()))} caller and operation pairs "
          "in the abstract paths and checked supply order and per-call bounds")
    print(f"Lean checked {len(set().union(*expected.values()))} public callers of principal writes")
    print("Lean checked ledger attribution for histories conforming to the public plans")
    print("Lean checked principal amounts at fixed asset scales under the gross mint budget")
    print("Lean reconciled committed balances, supply, registrations and single-use issuance")
    print("Lean checked reconstruction and the original grant at every journal position")
    print("Lean checked conditional signed-call attribution and separate untagged debits")
    print("Lean linked tagged journal operations to credential checks on every signed request fragment")
    print("Lean checked per-account debit reconciliation against exact observed requests")
    print("Lean linked finite limits, signed source replay and cross-profile privacy to checked native payments")
    print("Lean checked estimated browser submissions as possible origins of tagged operations")
    print("Lean checked the conditional loss bound from released HTTP signing messages")
    print("Lean checked the conditional signing origin at each tagged invocation")
    print("Lean checked the alternatives for losses exceeding signed request limits")
    print("Lean checked per-key routing decisions and joint spending limits for the asset plan")
    print("Lean checked spending caps and ordered instruction permits at every accepted history prefix")
    print("Lean checked the manual and native liquidation journals against their transfer roots")
    print("Lean checked vault journals for deposits, redemption requests and claims")
    print("Lean checked the escrow and intent journals against eight transfer roots")
    print(f"Lean checked {sum(map(len, reported.values()))} transitive root/target import pairs")
