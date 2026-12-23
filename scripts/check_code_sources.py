# SPDX-License-Identifier: Apache-2.0
"""Give Lean paths to each direct write and distances to operand selection.

The reviewed catalog is a Lean input. This reader uses only site locations
and selection lengths for proposing witnesses. The kernel separately
checks expressions, bytecode, coverage and every positive and negative path.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import re
import struct
import tomllib

import asset_bindings
import check_asset_access as access
import check_code_flow as flow
import check_code_ranks
import check_code_values
import check_swap_router
import code_header
from verify_contract_proofs import Images, ROOT, Snapshot, permission_tokens


def source_aliases(snapshot: Snapshot) -> None:
    """Require the source names interpreted by CodeUser and CodeSwap."""
    contracts = tomllib.loads(snapshot.manifest.decode())["contracts"]
    for owner, alias, writers in (
        ("n3x.n3x_hub", "user", ("burn_and_redeem", "deposit_and_mint")),
        ("dlmm.dlmm_router", "trader", ("route_swap_impl",)),
    ):
        files = [ROOT / c["source"] for c in contracts if c["name"] == owner]
        if len(files) != 1 or files[0] not in snapshot.sources:
            raise ValueError(f"{owner}: expected one reviewed alias source")
        words = permission_tokens(snapshot.sources[files[0]].decode())
        table = access.declarations(words)
        for writer in writers:
            name = f"{owner}.{writer}"
            if writer not in table:
                raise ValueError(f"{name}: missing authority alias writer")
            kind, _, body = table[writer]
            start = next(i+3 for i, t in enumerate(words) if t == "fn" and words[i+1] == writer)
            params = asset_bindings._params(name, words[start:words.index(")", start)], kind == "private")
            if asset_bindings._aliases(name, params, body) != [alias] or body.count(alias) < 2:
                raise ValueError(f"{name}: expected immutable authority alias {alias}")
            if writer == "route_swap_impl":
                # Both tokenized branches bind the named pool result directly
                # to amount_out, pay it to trader and return that same value.
                expected = permission_tokens(
                    "validate_route_input(amount_in, input_is_base); let trader = context::authority(); "
                    "if input_is_base == 1 {" + check_swap_router.branch("BaseAsset", "QuoteAsset", "base")
                    + "}" + check_swap_router.branch("QuoteAsset", "BaseAsset", "quote"))
                if body != expected:
                    raise ValueError(f"{name}: review the two pool result bindings and payments")


@dataclass(frozen=True)
class Site:
    method: str
    ordinal: int
    pc: int
    code: int
    count: int


def catalog() -> dict[str, list[Site]]:
    text = (ROOT / "formal/SoraSwap/CodeCatalog.lean").read_text()
    ops = {"transfer": 44, "mint": 34, "burn": 35, "register": 32}
    data = {}
    for owner, method, ordinal, pc, op, n in re.findall(
            r'^  ⟨"([\w.]+)","(\w+)",(\d+),(\d+),\.(\w+),(\d+),$', text, re.M):
        if op not in ops:
            raise ValueError(f"{owner}.{method}: unknown direct operation")
        data.setdefault(owner, []).append(Site(method, int(ordinal), int(pc), ops[op], int(n)))
    return data


def balanced(edges: list[tuple[int, ...]], words: list[int], targets: dict[int, int],
             start: int) -> dict[int, list[int]]:
    """Search only for sites present in the conservative graph.

    Enter every private call and pop its own continuation. Bound the
    search on recursive input and fail closed on any missing witness.
    """
    needed = flow.witnesses(edges, targets, start)
    initial = (start, ())
    prior = {initial: None}
    work = deque([initial])
    found = {}
    while work and len(found) < len(needed):
        current = work.popleft()
        pc, stack = current
        key = targets.get(pc)
        if key is not None and key not in found:
            end = current
            history = []
            while end != initial:
                history.append(end[0])
                end = prior[end]
            found[key] = history[::-1]
        if words[pc] == 0x48000100:
            steps = [(stack[0], stack[1:])] if stack else []
        elif words[pc] >> 16 == 0x4601:
            steps = [(edges[pc][0], (pc + 1, *stack))]
        else:
            steps = [(dest, stack) for dest in edges[pc]]
        for step in steps:
            if step not in prior:
                if len(prior) >= 100_000 or len(step[1]) > 64:
                    raise ValueError("private call stack search exceeds reviewed limits")
                prior[step] = current
                work.append(step)
    if found.keys() != needed.keys():
        raise ValueError(f"no call stack witness from {start} to {sorted(needed.keys() - found.keys())}")
    return found


def witnesses(owner: str, raw: bytes, sites: list[Site], i: int) -> tuple[str, int]:
    _, offset, methods = code_header.parse(raw)
    words = [w for w, in struct.iter_unpack("<I", raw[offset:])]
    edges = [flow.outgoing(j, w) for j, w in enumerate(words)]
    distinct = list(dict.fromkeys(site.method for site in sites))
    if len(distinct) > 4:
        raise ValueError(f"{owner}: direct writer labels exceed four bits")
    widths = {44: 15, 34: 9, 35: 9, 32: 13}
    physical = [(pc, op) for pc, w in enumerate(words) if (op := flow.service(w)) in widths]
    if physical != sorted((s.pc, s.code) for s in sites):
        raise ValueError(f"{owner}: reviewed write PCs do not match the physical instructions")
    distances = [0] * len(words)
    nested = [j for j, w in enumerate(words) if flow.service(w) == 169]
    seeds = [16 if flow.service(w) == 169 else 0 for w in words]
    for site in sites:
        stop = site.pc - widths[site.code]
        first = stop - site.count
        if first < 0 or site.count > 31 or any(distances[first:stop+1]):
            raise ValueError(f"{owner}: inconsistent selection span at word {site.pc}")
        seeds[site.pc] = 1 << distinct.index(site.method)
        distances[first:stop+1] = range(site.count + 1)
    flags = flow.propagate(edges, seeds)
    targets = {pc: pc for pc, _ in physical}
    paths = [balanced(edges, words, targets, addr // 4) for _, addr in methods]
    rows = ["[" + ",".join(f"({pc},{path})" for pc, path in row.items()) + "]" for row in paths]
    children = f"group{i}.marks.sites.map (fun s => {{s with flag := 16}})" if nested else "[]"
    result = "\n".join([
        f"def selection{i} : CodePassage.Marks := ⟨{flow.pack(distances):#x},{flow.pack(flags):#x},{children}⟩",
        f"def writes{i} : List CodeEntry.Paths := [{','.join(rows)}]",
        f"theorem source{i} : CodeEntry.Checked ⟨raw{i},roots{i},certified{i}⟩ selection{i} :=",
        f"  CodeEntry.checked {(len(words) - 1).bit_length()} writes{i} (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
    ])
    return result, sum(map(len, paths))


def entries(images: Images) -> tuple[str, int]:
    book = catalog()
    if set(book) - images.files.keys():
        raise ValueError("missing compiled owner of a source write")
    source = []
    count = 0
    for i, (owner, image) in enumerate(images.files.items()):
        group, n = witnesses(owner, bytes.fromhex(image["artifact_hex"]), book.get(owner, []), i)
        source.append(group)
        count += n
    chain = ".nil"
    for i in reversed(range(len(source))):
        chain = f".cons source{i} ({chain})"
    return "\n".join([*source, f"theorem sourceRows : CodeEntry.All compiled := {chain}"]), count


def helpers(images: Images) -> str:
    # The declaration/argument check requires an exact kept slot for
    # every verbatim parameter. The intervals include side paths that
    # rejoin before selection, including the checked-quantity branch.
    spans = {
        "launchpad.liquidity_executor": [(521, 530)],
        "margin.portfolio_margin": [(2197, 2218)],
        "perps.perps_engine": [(9235, 9251)],
    }
    book = catalog()
    chain = ".nil"
    for owner, image in reversed(images.files.items()):
        slots, capture, keep = 0, 0, []
        for s in book.get(owner, []):
            if s.method not in {"move_asset_if_needed", "move_asset", "move_seed",
                                "move_settlement_asset", "move_market_collateral"}:
                continue
            raw = bytes.fromhex(image["artifact_hex"])
            _, offset, _ = code_header.parse(raw)
            words = [w for w, in struct.iter_unpack("<I", raw[offset:])]
            slots = 3 if owner in ("cover.policy_manager", "options.factory") else 4
            loads = [0x201b0a00, 0x30181b00, 0x30171b08, 0x30091b10, 0x30081b18][:slots+1]
            stop = s.pc - 15 - s.count
            starts = [i for i in range(stop) if words[i:i+len(loads)] == loads]
            if not starts:
                raise ValueError(f"{owner}: missing helper argument loads")
            capture = starts[-1]
            keep = [(r, k) for k, r in enumerate((24, 23, 9, 8)[:slots])]
            if owner == "margin.portfolio_margin":
                keep = keep[1:]
            elif owner == "perps.perps_engine":
                keep = keep[:3]
        plan = f"⟨{capture},{slots},{keep},{spans.get(owner, [])}⟩"
        chain = f".cons {plan} (by decide +kernel) (\n  {chain})"
    return "theorem helpers : CodeHelper.All compiled :=\n  " + chain


# Bound the kernel's reduction cache to one helper image at a time.
# Lean checks coverage against CodeMoveSpec.kinds, including order.
MOVES = ("auction", "bridge", "cover", "pool", "hooks", "escrow", "farm", "intents",
         "seed", "sale", "margin", "operators", "options", "perps", "referral")


def move_certificates() -> tuple[str, tuple[str, ...]]:
    names = tuple(f"move{k.capitalize()}" for k in MOVES)
    proofs = [
        f"theorem {name} : CodeMoveImage.scan compiled .{k} = true := by decide +kernel"
        for name, k in zip(names, MOVES)
    ]
    proofs.extend([
        "theorem movePrograms : CodeMoveImage.Bundle compiled := by",
        "  apply CodeMoveImage.bundled",
        "  simp only [CodeMoveSpec.kinds, List.all_cons, List.all_nil, " + ", ".join(names) + "]",
        "  rfl",
    ])
    return "\n".join(proofs), names


def extend(source: str, images: Images, snapshot: Snapshot,
           nodes: dict[str, access.Function]) -> tuple[str, str]:
    asset_bindings.check(snapshot, nodes)
    source_aliases(snapshot)
    rows, pairs = entries(images)
    data, checked = check_code_values.certificates(images)
    ranks, ranked = check_code_ranks.certificates(images)
    moves, programs = move_certificates()
    names = tuple(f"source{i}" for i in range(len(images.files)))
    source = "\n".join([
        "import SoraSwap.CodeInventory",
        "import SoraSwap.CodeBasketTable",
        "import SoraSwap.CodeRouteBundle",
        "import SoraSwap.CodeBinImage",
        "import SoraSwap.CodePoolBundle",
        "import SoraSwap.CodeMoveImage",
        "import SoraSwap.CodeVaultImage",
        "import SoraSwap.CodeRwaViews",
        "import SoraSwap.CodeBridgeImage",
        "import SoraSwap.CodeBridgeRetirement",
        "import SoraSwap.CodeEscrowInit",
        "import SoraSwap.CodeIntentImage",
        "import SoraSwap.CodeReferralImage",
        "import SoraSwap.CodeOperatorImage",
        "import SoraSwap.CodeFarmImage",
        "import SoraSwap.CodeCoverImage",
        "import SoraSwap.CodeSeedLink",
        "import SoraSwap.CodeMarginImage",
        source, rows, helpers(images), data, ranks,
        "theorem typedValues : CodeData.All compiled := CodeData.verified (by decide +kernel)",
        "theorem saleInputs : CodeSale.All compiled := CodeSale.verified (by decide +kernel)",
        "theorem selectedWrites : CodeOrigins.Result compiled bundle CodeDigest.hash receivers :=",
        "  CodeOrigins.verified assetCalls physicalSites sourceRows helpers (by decide +kernel)",
        "theorem routerSwaps : CodeSwap.All compiled CodeDigest.hash receivers :=",
        "  CodeSwap.verified selectedWrites physicalSites (by decide +kernel)",
        "theorem userAliases : CodeUser.All compiled := CodeUser.verified (by decide +kernel)",
        "theorem privateReturns : CodeReturns.All compiled := CodeReturns.verified (by decide +kernel)",
        "theorem computedHelpers : CodeComputed.All compiled := CodeComputed.verified (by decide +kernel)",
        "theorem classifiedWrites : CodeInventory.All compiled bundle CodeDigest.hash receivers :=",
        "  CodeInventory.verified selectedWrites userAliases privateReturns routerSwaps computedHelpers",
        "    saleInputs earlierValues reachableValues typedValues activationRanks",
        "theorem quoteCalls : CodeQuoteCalls.All compiled :=",
        "  CodeQuoteCalls.verified earlierValues reachableValues activationRanks (by decide +kernel)",
        "theorem quoteLiterals : CodeQuoteLiterals.All compiled := CodeQuoteLiterals.verified (by decide +kernel)",
        "theorem quotePrograms : CodeQuoteTable.All compiled := CodeQuoteTable.verified (by decide +kernel)",
        "theorem quoteBinding : CodeQuoteBinding.Bundle compiled :=",
        "  CodeQuoteBinding.bundle selectedWrites.source quotePrograms quoteLiterals quoteCalls",
        "    earlierValues typedValues activationRanks (by decide +kernel)",
        "theorem basketFields : CodeBasketFields.All compiled := CodeBasketFields.verified (by decide +kernel)",
        "theorem basketPrograms : CodeBasketTable.Bundle compiled :=",
        "  CodeBasketTable.verified quoteBinding basketFields (by decide +kernel)",
        "theorem routePrograms : CodeRouteTable.All compiled CodeDigest.hash receivers :=",
        "  CodeRouteTable.verified physicalSites routerSwaps (by decide +kernel)",
        "theorem routeRecords : CodeRouteRecord.All compiled := CodeRouteRecord.verified (by decide +kernel)",
        "theorem routeMirrors : CodeRouteMirror.All compiled := CodeRouteMirror.verified (by decide +kernel)",
        "theorem routeControls : CodeRouteControl.All compiled CodeDigest.hash receivers :=",
        "  CodeRouteControl.verified physicalSites (by decide +kernel)",
        "theorem routeBundle : CodeRouteBundle.Bundle compiled bundle CodeDigest.hash receivers :=",
        "  CodeRouteBundle.verified routePrograms routeRecords routeMirrors routeControls (by decide +kernel)",
        "theorem binPrograms : CodeBinBundle.Bundle compiled bundle :=",
        "  CodeBinBundle.verified routeBundle (by decide +kernel) (by decide +kernel)",
        "theorem binCorrect : CodeBinImage.Verified compiled bundle := CodeBinImage.verified binPrograms",
        "theorem poolErrors : compiled.all CodePoolBundle.errors = true := by decide +kernel",
        "theorem poolPrograms : CodePoolBundle.Bundle compiled bundle :=",
        "  CodePoolBundle.verified (by decide +kernel) poolErrors (by decide +kernel) (by decide +kernel)",
        moves,
        "theorem vaultPrograms : CodeVaultImage.Bundle compiled bundle :=",
        "  CodeVaultImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem rwaPrograms : CodeRwaImage.Bundle compiled bundle :=",
        "  CodeRwaImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem rwaViews : CodeRwaViews.Bundle compiled bundle :=",
        "  CodeRwaViews.verified rwaPrograms (by decide +kernel) (by decide +kernel)",
        "theorem bridgePrograms : CodeBridgeImage.Bundle compiled bundle :=",
        "  CodeBridgeImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem bridgeRetirements : CodeBridgeRetirement.Certified compiled :=",
        "  CodeBridgeRetirement.verified bridgePrograms",
        "theorem escrowPrograms : CodeEscrowImage.Bundle compiled bundle :=",
        "  CodeEscrowImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem escrowSetup : CodeEscrowInit.Bundle compiled :=",
        "  CodeEscrowInit.verified escrowPrograms (by decide +kernel)",
        "theorem intentPrograms : CodeIntentImage.Bundle compiled bundle :=",
        "  CodeIntentImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem referralPrograms : CodeReferralImage.Bundle compiled bundle :=",
        "  CodeReferralImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem operatorPrograms : CodeOperatorImage.Bundle compiled bundle :=",
        "  CodeOperatorImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem farmPrograms : CodeFarmImage.Bundle compiled bundle :=",
        "  CodeFarmImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem coverPrograms : CodeCoverImage.Bundle compiled bundle :=",
        "  CodeCoverImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem seedPrograms : CodeSeedImage.Bundle compiled bundle :=",
        "  CodeSeedImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "theorem seedTargets : CodeSeedLink.Bundle compiled bundle receivers :=",
        "  CodeSeedLink.verified seedPrograms poolPrograms callTargets (by decide +kernel)",
        "theorem marginPrograms : CodeMarginImage.Bundle compiled bundle :=",
        "  CodeMarginImage.verified (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        access.theorem_audit((*programs, "movePrograms", "vaultPrograms", "rwaPrograms", "rwaViews",
                              "bridgePrograms", "bridgeRetirements", "escrowPrograms", "escrowSetup", "intentPrograms",
                              "referralPrograms", "operatorPrograms", "farmPrograms", "coverPrograms", "seedPrograms", "seedTargets", "marginPrograms",
                              "poolErrors", "poolPrograms", "binPrograms", "binCorrect",
                              "routePrograms", "routeRecords", "routeMirrors", "routeControls", "routeBundle",
                              "basketFields", "basketPrograms",
                              "quoteCalls", "quoteLiterals", "quotePrograms", "quoteBinding",
                              *names, *checked, *ranked, "typedValues", "saleInputs", "classifiedWrites",
                              "sourceRows", "helpers", "selectedWrites",
                              "routerSwaps", "userAliases", "privateReturns", "computedHelpers")),
    ])
    return source, (f"Lean matched all source writes to physical instructions, checked {pairs} "
                    "public entrypoint paths to these writes and verified operand selection, "
                    "authority aliases, N3x save and reload paths, computed helper paths, both router swap sequences, "
                    "sale issuance, typed operand paths, DLMM routes, controls, history and single-bin quotes, "
                    "DLMM pool entrypoints, planner instruction ranges and arithmetic fragments, fill posting and fee helpers, "
                    "private transfer helpers, vault principal methods, all RWA writers, errors and read-only methods, bridge asset methods, conditional escrow writers and views, "
                    "intent router and referral registry entrypoints, operator registry entrypoints, farm and cover entrypoints, launchpad executor entrypoints and pool bindings, portfolio margin entrypoints, and N3x quote and settlement programs "
                    "under the activation model.")
