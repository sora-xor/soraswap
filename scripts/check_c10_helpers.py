# SPDX-License-Identifier: Apache-2.0
"""Propose C10 helper argument captures for the direct-write certificates.

Lean checks the captured words, parameter positions, and all incoming
edges to each region, including return continuations and side paths.
"""
from dataclasses import dataclass
import struct

import c10_header
from check_c10_writes import Site, catalog
from verify_contract_proofs import Images


METHODS = {"move_asset_if_needed", "move_asset", "move_seed",
           "move_settlement_asset", "move_market_collateral"}
LOADS = (0x20da8000, 0x30c6c000, 0x30bec008, 0x304ec010, 0x3046c018)
# Inclusive ranges of out-of-line instructions rejoining the helper.
COLD = {
    "launchpad.liquidity_executor": [(514, 523)],
    "margin.portfolio_margin": [(2057, 2078)],
    "perps.perps_engine": [(8827, 8843)],
}


@dataclass(frozen=True)
class Plan:
    capture: int
    slots: int
    keep: list[tuple[int, int]]
    cold: list[tuple[int, int]]

    def lean(self) -> str:
        return f"⟨{self.capture},{self.slots},{self.keep},{self.cold}⟩"


def plan(owner: str, raw: bytes, sites: list[Site]) -> Plan:
    helpers = [s for s in sites if s.method in METHODS]
    if not helpers:
        return Plan(0, 0, [], [])
    if len(helpers) != 1 or helpers[0].code != 44:
        raise ValueError(f"{owner}: expected one helper transfer")
    _, offset, _ = c10_header.parse(raw)
    words = tuple(w for w, in struct.iter_unpack("<I", raw[offset:]))
    site = helpers[0]
    stop = site.pc - 15 - site.count
    slots = 3 if owner in ("cover.policy_manager", "options.factory") else 4
    loads = LOADS[:slots+1]
    if not 0 <= stop < site.pc < len(words) or words[site.pc] != 0x6000002c:
        raise ValueError(f"{owner}: expected C10 transfer at word {site.pc}")
    capture = next((pc for pc in range(stop-len(loads), -1, -1)
                    if words[pc:pc+len(loads)] == loads), None)
    if capture is None:
        raise ValueError(f"{owner}: missing C10 helper argument loads")
    keep = [(reg, i) for i, reg in enumerate((24, 23, 9, 8)[:slots])]
    if owner == "margin.portfolio_margin":
        keep = keep[1:]
    elif owner == "perps.perps_engine":
        keep = keep[:3]
    return Plan(capture, slots, keep, COLD.get(owner, []))


def certificates(images: Images) -> tuple[str, tuple[str, ...]]:
    """Use the same image declarations and coverage proof as check_c10_writes."""
    book = catalog()
    definitions, names = [], []
    for i, (owner, data) in enumerate(images.files.items()):
        candidate = plan(owner, bytes.fromhex(data["artifact_hex"]), book.get(owner, []))
        definitions.extend([
            f"def capture{i} : CodeC10Helper.Plan := {candidate.lean()}",
            f"theorem helper{i} : CodeC10Helper.check image{i} capture{i} = true := by decide +kernel",
        ])
        names.append(f"helper{i}")
    chain = ".nil"
    for i in reversed(range(len(names))):
        chain = f".cons capture{i} helper{i} ({chain})"
    definitions.extend([
        f"theorem helpers : CodeC10Helper.All compiled := {chain}",
        "theorem verifiedHelpers : CodeC10Helper.Verified compiled := ⟨verifiedWrites, helpers⟩",
    ])
    return "\n".join(definitions), (*names, "helpers", "verifiedHelpers")
