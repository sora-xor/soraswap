#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare both compiled close closures with the union of Lean word selections."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import re
from struct import pack, unpack_from

import check_auction_crossing as crossing
import check_auction_dispatch as dispatch
import check_auction_entry as entry
import check_auction_finish as finish
import check_auction_loop as loop
import check_auction_persist as persist
import check_auction_reads as reads
import check_auction_scales as scales
import check_auction_sweep as sweep
from check_asset_access import declarations, permission_tokens
from check_auction_totals import definitions
from check_fill_posting import NAME, iroha_hash, sidecars

MODULES = (dispatch, scales, sweep, finish, loop, reads, entry, crossing, persist)
GRID = loop.MODEL.with_name("AuctionGrid.lean")
STABLE = loop.MODEL.with_name("AuctionStable.lean")
ROOTS = {866: "entry", 2614: "admin"}
# Start word -> exclusive end, frame bytes, name, source byte range.
FUNCTIONS = {
    1: (38, 48, "assert_active_epoch", 4539, 4641),
    69: (124, 64, "assert_order_exists", 4647, 4854),
    160: (207, 48, "asset_scale", 8774, 9000),
    207: (228, 32, "asset_unit", 10139, 10332),
    692: (783, 96, "capacity_for_order", 11306, 11671),
    783: (866, 96, "close_current_epoch", 8127, 8626),
    866: (884, 48, "close_epoch", 27520, 27598),
    884: (994, 128, "close_epoch_impl", 16338, 17269),
    994: (1003, 16, "close_trigger_name", 3567, 3707),
    1003: (1486, 304, "compute_clearing", 13025, 15239),
    2462: (2527, 80, "lot_for_tick", 10487, 10862),
    2614: (2693, 64, "native_epoch_auction_close", 27604, 27977),
    2693: (2750, 48, "order_amount_value", 5183, 5308),
    2750: (2895, 64, "order_crosses_tick", 9742, 10133),
    2895: (2960, 80, "order_epoch_value", 5034, 5177),
    3438: (3611, 64, "persist_current_epoch_state", 7718, 8121),
    3611: (3649, 32, "quantity_distance", 3869, 4039),
    5827: (5851, 32, "tick_price", 8632, 8768),
    5851: (6288, 208, "totals_at_tick", 11677, 13019),
    6288: (6342, 48, "whole_lots", 10868, 11300),
}
INLINED = {"zero_quantity": (3471, 3561), "min_quantity": (3713, 3863),
           "base_capacity_for_bid": (9006, 9301)}
CALLS = {711: 2693, 734: 6288, 751: 5827, 768: 6288, 851: 3438, 875: 884, 897: 1,
         954: 783, 965: 1003, 979: 783, 1034: 160, 1054: 160, 1152: 5851, 1168: 3611,
         1386: 5851, 1420: 3611, 2479: 207, 2486: 5827, 2501: 207, 2634: 994, 2656: 884,
         2672: 994, 2908: 69, 5886: 2462, 6113: 692, 6189: 2895, 6214: 2750}
SHARED_ABORT = {94, 112, 182, 923, 5933, 5984}
# The only words absent from the selected instruction blocks. A second
# state lookup could observe absence only after a successful membership
# test. AuctionStable proves arbitrary substitutions here irrelevant.
EXCLUDED = {
    2922: (0x4600001c,), 2937: (0x46000015,),
    2950: (0x20180010, 0x200a1800, 0x600000f0, 0x20160a00, 0x20130000,
           0x31161300, 0x20151600, 0x4600ffea, 0x34140006, 0x4600ffed),
    6001: (0x4600009f,), 6016: (0x46000098,),
    6160: (0x20080010, 0x200a0800, 0x600000f0, 0x20140a00, 0x200c0000,
           0x31140c00, 0x20151400, 0x4600ff67, 0x3406005c, 0x4600ff6a),
}
FALLBACK = {start+j: word for start, words in EXCLUDED.items() for j, word in enumerate(words)}
CUTS = {(2921, 2922), (2936, 2937), (6000, 6001), (6015, 6016)}
OWNER = {pc: first for first, (end, *_) in FUNCTIONS.items() for pc in range(first, end)}


def descriptor(image: bytes) -> None:
    # CNTR entry record start, name, authority and trailing byte PC.
    for pc, offset, role_offset, target_offset in ((866, 3356, 3415, 3572), (2614, 3581, 3655, 4106)):
        name = FUNCTIONS[pc][2].encode()
        role = ROOTS[pc].capitalize().encode()
        if (not image.startswith(bytes((len(name)+1, len(name))) + name, offset+2)
                or not image.startswith(bytes((len(role)+1, len(role))) + role, role_offset)
                or not image.startswith(pack("<BQ", 8, 4*pc), target_offset)):
            raise ValueError(f"changed auction public descriptor for {name!r}")
    if sha256(image[3356:4115]).hexdigest() != "003421574f543825b553109f84f5f09ce9d5a7a4a768c9cac8418ec5f8bc43c7":
        raise ValueError("changed public close entry records or trigger")
    # The Name fallback is the only literal used solely by excluded words.
    data = NAME + bytes.fromhex("08000000000000002e11bf8def828ebb0207") + b"missing"
    a, b = unpack_from("<QQ", image, loop.DIRECTORY + 16 + 8*92)
    if a >> 56 or image[loop.DIRECTORY+a:loop.DIRECTORY+b%(1 << 56)] != (
            pack(">HBI", 3, 1, len(data)) + data + iroha_hash(data)):
        raise ValueError("changed missing-index fallback Name")


def walk(edges, starts, cuts=()) -> set:
    todo, reached = list(starts), set()
    while todo:
        pc = todo.pop()
        if pc in reached:
            continue
        if pc not in edges:
            raise ValueError(f"missing auction code or declaration at {pc}")
        reached.add(pc)
        todo.extend(dst for dst in edges[pc] if (pc, dst) not in cuts)
    return reached


def control(code: bytes) -> dict[int, tuple[int, ...]]:
    """Follow both branch arms. Calls include the callee and possible continuation."""
    if len(code) != 4*loop.LENGTH:
        raise ValueError("changed auction code size")
    calls, edges, aborts, returns = {}, {}, set(), Counter()
    for pc, owner in OWNER.items():
        word, = unpack_from("<I", code, 4*pc)
        op = word >> 24
        if op == 0x46:
            reg = word >> 16 & 255
            dest = pc + int.from_bytes(code[4*pc:4*pc+2], "little", signed=True)
            if reg == 1 and dest in FUNCTIONS:
                calls[pc] = dest
                edges[pc] = (pc+1, dest)
            elif reg == 0:
                edges[pc] = (dest,)
            else:
                raise ValueError(f"unexpected call register or target at {pc}")
        elif op in (0x40, 0x41):
            edges[pc] = (pc+1, pc + int.from_bytes(code[4*pc:4*pc+1], "little", signed=True))
        elif word == 0x48000100:
            returns[owner] += 1
            edges[pc] = ()
        elif word == 0x60000004:
            if pc != 37:
                raise ValueError(f"unexpected abort at {pc}")
            edges[pc] = ()
        elif op in (1, 15, 32, 35, 48, 49, 52, 53, 96, 98):
            edges[pc] = (pc+1,)
        else:
            raise ValueError(f"unsupported opcode at {pc}")
        for dst in edges[pc]:
            if OWNER.get(dst) == owner or calls.get(pc) == dst:
                continue
            if dst != 32 or word >> 16 != 0x4600:
                raise ValueError(f"unexpected cross-function jump at {pc}")
            aborts.add(pc)
    if calls != CALLS or aborts != SHARED_ABORT or returns != Counter(FUNCTIONS.keys()):
        raise ValueError("changed call, shared abort or return coverage")
    if walk(edges, ROOTS) != OWNER.keys():
        raise ValueError("unreachable word or missing transitive function")
    if walk(edges, ROOTS, CUTS) != OWNER.keys() - FALLBACK.keys():
        raise ValueError("unexpected path into a membership fallback")
    if sha256(repr(sorted(edges.items())).encode()).hexdigest() != (
            "1c0c19704ccdc0336da411c629274f31389fd09e4a481857095df4778e36e6a2"):
        raise ValueError("changed branch destinations or continuations")
    return edges


def source_graph(source: bytes) -> None:
    """Compare multiplicities after expanding just the three inlined helpers."""
    table = declarations(permission_tokens(source.decode()))
    calls = {}
    for name, (_, _, body) in table.items():
        calls[name] = [s for i, s in enumerate(body) if s in table and body[i+1:i+2] == ["("]]
    reached = walk(calls, [FUNCTIONS[pc][2] for pc in ROOTS])
    if reached != {r[2] for r in FUNCTIONS.values()} | INLINED.keys():
        raise ValueError("changed source closure")

    def targets(fn, seen=()):
        for callee in calls[fn]:
            if callee in seen:
                raise ValueError("recursive inlined helper")
            if callee in INLINED:
                yield from targets(callee, (*seen, callee))
            else:
                yield callee

    chunks = []
    for pc, (_, _, name, lo, hi) in FUNCTIONS.items():
        if table[name][:2] != (("kotoage", ROOTS[pc]) if pc in ROOTS else ("private", "initializer")):
            raise ValueError(f"changed authorization or visibility for {name}")
        sites = Counter(FUNCTIONS[dst][2] for caller, dst in CALLS.items() if OWNER[caller] == pc)
        if Counter(targets(name)) != sites:
            raise ValueError(f"changed source callees of {name}")
        chunks.append(source[lo:hi])
    chunks.extend(source[lo:hi] for lo, hi in INLINED.values())
    if sha256(b"".join(chunks)).hexdigest() != "6f6a9b94203b2c6b3fc0e29e99b509149abef68b6e9daab14e5e5ce4044aa0ef":
        raise ValueError("changed reachable auction source bodies")


def locations(budget: list[dict], mapping: list[dict]) -> None:
    indices = set(OWNER)
    for rows, is_budget in ((budget, True), (mapping, False)):
        spans, covered = [], set()
        for r in rows:
            first, end = r["pc_start"], r["pc_end"]
            if first < 0 or first >= end or end > 4*loop.LENGTH or first % 4 or end % 4:
                raise ValueError("invalid auction sidecar range")
            words = set(range(first//4, end//4))
            if not words & indices:
                continue
            if words - indices or words & covered or r["source_path"] != loop.SOURCE:
                raise ValueError("ambiguous auction sidecar range")
            covered |= words
            if is_budget:
                actual = end//4, r["frame_bytes"], r["function_name"], r["byte_start"], r["byte_end"]
                if (FUNCTIONS.get(first//4) != actual or r["bytecode_bytes"] != end-first
                        or r["bytecode_words"] != len(words)):
                    raise ValueError("changed auction callable budget")
            else:
                spans.append(tuple(r[k] for k in ("pc_start", "pc_end", "source_path", "function_name",
                                                   "source_kind", "byte_start", "byte_end")))
        if indices != covered:
            raise ValueError("missing auction sidecar range")
        if not is_budget and sha256(repr(sorted(spans)).encode()).hexdigest() != (
                "8be6b2fe4e2b4d536cdd5b36e2df740cae6c542a072650149f3e380e0fbf4188"):
            raise ValueError("changed auction source attribution")


def selections(blocks: dict[str, dict[str, tuple[int, int]]]) -> None:
    owners = defaultdict(list)
    ranges = []
    for module, selected in blocks.items():
        for label, (pc, count) in selected.items():
            if count <= 0 or pc < 0 or pc + count > loop.LENGTH:
                raise ValueError("invalid auction selection")
            ranges.append((module, label, pc, count))
            for i in range(pc, pc+count):
                owners[i].append((module, label))
    overlaps = {k: sorted(v) for k, v in owners.items() if len(v) > 1}
    if overlaps != {
        1152: [("AuctionLoop", "callSweep"), ("AuctionSweep", "bodyCode")],
        1386: [("AuctionFinish", "midpointWords"), ("AuctionLoop", "callMid")],
    } or owners.keys() != OWNER.keys() - FALLBACK.keys():
        raise ValueError("unexpected auction selection, overlap or missing word")
    if sha256(repr(sorted(ranges)).encode()).hexdigest() != (
            "60fdbf4c627f916201a1d882af951b17900e0c6dc5e3d070248f3394fc158658"):
        raise ValueError("changed word ownership between auction proof modules")


def stable(stable_model: str, grid_model: str) -> None:
    found = re.findall(r"^def fallback : List Nat :=\s*\[([0-9,\s]+)\]$", stable_model, re.M)
    if len(found) != 1 or [int(i) for i in found[0].split(",")] != sorted(FALLBACK):
        raise ValueError("AuctionStable fallback differs from excluded words")
    if sha256(definitions(stable_model).encode()).hexdigest() != (
            "906e9a3e1c3fc771097203740f150181824deb2d348a099439fd2c8795073c63"):
        raise ValueError("changed fallback extension or stability interpretation")
    if sha256(definitions(grid_model).encode()).hexdigest() != (
            "c8af02b429ca47b5d8da6ce51c281c6da3206f74ba1d9e28144b9c158d68a02c"):
        raise ValueError("changed grid interpreter composition")


def check_code(code: bytes) -> None:
    control(code)
    selections({m.MODEL.stem: m.BLOCKS for m in MODULES})
    for pc, w in FALLBACK.items():
        if unpack_from("<I", code, 4*pc)[0] != w:
            raise ValueError(f"changed membership fallback at {pc}")
    for module in MODULES:
        module.fragments(code, module.MODEL.read_text())
    stable(STABLE.read_text(), GRID.read_text())


def check(path: Path = loop.ARTIFACT) -> None:
    artifact = path.read_bytes()
    loop.image(artifact, loop.MODEL.read_text())
    descriptor(artifact)
    source_graph(loop.RETAINED.read_bytes())
    locations(*sidecars(path, artifact))
    check_code(artifact[loop.START:])


if __name__ == "__main__":
    check()
    print("Checked 20 auction callables, 27 calls, 2,067 selected words and 24 stable-read exclusions")
