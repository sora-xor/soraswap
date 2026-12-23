# SPDX-License-Identifier: Apache-2.0
"""Propose C10 direct-write witnesses for the Lean kernel.

The placement catalog and typed expressions are Lean declarations. This
reader needs only counts, source names and PCs to construct the witnesses.
"""

from collections import deque
from dataclasses import dataclass
import re
import struct

import c10_header
import check_asset_access as access
import check_c10 as flow
from verify_contract_proofs import Images, ROOT


@dataclass(frozen=True)
class Site:
    method: str
    ordinal: int
    pc: int
    code: int
    count: int


def catalog() -> dict[str, list[Site]]:
    text = (ROOT / "formal/SoraSwap/CodeC10Catalog.lean").read_text()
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
        if words[pc] == 0x48004000:
            steps = [(stack[0], stack[1:])] if stack else []
        elif words[pc] >> 19 == (0x46 << 5 | 1) or words[pc] >> 24 == 0x4b:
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
    _, offset, methods = c10_header.parse(raw)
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
    seeds = [0] * len(words)
    for site in sites:
        stop = site.pc - widths[site.code]
        first = stop - site.count
        if first < 0 or site.pc - first > 63 or any(distances[first:site.pc+1]):
            raise ValueError(f"{owner}: inconsistent selection span at word {site.pc}")
        seeds[site.pc] = 1 << distinct.index(site.method)
        distances[first:site.pc+1] = range(site.pc - first + 1)
    flags = flow.propagate(edges, seeds)
    targets = {pc: pc for pc, _ in physical}
    paths = [balanced(edges, words, targets, addr // 4) for _, addr in methods]
    rows = ["[" + ",".join(f"({pc},{path})" for pc, path in row.items()) + "]" for row in paths]
    distance = sum(label << (6 * pc) for pc, label in enumerate(distances) if label)
    result = "\n".join([
        f"def image{i} : CodeC10Policy.Loaded := ⟨raw{i},roots{i},certified{i}⟩",
        f"def selection{i} : CodeC10WriteFlow.Marks :=",
        f"  ⟨{distance:#x},{flow.pack(flags):#x},CodeC10Entry.sites image{i}⟩",
        f"def writes{i} : List CodeC10Entry.Paths := [{','.join(rows)}]",
        f"theorem source{i} : CodeC10Entry.Checked image{i} selection{i} :=",
        f"  CodeC10Entry.checked {(len(words) - 1).bit_length()} writes{i} rfl (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
    ])
    return result, sum(map(len, paths))


def extend(source: str, images: Images) -> tuple[str, str]:
    sites = catalog()
    if set(sites) - images.files.keys():
        raise ValueError("C10 source catalog has missing images")
    lines = ["import SoraSwap.CodeC10Entry", source, "open SoraSwap"]
    names = []
    pairs = 0
    for i, (owner, image) in enumerate(images.files.items()):
        text, count = witnesses(owner, bytes.fromhex(image["artifact_hex"]), sites.get(owner, []), i)
        lines.append(text)
        names.append(f"source{i}")
        pairs += count
    chain = " ".join(f".cons {name} (" for name in names) + ".nil" + ")" * len(names)
    lines.extend([
        "theorem directWrites : CodeC10Entry.All compiled :=",
        "  " + chain,
        "theorem verifiedWrites : CodeC10Entry.Verified compiled :=",
        "  CodeC10Entry.verified directWrites (by decide +kernel)",
        access.theorem_audit((*names, "directWrites", "verifiedWrites")),
    ])
    count = sum(map(len, sites.values()))
    return "\n".join(lines), (f"Lean checked {count} direct C10 writes and {pairs} call-stack paths "
                               "from public entries through selection and publication.")
