# SPDX-License-Identifier: Apache-2.0
"""Propose decreasing instruction ranks for CodeRanks to check on the images."""
from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass

from check_code_flow import outgoing
from check_code_values import ACTIVATIONS, image


@dataclass(frozen=True)
class Plan:
    first: int
    depth: int
    levels: int
    exit: int

    def lean(self):
        return f"⟨{self.first},{self.depth},{self.levels:#x},{self.exit}⟩"


def plan(words: list[int], root: int) -> Plan:
    def successors(pc, word):
        return (pc+1,) if word >> 16 == 0x4601 else outgoing(pc, word)

    return activation_plan(words, root, 0x48000100, successors)


def activation_plan(words: list[int], root: int, ret: int, successors) -> Plan:
    """Rank by longest path to a terminal, counting the current instruction."""
    remaining, parents, returns = {}, defaultdict(list), []
    visit = [root]
    while visit:
        pc = visit.pop()
        if pc in remaining:
            continue
        if not 0 <= pc < len(words):
            raise ValueError(f"activation at {root} leaves the image at {pc}")
        word = words[pc]
        if word == ret:
            returns.append(pc)
        # Private callees receive distinct frames. Only the continuation
        # is part of this activation. Include both arms of every branch.
        children = successors(pc, word)
        remaining[pc] = len(children)
        for child in children:
            parents[child].append(pc)
            visit.append(child)

    ready = deque(i for i, n in remaining.items() if not n)
    ranks = dict.fromkeys(remaining, 1)
    while ready:
        child = ready.popleft()
        for parent in parents[child]:
            ranks[parent] = max(ranks[parent], ranks[child]+1)
            remaining[parent] -= 1
            if not remaining[parent]:
                ready.append(parent)
    if any(remaining.values()):
        raise ValueError(f"activation at {root} contains a cycle")
    if len(returns) != 1:
        raise ValueError(f"activation at {root} has {len(returns)} distinct return sites")
    if max(ranks.values()) >= 1 << 16:
        raise ValueError(f"activation at {root} exceeds the rank encoding")
    first = min(ranks)
    levels = sum(n << (16*(pc-first)) for pc, n in ranks.items())
    return Plan(first, (max(ranks)-first).bit_length(), levels, returns[0])


def certificates(images):
    definitions, names, proofs = [], [], []
    for i, (owner, data) in enumerate(images.files.items()):
        if owner not in ACTIVATIONS:
            proofs.append(".nil")
            continue
        words, _ = image(bytes.fromhex(data["artifact_hex"]))
        body = ".nil"
        for activation in reversed(ACTIVATIONS[owner]):
            witness = plan(words, activation.entry)
            body = f".cons {witness.lean()} (by decide +kernel) (\n    {body})"
        name = f"ranked{i}"
        names.append(name)
        proofs.append(name)
        definitions.extend([
            f"def rankImage{i} : CodePolicy.Loaded := ⟨raw{i},roots{i},certified{i}⟩",
            f"theorem {name} : CodeRanks.Images rankImage{i} (CodeTrack.selected rankImage{i}) :=",
            f"  {body}",
        ])
    chain = ".nil"
    for proof in reversed(proofs):
        chain = f".cons {proof} ({chain})"
    definitions.append(f"theorem activationRanks : CodeRanks.All compiled := {chain}")
    return "\n".join(definitions), (*names, "activationRanks")
