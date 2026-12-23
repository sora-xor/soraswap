# SPDX-License-Identifier: Apache-2.0
"""Bound all paths through a single C10 activation, including unknown branches."""
from __future__ import annotations

from check_c10 import outgoing
from check_c10_values import ACTIVATIONS, image
from check_code_ranks import Plan, activation_plan


def successors(pc: int, word: int) -> tuple[int, ...]:
    edges = outgoing(pc, word)
    if word >> 19 == (0x46 << 5 | 1) or word >> 24 == 0x4b:
        return (pc+1,)
    return edges


def plan(words: list[int], root: int) -> Plan:
    return activation_plan(words, root, 0x48004000, successors)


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
            f"def rankImage{i} : CodeC10Policy.Loaded := ⟨raw{i},roots{i},certified{i}⟩",
            f"theorem {name} : CodeC10Ranks.Images rankImage{i} (CodeC10Track.selected rankImage{i}) :=",
            f"  {body}",
        ])
    chain = ".nil"
    for proof in reversed(proofs):
        chain = f".cons {proof} ({chain})"
    definitions.append(f"theorem activationRanks : CodeC10Ranks.All compiled := {chain}")
    return "\n".join(definitions), (*names, "activationRanks")
