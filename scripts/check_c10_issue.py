# SPDX-License-Identifier: Apache-2.0
"""Supply the launchpad registration and mint proofs with sparse C10 facts."""
from __future__ import annotations

import check_c10_values as values
from check_c10_ranks import plan
from verify_contract_proofs import Images

OWNER = "launchpad.sale_factory"
CREATE = values.Activation(3995, (), {4087: (9, 23), 4101: (9, 6)})


def certificates(images: Images) -> tuple[str, tuple[str, ...]]:
    if OWNER not in images.files:
        raise ValueError("missing launchpad sale factory")
    i = list(images.files).index(OWNER)
    words, constants = values.image(bytes.fromhex(images.files[OWNER]["artifact_hex"]))
    tree = values.infer(words, constants, CREATE, {})
    rank = plan(words, CREATE.entry)
    path = values.witness(words, constants, values.entry_pc(words, CREATE), {}, 4101)
    lines = [
        values.tree("launchFacts", tree),
        f"def launchRank : CodeRanks.Plan := {rank.lean()}",
        f"def launchPath : List Nat := {path}",
        f"theorem launchIssue : CodeC10Issue.Verified image{i} :=",
        "  CodeC10Issue.verified (t := launchFacts) (p := launchRank) (path := launchPath)",
        "    (by decide +kernel)",
        "theorem registeredAsset : ∃ x ∈ compiled, CodeC10Issue.Verified x :=",
        f"  ⟨image{i}, {'.tail _ (' * i}.head _{')' * i}, launchIssue⟩",
    ]
    return "\n".join(lines), ("launchIssue", "registeredAsset")
