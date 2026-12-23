#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind Lean's C10 fill reader to the freshly compiled local DLMM pool."""

from hashlib import sha256
from pathlib import Path
import re
from struct import unpack_from

import c10_header

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "artifacts/compiled/dlmm/dlmm_pool.to"
MODEL = ROOT / "formal/SoraSwap/FillReader.lean"

# Word indices start at the instruction boundary decoded from the image.
# The guard is one signed BGE from 6808 to 6872. JAL x0 at 6871 returns to it.
LENGTH = 8125
CODE_SHA256 = "11c3824c8d31287379d59cf039c6affb56f19d6c3392d223e26bb59f5179205e"
BLOCKS = {"setup": (6802, 4), "guardWords": (6808, 1), "loadWords": (6809, 15),
          "advance": (6867, 2), "back": (6871, 1)}


def fragments(code: bytes, model: str) -> None:
    if len(code) != 4 * LENGTH:
        raise ValueError("wrong C10 pool instruction count")
    model = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.DOTALL)
    for name, (pc, count) in BLOCKS.items():
        ty = "Nat" if name == "back" else "List Nat"
        value = r"0x[0-9a-f]{8}" if name == "back" else r"\[[^\]]+\]"
        found = re.findall(rf"^def {name} : {ty} :=\s*({value})$", model, re.MULTILINE)
        if len(found) != 1:
            raise ValueError(f"missing or ambiguous Lean instruction block {name}")
        tokens = [w.strip() for w in found[0].strip("[]").split(",")]
        if any(not re.fullmatch(r"0x[0-9a-f]{8}", w) for w in tokens):
            raise ValueError(f"noncanonical instruction in {name}")
        words = tuple(int(w, 16) for w in tokens)
        if words != unpack_from(f"<{count}I", code, 4 * pc):
            raise ValueError(f"compiled pool instructions differ at {name} (word {pc})")


def check(artifact: bytes, model: str) -> None:
    _, offset, _ = c10_header.parse(artifact)
    if artifact[6] != 0:
        raise ValueError("expected ordinary C10 pool mode")
    code = artifact[offset:]
    fragments(code, model)
    if sha256(code).hexdigest() != CODE_SHA256:
        raise ValueError("pool instruction stream changed, review fragment placement and context")


if __name__ == "__main__":
    check(ARTIFACT.read_bytes(), MODEL.read_text())
    print(f"Checked {sum(n for _, n in BLOCKS.values())} C10 pool instructions for the DLMM fill reader")
