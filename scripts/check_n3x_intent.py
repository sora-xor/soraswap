#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the three n3x request decoders and their independent approval review.

Reuse the N3xHub token and execution-model comparisons. The snapshot,
identifier mapping, caller identity and native arithmetic remain assumptions.
"""
from __future__ import annotations

from hashlib import sha256

import asset_abi
import check_n3x_execution as execution
from check_exact_pips import single
from check_native_quantities import definitions, statements
from verify_contract_proofs import permission_tokens

FILES = {
    "hub": execution.CONTRACT, "execution": execution.MODEL,
    "model": execution.MODEL.with_name("N3xIntent.lean"), "signatures": asset_abi.OUTPUT,
}
SELECTORS = (("deposit", "deposit_and_mint"), ("burn", "burn_and_redeem"), ("claim", "claim_fees"))


def sources() -> dict[str, str]:
    return {k: path.read_text() for k, path in FILES.items()}


def selectors(s: dict[str, str]) -> None:
    """Use the actual header names and kinds to reconstruct the Lean input readers."""
    words = permission_tokens(s["hub"])
    names = ["def Route.name : Route → String"]
    signatures = ["def Route.signature (r : Route) : Signature :=", "  ⟨r.name, match r with"]
    reader = ["def read (ρ : Resolution n) (t : Ticket) : Route → Option (Input n)"]
    for tag, method in SELECTORS:
        root = "n3x.n3x_hub." + method
        starts = [i+4 for i, tok in enumerate(words) if tok == "kotoage"
                  and words[i:i+4] == ["kotoage", "fn", method, "("]]
        if len(starts) != 1:
            raise ValueError(f"review n3x writer {root}")
        start = starts[0]
        args = asset_abi._parameters(root, words[start:words.index(")", start)])
        row = asset_abi.render({root: args}).split("def all : List Signature := [\n")[1].split("\n]")[0]
        if s["signatures"].count(row) != 1 or s["signatures"].count(f'"{root}"') != 1:
            raise ValueError(f"review n3x ABI for {root}")
        names.append(f'  | .{tag} => "{root}"')
        params = ",".join(f'⟨"{k}",.{asset_abi.KINDS[ty][0]}⟩' for k, ty in args)
        signatures.append(f"    | .{tag} => [{params}]")
        if tag == "deposit":
            reader.append("  | .deposit => do")
            for var, (key, _) in zip("xyz", args, strict=True):
                reader.append(f'    let {var} ← quantity t "{key}"')
            reader.append("    return .deposit x y z")
        elif tag == "burn":
            reader.append(f'  | .burn => do return .burn (← quantity t "{args[0][0]}")')
        else:
            reader.extend(["  | .claim => do", f'    let recipient ← t.args.lookup "{args[0][0]}"',
                           "    return .claimFees (← ρ.account recipient)"])
    signatures[-1] += "⟩"
    if definitions(s["model"], "Route.name Route.signature read") != "\n".join(names + signatures + reader):
        raise ValueError("review n3x method names and arguments")


def reviewed(s: dict[str, str]) -> str:
    model = s["model"]
    return "\n".join((
        single(model, r"^inductive Route\n(?: [^\n]+\n)+"),
        definitions(model, "routes route Snapshot quantity read price review Fields Priced Outcome Settlement"),
        single(model, r"^theorem named [^\n]+ := by"),
        statements(model, "coverage spelling fields priced Priced.payload checked Priced.settled "
                   "Settlement.loss committed rollback"),
        definitions(s["execution"], "collected Invariant charge receipt"),
    ))


REVIEWED = "36527c84ec5b85c0f3f0b514fa514c2b6ec25b219c65415726c190d8fd621bf0"


def check(s: dict[str, str]) -> None:
    execution.check(s["hub"], s["execution"])
    selectors(s)
    if sha256(reviewed(s).encode()).hexdigest() != REVIEWED:
        raise ValueError("review N3xIntent input decoding, quote and settlement declarations")


if __name__ == "__main__":
    check(sources())
    print("Three n3x writer signatures, signed fields and ordered approval checks match reviewed projections")
