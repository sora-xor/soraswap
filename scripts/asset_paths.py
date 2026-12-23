# SPDX-License-Identifier: Apache-2.0
"""Ordered principal actions in this repository's reviewed Kotodama subset.

Guards and values are abstract. A choice can take either arm, and calls
without principal effects are omitted. The accepted language is therefore
an overapproximation of successful traces. Reject unreviewed placements
of writes and of calls to writers instead of guessing evaluation order.
"""
from __future__ import annotations

from dataclasses import dataclass
import re
import tomllib
from typing import TYPE_CHECKING

from verify_contract_proofs import DELEGATIONS, ROOT, WRITES, Snapshot, permission_tokens

if TYPE_CHECKING:
    from check_asset_access import Function


@dataclass(frozen=True)
class Path:
    """call/write carry a name, loop/upto carry an iteration count or cap."""

    kind: str
    value: str | int | None = None
    children: tuple[Path, ...] = ()


SKIP = Path("skip")


def _seq(*items: Path) -> Path:
    parts = tuple(child for item in items if item != SKIP
                  for child in (item.children if item.kind == "seq" else (item,)))
    if not parts:
        return SKIP
    return parts[0] if len(parts) == 1 else Path("seq", children=parts)


def _leaves(path: Path, kind: str):
    if path.kind == kind:
        yield path.value
    for child in path.children:
        yield from _leaves(child, kind)


def _writers(nodes: dict[str, Function]) -> set[str]:
    """Check every edge, even below a private helper or a known direct writer."""
    active = set()
    effects = {}

    def visit(name):
        if name in effects:
            return effects[name]
        if name in active or name not in nodes:
            raise ValueError(f"unknown or recursive call {name}")
        active.add(name)
        writes = bool(nodes[name].direct)
        for child in nodes[name].calls:
            writes |= visit(child)
            if (name.rpartition(".")[0] != child.rpartition(".")[0]
                    and nodes[child].kind not in ("kotoage", "view")):
                raise ValueError(f"{name}: nonpublic import {child}")
        active.remove(name)
        effects[name] = writes
        return writes

    return {name for name in nodes if visit(name)}


# The bound belongs to the returned list type. Require the reviewed
# producer, argument binding and projection immediately before each loop.
_SCAN = "fn begin_liquidation_scan(int market_id, int limit) -> List<int, 4>"
_LISTS = {
    "perps.perps_engine.native_lifecycle_tick": (
        "for position_id in candidates", 4, _SCAN,
        "let candidates = begin_liquidation_scan(market_id: market_id, limit: PerpsLifecycleMaxItems);"),
    "perps.perps_engine.run_liquidation_pass": (
        "for position_id in candidates", 4, _SCAN,
        "let candidates = begin_liquidation_scan(market_id: market_id, limit: max_positions);"),
    "dlmm.dlmm_pool.swap_direction": (
        "for fill in plan.2", 64,
        "fn swap_plan(quantity _ amount_in, quantity _ min_out, int _ require_full_fill, int _ base_input)"
        " -> (quantity, quantity, List<(int, quantity, quantity, quantity), 64>)",
        "let plan = swap_plan(amount_in, min_out, require_full_fill, base_input); var last_traded = ActiveBin;"),
}


def _sites(name: str, body: list[str], node: Function, writers: set[str]) -> dict[int, tuple[int, Path]]:
    """Index each action by its first token and record the opening '('.

    Compare the full lexical inventory before discarding calls to nonwriters.
    The graph lists writes and calls separately, so interleaving must come
    from the body itself.
    """
    from check_asset_access import SYNTAX

    contract = name.rpartition(".")[0]
    sites = {}
    calls = []
    imported_names = set()
    direct = []
    for i, token in enumerate(body):
        if (f"{contract}.{token}" in writers and i not in imported_names
                and (body[i+1:i+2] != ["("] or (i and body[i-1] in (".", "::")))
                and body[max(0, i-4):i] != ["ledger", "::", "asset", "::"]):
            raise ValueError(f"{name}: unsupported reference to writer {token}")
        if body[i:i+4] == ["ledger", "::", "asset", "::"]:
            if body[i+5:i+6] != ["("]:
                raise ValueError(f"{name}: malformed asset call")
            op = body[i+4]
            if op in WRITES:
                direct.append(op)
                sites[i] = (i+5, Path("write", op))
            elif op not in ("balance", "total_supply"):
                raise ValueError(f"{name}: unreviewed asset operation {op}")
        if body[i:i+2] == ["::", "at"]:
            dispatch = DELEGATIONS.get(contract)
            if (not dispatch or i == 0 or body[i-1:i+8] !=
                    [dispatch.alias, "::", "at", "(", "address", ":", dispatch.target, ")", "."]
                    or body[i+9:i+10] != ["("]):
                raise ValueError(f"{name}: unsupported external dispatch")
            target = f"{dispatch.callee}.{body[i+8]}"
            start, opening = i-1, i+9
            imported_names.add(i+8)
        elif (token == "(" and i and re.fullmatch(r"\w+", body[i-1])
              and (i == 1 or body[i-2] not in (".", "::")) and body[i-1] not in SYNTAX):
            target = f"{contract}.{body[i-1]}"
            start, opening = i-1, i
        else:
            continue
        calls.append(target)
        if target in writers:
            sites[start] = (opening, Path("call", target))
    if calls != node.calls or direct != node.direct:
        raise ValueError(f"{name}: action inventory differs from access graph")
    return sites


class _Body:
    """Parse control flow only. Expressions are opaque unless they call a writer."""

    def __init__(self, name: str, words: list[str], body: list[str], sites: dict[int, tuple[int, Path]]):
        self.name, self.words, self.body, self.sites = name, words, body, sites
        stack = []
        self.close = {}
        pairs = {")": "(", "]": "[", "}": "{"}
        for i, word in enumerate(body):
            if word in ("(", "[", "{"):
                stack.append(i)
            elif word in pairs:
                if not stack or body[stack[-1]] != pairs[word]:
                    raise ValueError(f"{name}: unmatched {word}")
                self.close[stack.pop()] = i
        if stack:
            raise ValueError(f"{name}: unfinished action body")

    def until(self, i: int, stop: str) -> int:
        while i < len(self.body) and self.body[i] != stop:
            if self.body[i] in (";", "{", "}"):
                raise ValueError(f"{self.name}: expected {stop} near token {i}")
            i = self.close.get(i, i) + 1
        if i == len(self.body):
            raise ValueError(f"{self.name}: missing {stop}")
        return i

    def expression(self, i: int, end: int, returning: bool = False) -> Path:
        words = self.body[i:end]
        if not words:
            if returning:
                return SKIP
            raise ValueError(f"{self.name}: empty statement")
        if any(w in ("if", "else", "for", "while", "loop", "break", "continue", "return",
                     "throw", "abort", "fail", "panic", "defer", "yield", ";") for w in words):
            raise ValueError(f"{self.name}: unsupported control expression")
        sites = [j for j in range(i, end) if j in self.sites]
        if "require" in words:
            if (words[:2] != ["require", "("] or self.close[i+1] != end-1 or sites
                    or returning or words.count("require") != 1):
                raise ValueError(f"{self.name}: unsupported guard expression")
            guard, limit = i+2, end-1
            while guard < limit and self.body[guard] == "(" and self.body[self.close[guard]+1] in (",", ")"):
                limit = self.close[guard]
                guard += 1
            if self.body[guard] == "false" and self.body[guard+1] in (",", ")"):
                return Path("reject")
        if not sites:
            return SKIP
        if len(sites) != 1:
            raise ValueError(f"{self.name}: multiple principal calls in one expression")
        start = sites[0]
        opening, action = self.sites[start]
        prefix = self.body[i:start]
        # Current writer expressions are standalone, returned directly,
        # or bound eagerly. TWAMM adds a single call's result to a counter.
        def ident(x):
            return bool(re.fullmatch(r"[A-Za-z_]\w*", x))

        bound = ((len(prefix) == 2 and ident(prefix[0]) and prefix[1] == "=") or
                 (len(prefix) == 3 and prefix[0] in ("let", "var") and ident(prefix[1]) and prefix[2] == "=") or
                 (len(prefix) == 4 and ident(prefix[0]) and prefix[1:] == ["=", prefix[0], "+"]))
        if (self.close[opening] != end-1 or (prefix and (not bound or returning))
                or (action.kind == "write" and (prefix or returning))):
            raise ValueError(f"{self.name}: unsupported principal expression near {start}")
        return action

    def arm(self, start: int, depth: int) -> tuple[Path, int]:
        brace = self.until(start+1, "{")
        if brace == start+1 or any(j in self.sites for j in range(start+1, brace)):
            raise ValueError(f"{self.name}: unsupported branch condition")
        if self.expression(start+1, brace) != SKIP:
            raise ValueError(f"{self.name}: control in branch condition")
        yes = self.block(brace+1, self.close[brace], depth)
        i = self.close[brace]+1
        no = SKIP
        if self.body[i:i+1] == ["else"]:
            if self.body[i+1:i+2] == ["if"]:
                no, i = self.arm(i+1, depth)
            elif self.body[i+1:i+2] == ["{"]:
                no = self.block(i+2, self.close[i+1], depth)
                i = self.close[i+1]+1
            else:
                raise ValueError(f"{self.name}: unsupported else")
        return (SKIP if yes == no == SKIP else Path("choice", children=(yes, no))), i

    def loop(self, start: int, depth: int) -> tuple[Path, int]:
        brace = self.until(start+1, "{")
        head = self.body[start:brace]
        if (len(head) < 4 or head[2] != "in" or not re.fullmatch(r"[A-Za-z_]\w*", head[1])
                or any(j in self.sites for j in range(start, brace))):
            raise ValueError(f"{self.name}: unsupported loop header")
        if head[3:5] == ["range", "("]:
            if (not re.fullmatch(r"[0-9]+(?:_[0-9]+)*", head[5]) or head[6:7] != [")"]
                    or (len(head) > 7 and (head[7:9] != ["invariant", "("]
                                         or self.close[start+8] != brace-1))):
                raise ValueError(f"{self.name}: unsupported range or invariant")
            kind, count = "loop", int(head[5])
        else:
            if self.name not in _LISTS:
                raise ValueError(f"{self.name}: unreviewed list loop")
            pattern, count, signature, call = _LISTS[self.name]
            sig, binding = permission_tokens(signature), permission_tokens(call)
            if (head != permission_tokens(pattern) or self.body[max(0, start-len(binding)):start] != binding
                    or not any(self.words[j:j+len(sig)] == sig and self.words[j+len(sig)] in ("{", "ensures")
                               for j, word in enumerate(self.words) if word == "fn")):
                raise ValueError(f"{self.name}: changed list producer, binding or return type")
            kind = "upto"
        nested = self.block(brace+1, self.close[brace], depth+1)
        return Path(kind, count, (nested,)), self.close[brace]+1

    def block(self, i: int, end: int, depth: int = 0) -> Path:
        parts = []
        while i < end:
            head = self.body[i]
            if head == "if":
                part, i = self.arm(i, depth)
            elif head == "for":
                part, i = self.loop(i, depth)
            elif head == "break":
                if not depth or self.body[i+1:i+2] != [";"]:
                    raise ValueError(f"{self.name}: invalid break")
                part, i = Path("break"), i+2
            else:
                stop = self.until(i, ";")
                returning = head == "return"
                part = self.expression(i+int(returning), stop, returning)
                if returning:
                    part = _seq(part, Path("return"))
                i = stop+1
            parts.append(part)
        return _seq(*parts)


def paths(snapshot: Snapshot, nodes: dict[str, Function]) -> dict[str, Path]:
    """Use the exact source bytes and reviewed access graph from the same snapshot."""
    from check_asset_access import declarations

    writers = _writers(nodes)
    result = {}
    for contract in tomllib.loads(snapshot.manifest.decode())["contracts"]:
        words = permission_tokens(snapshot.sources[ROOT / contract["source"]].decode())
        for fn, (kind, role, body) in declarations(words).items():
            name = f"{contract['name']}.{fn}"
            if name in result or name not in nodes or (kind, role) != (nodes[name].kind, nodes[name].role):
                raise ValueError(f"{name}: path declarations differ from access graph")
            node = nodes[name]
            sites = _sites(name, body, node, writers)
            path = _Body(name, words, body, sites).block(0, len(body)) if name in writers else SKIP
            if (list(_leaves(path, "write")) != node.direct or
                    list(_leaves(path, "call")) != [c for c in node.calls if c in writers]):
                raise ValueError(f"{name}: principal path differs from access graph")
            result[name] = path
    if result.keys() != nodes.keys():
        raise ValueError("path table differs from access graph")
    return result
