# SPDX-License-Identifier: Apache-2.0
"""Match compiler claims to individual Kotodama annotations in the pinned source."""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import re

# Keep literal strings atomic, including apparent comments or annotations inside them.
_TOKEN = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\]|\\.)*"|\w+|::|==|!=|>=|<=|\S', re.S)
_KINDS = {"ensures": ("ensures",), "prove": ("prove",), "invariant": ("loop-entry", "loop-step")}


def tokens(text: str):
    return [m for m in _TOKEN.finditer(text) if not m[0].startswith(("//", "/*"))]


@dataclass(frozen=True)
class Clause:
    number: int
    owner: str
    kind: str
    body: tuple[str, ...]

    def reads(self, field: str) -> bool:
        return any(self.body[i:i+6] == ("ledger", "::", "asset", "::", field, "(")
                   for i, word in enumerate(self.body) if word == "ledger")


@dataclass(frozen=True)
class Postconditions:
    declared: tuple[int, ...]
    proved: tuple[int, ...]
    balance: bool
    supply: bool
    assertion_balance: bool


@dataclass(frozen=True)
class Coverage:
    clauses: int
    posts: dict[str, Postconditions]


def annotations(source: str) -> dict[tuple[int, int], Clause]:
    """The location is the first token *inside* the annotation's parentheses."""
    words = tokens(source)
    sites = {}
    owner = None
    i = 0
    while i < len(words):
        token = words[i][0]
        i += 1
        if token == "fn":
            owner = words[i][0]
        elif token in ("hajimari", "kaizen"):
            owner = token
        elif token == "requires":
            raise ValueError("review new preconditions before accepting the contract proofs")
        if token not in _KINDS:
            continue
        if owner is None or i == len(words) or words[i][0] != "(":
            raise ValueError(f"unexpected {token} clause")
        start = i + 1
        i, depth = start, 1
        while depth and i < len(words):
            depth += int(words[i][0] == "(") - int(words[i][0] == ")")
            i += 1
        if depth or i == start + 1:
            raise ValueError(f"empty or incomplete {token} clause")
        offset = words[start].start()
        point = 1 + source.count("\n", 0, offset), offset - source.rfind("\n", 0, offset)
        sites[point] = Clause(len(sites) + 1, owner, token, tuple(m[0] for m in words[start:i-1]))
    return sites


def check(contract: str, path: Path, source: str, units: list[dict],
          calls: dict[str, list[str]], writers: dict[str, list[str]]) -> Coverage:
    """Check each claim and the converse, including inlined helper assertions.

    Only assertions and invariants inside the body can be inherited through a local call.
    Each postcondition must belong to the function whose report contains it.
    """
    sites = annotations(source)
    required = {(c.number, k) for c in sites.values() for k in _KINDS[c.kind]}
    declared = defaultdict(list)
    for c in sites.values():
        if c.kind == "ensures":
            declared[c.owner].append(c)
    posts = {}
    for unit in units:
        if unit["kind"] == "bytecode":
            continue
        name = unit["name"]
        reachable = {name}
        todo = [name]
        while todo:
            for target in calls[todo.pop()]:
                if target not in reachable:
                    reachable.add(target)
                    todo.append(target)
        ordered = []
        assertion_balance = False
        for claim in unit["obligations"]:
            loc = claim["location"]
            line, col = loc["line"], loc["column"]
            clause = sites.get((line, col))
            kind = claim["kind"]
            if (type(line) is not int or type(col) is not int or loc["file"] != str(path)
                    or not clause or kind not in _KINDS[clause.kind] or claim["status"] != "proved"
                    or clause.owner not in ({name} if kind == "ensures" else reachable)
                    or tuple(m[0] for m in tokens(claim["title"])) != clause.body):
                raise ValueError(f"{path}:{line}:{col}: {name} has an unmatched {kind} claim")
            if clause.owner == name:
                required.discard((clause.number, kind))
            if kind == "ensures":
                ordered.append(clause.number)
            elif kind == "prove" and clause.reads("balance"):
                assertion_balance = True
        own = declared[name]
        ids = tuple(c.number for c in own)
        if ids and (not ordered or tuple(ordered) != ids * (len(ordered) // len(ids))):
            raise ValueError(f"{path}: {name} needs every postcondition in source order per group")
        if unit["kind"] == "kotoage" and ids:
            posts[f"{contract}.{name}"] = Postconditions(
                ids, tuple(ordered), any(c.reads("balance") for c in own),
                any(c.reads("total_supply") for c in own), assertion_balance)
    if required:
        raise ValueError(f"{path}: missing source obligations {sorted(required)}")
    # An inlined assertion at another site or an unrelated condition in
    # this function does not count. Each writer needs a local balance claim.
    for fn, effects in writers.items():
        fields = {"balance"}
        if any(not op.startswith("transfer(") for op in effects):
            fields.add("total_supply")
        for field in fields:
            if not any(c.owner == fn and c.kind in {"prove", "ensures"} and c.reads(field)
                       for c in sites.values()):
                raise ValueError(f"{path}: direct writer {fn} has no {field} claim of its own")
    return Coverage(len(sites), posts)


def summary(posts: dict[str, Postconditions], roots: set[str]) -> str:
    """Separate mentions in the public specification from local or inlined assertions."""
    rows = [posts[name] for name in roots]
    return (f"Asset callers have {sum(len(r.declared) for r in rows)} postconditions and "
            f"{sum(len(r.proved) for r in rows)} checked instances. "
            f"Public postconditions mention balances on {sum(r.balance for r in rows)} callers, "
            f"supply alone on {sum(r.supply and not r.balance for r in rows)} and neither on "
            f"{sum(not (r.supply or r.balance) for r in rows)}. "
            f"An additional {sum(r.assertion_balance and not r.balance for r in rows)} callers "
            "have balance assertions in their source reports.")
