# SPDX-License-Identifier: Apache-2.0
"""Match compiler claims to individual Kotodama annotations in the pinned source."""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import re

# Keep literal strings atomic, including apparent comments or annotations inside them.
_TOKEN = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\]|\\.)*"|\w+|::|==|!=|>=|<=|\S', re.S)
_KINDS = {"ensures": ("ensures",), "prove": ("prove",), "invariant": ("loop-entry", "loop-step"),
          "contract": ("invariant",), "requires": ("precondition",)}
# These units start from every contract invariant or establish it. Each of their returns proves it.
_WRITERS = {"kotoage", "hajimari", "kaizen"}


def tokens(text: str):
    return [m for m in _TOKEN.finditer(text) if not m[0].startswith(("//", "/*"))]


@dataclass(frozen=True)
class Clause:
    number: int
    owner: str
    kind: str
    body: tuple[str, ...]
    label: str = ""

    def title(self) -> tuple[str, ...]:
        """A call names the callee of a precondition. A return names the contract invariant."""
        return (self.label, ":", *self.body) if self.label else self.body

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


def functions(source: str) -> dict[str, str]:
    """Name every function with the unit kind of its compiler report."""
    words = [m[0] for m in tokens(source)]
    kinds = {}
    for i, word in enumerate(words):
        if word == "fn" and i + 1 < len(words):
            before = words[i-1] if i else ""
            name, kind = words[i+1], before if before in ("kotoage", "view") else "fn"
        elif word in ("hajimari", "kaizen") and words[i+1:i+2] == ["("]:
            name = kind = word
        else:
            continue
        if name in kinds:
            raise ValueError(f"duplicate function {name}")
        kinds[name] = kind
    return kinds


def annotations(source: str) -> dict[tuple[int, int], Clause]:
    """The location is the first token *inside* the annotation's parentheses.

    A private precondition is an assumption that each caller proves. A public one would be
    an unproved claim about the outside, or an executable check, and is refused.
    """
    words = tokens(source)
    kinds = functions(source)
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
        elif token == "requires" and (owner is None or kinds.get(owner) != "fn"):
            raise ValueError("review new public preconditions before accepting the contract proofs")
        if token not in _KINDS or token == "contract":
            continue
        kind, holder, label = token, owner, owner if token == "requires" else ""
        if token == "invariant" and i + 1 < len(words) and words[i][0] != "(":
            # A named invariant belongs to the contract, whichever function precedes it.
            kind, holder, label = "contract", "", words[i][0]
            if not label.isidentifier():
                raise ValueError("unexpected invariant clause")
            i += 1
        if holder is None or i == len(words) or words[i][0] != "(":
            raise ValueError(f"unexpected {token} clause")
        start = i + 1
        i, depth, commas = start, 1, []
        while depth and i < len(words):
            if words[i][0] == "," and depth == 1:
                commas.append(i)
            depth += int(words[i][0] in "([{") - int(words[i][0] in ")]}")
            i += 1
        end = i - 1
        if commas and commas[-1] == end - 1:
            end = commas.pop()
        if depth or start >= end:
            raise ValueError(f"empty or incomplete {token} clause")
        if token == "requires" and commas:
            raise ValueError("review new executable preconditions before accepting the contract proofs")
        offset = words[start].start()
        point = 1 + source.count("\n", 0, offset), offset - source.rfind("\n", 0, offset)
        sites[point] = Clause(len(sites) + 1, holder, kind, tuple(m[0] for m in words[start:end]), label)
    return sites


def check(contract: str, path: Path, source: str, units: list[dict],
          calls: dict[str, list[str]], writers: dict[str, list[str]]) -> Coverage:
    """Check each claim and the converse, including inlined helper assertions.

    Only assertions and invariants inside the body can be inherited through a local call.
    Each postcondition must belong to the function whose report contains it. Every return
    of a public writer or initializer proves each contract invariant after its postconditions.
    Every function that calls a helper with preconditions proves the full list at each call.
    """
    sites = annotations(source)
    kinds = functions(source)
    shared = tuple(c.number for c in sites.values() if c.kind == "contract")
    assumed = defaultdict(list)
    for c in sites.values():
        if c.kind == "requires":
            assumed[c.owner].append(c.number)
    reported = {u["name"] for u in units if u["kind"] != "bytecode"}
    for name, kind in kinds.items():
        if name not in reported and (shared and kind in _WRITERS
                                     or any(t in assumed for t in calls.get(name, ()))):
            raise ValueError(f"{path}: {name} has no report for the claims it must prove")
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
        returns = []
        entered = defaultdict(list)
        assertion_balance = False
        for claim in unit["obligations"]:
            loc = claim["location"]
            line, col = loc["line"], loc["column"]
            clause = sites.get((line, col))
            kind = claim["kind"]
            if (type(line) is not int or type(col) is not int or loc["file"] != str(path)
                    or not clause or kind not in _KINDS[clause.kind] or claim["status"] != "proved"
                    or clause.kind != "contract" and
                    clause.owner not in ({name} if kind == "ensures" else reachable)
                    or tuple(m[0] for m in tokens(claim["title"])) != clause.title()):
                raise ValueError(f"{path}:{line}:{col}: {name} has an unmatched {kind} claim")
            if clause.owner == name or clause.kind in ("contract", "requires"):
                required.discard((clause.number, kind))
            if kind in ("ensures", "invariant"):
                returns.append(clause.number)
            if kind == "precondition":
                entered[clause.owner].append(clause.number)
            elif kind == "ensures":
                ordered.append(clause.number)
            elif kind == "prove" and clause.reads("balance"):
                assertion_balance = True
        own = declared[name]
        ids = tuple(c.number for c in own)
        if ids and (not ordered or tuple(ordered) != ids * (len(ordered) // len(ids))):
            raise ValueError(f"{path}: {name} needs every postcondition in source order per group")
        group = ids + (shared if kinds[name] in _WRITERS else ())
        if group and (not returns or tuple(returns) != group * (len(returns) // len(group))):
            raise ValueError(f"{path}: {name} needs every contract invariant at each return")
        for target in set(calls[name]) & assumed.keys():
            before, seen = tuple(assumed[target]), tuple(entered[target])
            times = len(seen) // len(before)
            if seen != before * times or times < calls[name].count(target):
                raise ValueError(f"{path}: {name} needs every precondition of {target} at each call")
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
