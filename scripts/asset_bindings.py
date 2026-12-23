# SPDX-License-Identifier: Apache-2.0
"""Project the operands at every direct write and every call to a writer.

Calls are indexed in lexical order within a caller. Their actual arguments
are paired with formals in declaration order. Expressions retain the original
tokens, including literal spellings. This projection never evaluates them.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import re
import tomllib
from typing import TYPE_CHECKING

import asset_abi
import asset_paths
from verify_contract_proofs import ROOT, Snapshot, effects, permission_tokens

if TYPE_CHECKING:
    from check_asset_access import Function


OUTPUT = ROOT / "formal/SoraSwap/AssetBindings.lean"
IDENT = re.compile(r"[A-Za-z_]\w*", re.ASCII)
LITERAL = re.compile(r'\d+|"(?:[^"\\\x00-\x1f]|\\[^\x00-\x1f])*"', re.ASCII)
TYPES = set(asset_abi.KINDS) | {"bool"}
OPERANDS = {
    "transfer": {"source", "destination", "asset_definition", "amount"},
    "mint": {"account", "asset_definition", "amount"},
    "burn": {"account", "asset_definition", "amount"},
    "register": {"asset_definition", "name", "spec", "mintable", "owning_domain"},
}
Args = list[tuple[str, str]]


@dataclass
class Binding:
    params: list[str]
    writes: list[tuple[str, Args]]
    calls: list[tuple[str, Args]]
    private: bool
    aliases: list[str]
    states: dict[str, str]


def _aliases(name: str, params: list[str], body: list[str]) -> list[str]:
    """Admit only immutable, function-scope reads of the active authority.

    The reviewed writer subset binds names with let, var, for and simple
    Option patterns. Protect formal parameters and scalar state names as well. A reassignment
    or shadow in any branch would invalidate syntactic forwarding, even
    if this projection cannot show that branch runs.
    """
    aliases: dict[str, int] = {}
    binders: dict[int, str] = {}
    declarations = set()
    depth = 0
    for i, word in enumerate(body):
        depth += int(word in ("(", "[", "{")) - int(word in (")", "]", "}"))
        if word in ("let", "var", "for"):
            binding = i + 1
            if word == "let" and body[binding:binding+3] == ["Option", "::", "some"]:
                binding += 4
                if body[binding-1:binding] != ["("] or body[binding+1:binding+3] != [")", "="]:
                    raise ValueError(f"{name}: unsupported option binding")
                declarations.add(binding + 2)
            else:
                if word == "let" and body[binding:binding+1] == ["decimal"]:
                    binding += 1
                if body[binding+1:binding+2] != (["in"] if word == "for" else ["="]):
                    raise ValueError(f"{name}: unsupported local binding")
                if word != "for":
                    declarations.add(binding + 1)
            if not IDENT.fullmatch(body[binding]):
                raise ValueError(f"{name}: unsupported local identifier")
            binders[binding] = body[binding]
            if body[binding+1:binding+8] == ["=", "context", "::", "authority", "(", ")", ";"]:
                if (depth or word != "let" or binding != i + 1 or
                        (i and body[i-1] not in (";", "}")) or body[binding] == "_"):
                    raise ValueError(f"{name}: authority alias must be an immutable outer declaration")
                aliases[body[binding]] = binding
        elif word == "=" and body[i+1:i+2] == [">"]:
            if body[max(0, i-3):i] == ["Option", "::", "none"]:
                continue
            if (body[max(0, i-6):i-2] != ["Option", "::", "some", "("] or
                    body[i-1] != ")" or not IDENT.fullmatch(body[i-2])):
                raise ValueError(f"{name}: unsupported match binding")
            binders[i-2] = body[i-2]

    protected = set(params) | aliases.keys()
    for pos, key in binders.items():
        if key in params or (key in aliases and aliases[key] != pos):
            raise ValueError(f"{name}: shadowed writer operand {key}")
    for key, pos in aliases.items():
        if key in body[:pos]:
            raise ValueError(f"{name}: use before authority binding {key}")

    # For every assignment require an unambiguous, unprotected root.
    # This excludes tuple, parenthesized and compound assignments.
    start = 0
    for i, word in enumerate(body):
        if word in (";", "{", "}"):
            start = i + 1
        elif word == "=" and i not in declarations and body[i+1:i+2] != [">"]:
            lhs = body[start:i]
            if not (lhs and IDENT.fullmatch(lhs[0]) and
                    (len(lhs) == 1 or (len(lhs) == 3 and lhs[1] == "." and IDENT.fullmatch(lhs[2]))
                     or (lhs[1:2] == ["["] and lhs[-1] == "]" and lhs.count("]") == 1))):
                raise ValueError(f"{name}: unsupported assignment target")
            if lhs[0] in protected:
                raise ValueError(f"{name}: reassigned writer operand {lhs[0]}")
    return list(aliases)


def _params(name: str, header: list[str], private: bool) -> list[str]:
    result = []
    i = 0
    while i < len(header):
        if header[i] not in TYPES:
            raise ValueError(f"{name}: unknown parameter type {header[i]}")
        i += 1
        if private and header[i:i+1] == ["_"]:
            i += 1
        if (i >= len(header) or header[i] == "_" or not IDENT.fullmatch(header[i])
                or header[i] in result or (i+1 < len(header) and header[i+1] != ",")):
            raise ValueError(f"{name}: invalid or duplicate parameter")
        result.append(header[i])
        i += 2
    return result


def _arguments(name: str, body: list[str], close: dict[int, int], opening: int) -> Args:
    """Parse the reviewed operand shapes, using an empty label for positional arguments.

    Nested call parentheses have their own argument lists. Only the outer call
    binds a writer's formals. Pure subexpressions stay opaque.
    """
    end = close[opening]
    i = opening + 1
    found = []
    labels = set()
    while i < end:
        label = ""
        if body[i+1] == ":":
            label = body[i]
            if not IDENT.fullmatch(label) or label == "_" or label in labels:
                raise ValueError(f"{name}: invalid or duplicate argument {label}")
            i += 2
        if labels and bool(label) != ("" not in labels):
            raise ValueError(f"{name}: mixed positional and named arguments")
        labels.add(label)
        start = i
        while True:
            if LITERAL.fullmatch(body[i]):
                i += 1
            elif IDENT.fullmatch(body[i]) and body[i] != "_":
                i += 1
                if body[i] == "::":
                    if not IDENT.fullmatch(body[i+1]):
                        raise ValueError(f"{name}: missing qualified name")
                    i += 2
                if body[i] == "(":
                    _arguments(name, body, close, i)
                    i = close[i] + 1
                while body[i] == ".":
                    if body[i+1] not in {"get", "expect", "unwrap_or"} or body[i+2] != "(":
                        raise ValueError(f"{name}: unsupported member expression")
                    _arguments(name, body, close, i+2)
                    i = close[i+2] + 1
            else:
                raise ValueError(f"{name}: missing or unsupported operand")
            if body[i] != "-":
                break
            i += 1
        if i != end and body[i] != ",":
            raise ValueError(f"{name}: unsupported argument syntax near {body[i]!r}")
        found.append((label, "".join(body[start:i])))
        i += 1
    return found


def _bind(target: str, params: list[str], args: Args) -> Args:
    if len(params) != len(args):
        raise ValueError(f"{target}: wrong argument count")
    if args and not args[0][0]:
        return list(zip(params, (value for _, value in args), strict=True))
    named = dict(args)
    if named.keys() != set(params):
        raise ValueError(f"{target}: unknown or missing argument")
    return [(key, named[key]) for key in params]


def bindings(snapshot: Snapshot, nodes: dict[str, Function]) -> dict[str, Binding]:
    from check_asset_access import declarations

    routes = asset_paths.paths(snapshot, nodes)
    writers = {k for k, p in routes.items() if p != asset_paths.SKIP}
    policy = tomllib.loads(snapshot.policy.decode())
    result = {}
    for item in tomllib.loads(snapshot.manifest.decode())["contracts"]:
        source = snapshot.sources[ROOT / item["source"]].decode()
        contract = item["name"]
        expected = policy[contract]["effects"]
        if effects(source) != expected:
            raise ValueError(f"{contract}: direct operands differ from formal/contracts.toml")
        words = permission_tokens(source)
        states = {}
        scalar_types = {"AccountId": "account", "AssetDefinitionId": "asset"}
        for i, token in enumerate(words):
            if token == "state" and words[i+1] in scalar_types:
                field = words[i+2]
                if (not IDENT.fullmatch(field) or field == "_" or
                        words[i+3:i+4] != [";"] or field in states):
                    raise ValueError(f"{contract}: ambiguous scalar declaration {field}")
                states[field] = scalar_types[words[i+1]]
        starts = {words[i+1]: i+3 for i, t in enumerate(words) if t == "fn"}
        for fn, (kind, _, body) in declarations(words).items():
            name = f"{contract}.{fn}"
            if name not in writers:
                continue
            if fn not in starts or not all(IDENT.fullmatch(k) for k in name.split(".")):
                raise ValueError(f"{name}: unsupported writer declaration")
            start = starts[fn]
            params = _params(name, words[start:words.index(")", start)], kind == "private")
            sites = asset_paths._sites(name, body, nodes[name], writers)
            close = asset_paths._Body(name, words, body, sites).close
            if kind != nodes[name].kind:
                raise ValueError(f"{name}: stale helper visibility")
            if states.keys() & set(params):
                raise ValueError(f"{name}: parameter shadows scalar state")
            record = Binding(params, [], [], kind == "private",
                             _aliases(name, params + list(states), body), states)
            for _, (opening, site) in sorted(sites.items()):
                args = _arguments(name, body, close, opening)
                target = site.value
                if site.kind == "call" and target in writers:
                    record.calls.append((target, args))
                elif site.kind == "write" and target in OPERANDS and dict(args).keys() == OPERANDS[target]:
                    record.writes.append((target, args))
                else:
                    raise ValueError(f"{name}: unsupported operands at {site}")
            # Check the parsed names, values and order against the independent
            # direct-effect projection, including the quoted registration name.
            writes = [op + "(" + ",".join(k + ":" + v for k, v in args) + ")"
                      for op, args in record.writes]
            if writes != expected.get(fn, []):
                raise ValueError(f"{name}: inconsistent direct write projection")
            if [t for t, _ in record.calls] != list(asset_paths._leaves(routes[name], "call")):
                raise ValueError(f"{name}: inconsistent call ordinals")
            result[name] = record
    if not writers or result.keys() != writers:
        raise ValueError("missing writer bindings")
    for record in result.values():
        record.calls = [(t, _bind(t, result[t].params, args)) for t, args in record.calls]
    return result


def render(table: dict[str, Binding]) -> str:
    def quote(value):
        return json.dumps(value, ensure_ascii=False)

    def action(head, args):
        fields = ", ".join(f"({quote(k)}, {quote(v)})" for k, v in args)
        return f"⟨{head}, [{fields}]⟩"

    def group(rows):
        return "[" + ",\n     ".join(rows) + "]"

    lines = [
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "-- Generated by python3 scripts/asset_bindings.py --write. Review changes before accepting.",
        "import SoraSwap.AssetBinding", "", "namespace SoraSwap.AssetBindings",
        "open SoraSwap.AssetBinding", "", "def all : List Function := [",
    ]
    rows = []
    for name, record in sorted(table.items()):
        params = ", ".join(map(quote, record.params))
        writes = group(action("." + op, args) for op, args in record.writes)
        calls = group(action(quote(target), args) for target, args in record.calls)
        rows.append(f"  ⟨{quote(name)}, [{params}],\n    {writes},\n    {calls}⟩")
    aliases = [f"  ({quote(name)}, {quote(key)})"
               for name, record in sorted(table.items()) for key in record.aliases]
    private = [f"  {quote(name)}" for name, record in sorted(table.items()) if record.private]
    owners = {name: name.rsplit(".", 1)[0] for name in sorted(table)}
    contracts = {owner: table[name].states for name, owner in owners.items()}
    modules = [f"  ({quote(name)}, {quote(owner)})" for name, owner in owners.items()]
    scalars = [f"  (({quote(owner)}, {quote(field)}), .{kind})"
               for owner, fields in sorted(contracts.items()) for field, kind in sorted(fields.items())]
    return "\n".join([*lines, ",\n".join(rows), "]", "",
                      "def aliases : List (String × String) := [", ",\n".join(aliases), "]", "",
                      "def privateWriters : List String := [", ",\n".join(private), "]", "",
                      "def owners : List (String × String) := [", ",\n".join(modules), "]", "",
                      "def scalars : List ((String × String) × AssetABI.Kind) := [",
                      ",\n".join(scalars), "]", "",
                      "end SoraSwap.AssetBindings", ""])


def check(snapshot: Snapshot, nodes: dict[str, Function], *, write: bool = False) -> int:
    table = bindings(snapshot, nodes)
    source = render(table).encode("utf-8")
    if write:
        snapshot.verify_current(ROOT)
        OUTPUT.write_bytes(source)
    elif not OUTPUT.is_file() or OUTPUT.read_bytes() != source:
        raise ValueError("AssetBindings.lean missing or stale. Review before regenerating with --write.")
    return len(table)


def main() -> None:
    from check_asset_access import graph

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the Lean operand table")
    args = parser.parse_args()
    snapshot = Snapshot.read(ROOT)
    try:
        count = check(snapshot, graph(snapshot), write=args.write)
        snapshot.verify_current(ROOT)
    except (OSError, ValueError) as err:
        parser.error(str(err))
    verb = "Regenerated" if args.write else "Checked"
    print(f"{verb} argument bindings for {count} asset writers.")


if __name__ == "__main__":
    main()
