#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Connect principal identifiers to the StateMap reads in writer call paths.

Project the reviewed operand subset. Any additional form in these modules
needs review. The inputs to Lean still include authentic map observations.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
import re
import tomllib

import asset_abi
import asset_bindings as ab
import asset_paths
from verify_contract_proofs import ROOT, Snapshot, permission_tokens

OUTPUT = ROOT / "formal/SoraSwap/AssetMaps.lean"
ID = r"[A-Za-z_][A-Za-z_0-9]*"
GET = re.compile(rf"({ID})\.get\((?:key:)?({ID})\)(.*)")
TYPES = {"AccountId": "account", "AssetDefinitionId": "asset", "int": "integer", "Name": "name"}
OWNERS = {
    "bridge.sccp_bridge", "cover.policy_manager", "dlmm_hooks.hook_manager",
    "escrow.conditional_escrow", "intents.settlement_router", "launchpad.sale_factory",
    "margin.portfolio_margin", "operators.registry", "options.factory", "perps.perps_engine",
    "rwa.market", "vaults.manager",
}


@dataclass(frozen=True)
class Rule:
    root: str
    writer: str
    expression: str
    key: str
    key_kind: str
    state: str
    result: str
    fallback: str

    def lean(self):
        return (f'  ⟨"{self.root}", "{self.writer}", {json.dumps(self.expression)},\n'
                f'    {self.key}, .{self.key_kind}, "{self.state}", .{self.result}, {self.fallback}⟩')


def _one(values, context):
    values = list(values)
    if len(values) != 1:
        raise ValueError(f"{context}: expected exactly one binding")
    return values[0]


class Projection:
    def __init__(self, snapshot, nodes, *, owners=OWNERS):
        from check_asset_access import declarations

        self.bindings = ab.bindings(snapshot, nodes)
        for caller, function in self.bindings.items():
            for target, _ in function.calls:
                owner = target.rsplit(".", 1)[0]
                if owner in owners and owner != caller.rsplit(".", 1)[0]:
                    raise ValueError(f"{caller}: unreviewed import into map reader {owner}")
        self.params = {name: dict(fields) for name, fields in asset_abi.signatures(snapshot, nodes).items()}
        self.bodies, self.maps, self.positions, self.close = {}, {}, {}, {}
        self.headers = {}
        for item in tomllib.loads(snapshot.manifest.decode())["contracts"]:
            owner = item["name"]
            if owner not in owners:
                continue
            words = permission_tokens(snapshot.sources[ROOT / item["source"]].decode())
            for i, word in enumerate(words):
                if word == "state" and words[i+1:i+3] == ["StateMap", "<"]:
                    if (i+8 >= len(words) or words[i+4] != "," or words[i+6] != ">" or
                            words[i+8] != ";" or not ab.IDENT.fullmatch(words[i+7]) or
                            (owner, words[i+7]) in self.maps):
                        raise ValueError(f"{owner}: unsupported map declaration")
                    self.maps[owner, words[i+7]] = (words[i+3], words[i+5])
                if word == "fn":
                    self.headers[owner + "." + words[i+1]] = words[i:words.index("{", i)]
            fields = {field for contract, field in self.maps if contract == owner}
            for fn, (_, _, body) in declarations(words).items():
                name = owner + "." + fn
                self.bodies[name] = body
                if name in self.bindings:
                    writer = self.bindings[name]
                    if fields.intersection(writer.params) or fields.intersection(writer.states):
                        raise ValueError(f"{name}: ambiguous map name")
                    # Indexed writes are legitimate. Protect map names against
                    # local shadowing and assignment to the whole binding.
                    masked = ["_indexed" if word in fields and body[i+1:i+2] == ["["] else word
                              for i, word in enumerate(body)]
                    ab._aliases(name, list(fields), masked)
                    sites = asset_paths._sites(name, body, nodes[name], set(self.bindings))
                    self.close[name] = asset_paths._Body(name, words, body, sites).close
                    for kind in ("call", "write"):
                        self.positions[name, kind] = [i for i, (_, site) in sorted(sites.items())
                                                      if site.kind == kind]

    def require_helper(self, owner, fn, body, result, param=""):
        name = owner + "." + fn
        if (self.headers.get(name) != permission_tokens(f"fn {fn}({param}) -> {result}")
                or self.bodies.get(name) != permission_tokens(body)):
            raise ValueError(f"{owner}.{fn}: unreviewed map helper")

    def scoped(self, writer, var, use):
        """Locate an unshadowed immutable binding dominating this exact operand."""
        body = self.bodies[writer]
        if var in self.bindings[writer].params:
            raise ValueError(f"{writer}: local {var} shadows a parameter")
        plain = ["let", var, "="]
        option = ["if", "let", "Option", "::", "some", "(", var, ")", "="]
        start, tokens = _one(((i, head) for head in (plain, option)
                              for i, token in enumerate(body)
                              if token == head[0] and body[i:i+len(head)] == head),
                             f"{writer}.{var}")
        # Protect this name with the same grammar used for forwarded parameters.
        # Only the selected binding may introduce the name.
        masked = body.copy()
        masked[start + tokens.index(var)] = "_selected"
        ab._aliases(writer, [var], masked)
        pos = start + len(tokens)
        branch = tokens == option
        end = body.index("{" if branch else ";", pos)
        if (end >= use or (start and body[start-1] not in (";", "{", "}")) or
                any(start < right <= use for left, right in self.close[writer].items()
                    if left < start and body[left] == "{") or
                (branch and use >= self.close[writer][end])):
            raise ValueError(f"{writer}: {var} outside binding scope")
        return "".join(body[pos:end]), pos, branch

    def expand(self, owner, expression):
        """Small pure accessors with a single map expression after a guard."""
        helpers = {
            "route_local_asset_value(route)": ("route", "AssetDefinitionId",
                "RouteLocalAsset.get(route).unwrap_or(ListingFeeAsset)"),
            "route_vault_value(route)": ("route", "AccountId",
                "RouteVaultAccount.get(route).unwrap_or(TreasuryAccount)"),
            "intent_owner(intent_id:intent_id)": ("intent", "AccountId",
                "IntentOwner.get(key:intent_id).unwrap_or(default:context::authority())"),
            "market_owner(market_id:market_id)": ("market", "AccountId",
                "MarketOwner.get(key:market_id).unwrap_or(default:context::authority())"),
            "account_market(account_key:account_key)": ("account", "Name",
                "AccountMarket.get(key:account_key).unwrap_or(default:account_key)"),
            "redemption_market(redemption_id:redemption_id)": ("redemption", "Name",
                "RedemptionMarket.get(key:redemption_id).unwrap_or(default:redemption_id)"),
        }
        if expression in helpers:
            tag, result, read = helpers[expression]
            arg = expression.split("(", 1)[1][:-1]
            self.require_helper(owner, expression.split("(")[0],
                                f"assert_{tag}_exists({arg}); return {read};", result, "Name " + arg.split(":")[0])
            return read
        return expression

    def key(self, path, var, key_type, owner):
        root = path[0][0]
        writer, var, use, _ = self.origin(path, var)
        if writer == root and self.params[root].get(var) == key_type:
            return f'.signed "{var}"'
        if writer != root:
            raise ValueError(f"{root}: unresolved nested key {writer}.{var}")
        if root in ("perps.perps_engine.run_liquidation_pass", "perps.perps_engine.native_lifecycle_tick"):
            # asset_paths also pins the list bound, producer and its arguments.
            body = self.bodies[root]
            loop = _one((i for i, word in enumerate(body) if word == "for"
                         and body[i:i+5] == ["for", "position_id", "in", "candidates", "{"]), root)
            if var != "position_id" or key_type != "int" or not loop < use < self.close[root][loop+4]:
                raise ValueError(f"{root}: unexpected scan key")
            masked = body.copy()
            masked[loop+1] = "_selected"
            ab._aliases(root, [var], masked)
            return '.observed "scan.position_id"'
        expr, pos, branch = self.scoped(writer, var, use)
        if root == "escrow.conditional_escrow.native_by_call_settle":
            if (var != "escrow_id" or key_type != "Name" or not branch or
                    expr != 'trigger_event.get_name(Name::parse("escrow_id"))' or
                    self.scoped(root, "trigger_event", pos)[0] != "context::trigger_event()"):
                raise ValueError(f"{root}: unexpected trigger key")
            return '.observed "trigger.escrow_id"'
        source = GET.fullmatch(self.expand(owner, expr))
        if branch or key_type != "Name" or not source:
            raise ValueError(f"{root}: unexpected key selection {expr}")
        state, field, fallback = source.groups()
        if self.params[root].get(field) != "Name" or self.maps.get((owner, state)) != ("Name", "Name"):
            raise ValueError(f"{root}: invalid key map {state}")
        if fallback == ".unwrap_or(missing_name())":
            self.require_helper(owner, "missing_name", 'let missing = Name::parse("missing"); return missing;', "Name")
            default = '(some "missing")'
        elif fallback == f".unwrap_or(default:{field})":
            default = "none"
        else:
            raise ValueError(f"{root}: unexpected key default {fallback}")
        return f'.indirect "{field}" "{state}" {default}'

    def fallback(self, owner, writer, key, kind, suffix, branch):
        if branch and not suffix:
            return ".required"
        if branch:
            raise ValueError(f"{writer}: expected a direct conditional map read")
        if re.fullmatch(rf"\.expect\({ID}::{ID}\)", suffix):
            return ".required"
        matched = re.fullmatch(r"\.unwrap_or\((?:default:)?(.+)\)", suffix)
        if not matched:
            raise ValueError(f"{writer}: unexpected map fallback {suffix}")
        default = matched[1]
        if kind == "account" and default == "context::authority()":
            return ".authority"
        if self.bindings[writer].states.get(default) == kind:
            return f'.scalar "{default}"'
        other = GET.fullmatch(default)
        if (kind == "asset" and other and other[2] == key and
                other[3] == ".unwrap_or(fallback_asset())" and
                self.maps.get((owner, other[1])) == ("Name", "AssetDefinitionId")):
            literal = "62Fk4FPcMuLvW5QjDGNF2a4jAmjM"
            self.require_helper(owner, "fallback_asset",
                                f'let asset = AssetDefinitionId::parse("{literal}"); return asset;', "AssetDefinitionId")
            return f'.alternate "{other[1]}" "{literal}"'
        raise ValueError(f"{writer}: invalid map fallback {default}")

    @staticmethod
    def origin(path, expr):
        """Mirror AssetFrame.position by unwinding parameter lookups."""
        i = len(path) - 1
        while i and expr in path[i-1][2]:
            expr = path[i-1][2][expr]
            i -= 1
        return path[i][0], expr, path[i][1], path[:i+1]

    def read(self, path, kind, expr):
        root = path[0][0]
        writer, text, use, location = self.origin(path, expr)
        scope = self.bindings[writer]
        if (text in scope.params or text in scope.aliases or text in scope.states or
                text in ("context::authority()", "context::seiyaku_subject()")):
            return None
        owner = writer.rsplit(".", 1)[0]
        if owner == "dlmm_hooks.hook_manager" and text.startswith(("input_asset(", "output_asset(")):
            return None
        if any(name.rsplit(".", 1)[0] != owner for name, _, _ in path):
            raise ValueError(f"{writer}: map read crosses an import")
        if ab.IDENT.fullmatch(text):
            read, pos, branch = self.scoped(writer, text, use)
            location = location[:-1] + ((writer, pos, location[-1][2]),)
        else:
            read, branch = text, False
        lookup = GET.fullmatch(self.expand(owner, read))
        if not lookup:
            raise ValueError(f"{writer}: unsupported map expression {read}")
        state, key, suffix = lookup.groups()
        key_type, value_type = self.maps.get((owner, state), ("", ""))
        if key_type not in ("Name", "int") or TYPES.get(value_type) != kind:
            raise ValueError(f"{writer}: invalid map type for {state}")
        return Rule(root, writer, text, self.key(location, key, key_type, owner), TYPES[key_type],
                    state, kind, self.fallback(owner, writer, key, kind, suffix, branch))

    def walk(self, name, stack=()):
        record = self.bindings[name]
        for i, (_, args) in enumerate(record.writes):
            path = stack + ((name, self.positions[name, "write"][i], {}),)
            for slot, text in args:
                if slot in ("source", "destination", "account", "asset_definition"):
                    kind = "asset" if slot == "asset_definition" else "account"
                    rule = self.read(path, kind, text)
                    if rule:
                        yield rule
        for j, (target, args) in enumerate(record.calls):
            if target.rsplit(".", 1)[0] == name.rsplit(".", 1)[0]:
                yield from self.walk(target, stack + ((name, self.positions[name, "call"][j], dict(args)),))


def rules(snapshot, nodes):
    projection = Projection(snapshot, nodes)
    rows = {}
    counts = Counter()
    for root in sorted(projection.params):
        if root.rsplit(".", 1)[0] not in OWNERS:
            continue
        for rule in projection.walk(root):
            counts[rule.result] += 1
            index = (rule.root, rule.writer, rule.expression)
            if rows.setdefault(index, rule) != rule:
                raise ValueError(f"{root}: ambiguous map operand")
    if counts != {"account": 36, "asset": 36}:
        raise ValueError(f"unexpected map coverage {counts}")
    return [rows[k] for k in sorted(rows)]


HEADER = """/- SPDX-License-Identifier: Apache-2.0 -/
-- Generated by python3 scripts/asset_maps.py --write. Review changes before accepting.
import SoraSwap.AssetABI

namespace SoraSwap.AssetMaps

inductive Key where
  | signed (field : String)
  | indirect (field map : String) (otherwise : Option String)
  | observed (label : String)
  deriving DecidableEq

inductive Fallback where
  | required
  | authority
  | scalar (field : String)
  | alternate (map literal : String)
  deriving DecidableEq

structure Rule where
  root : String
  writer : String
  expression : String
  key : Key
  keyKind : AssetABI.Kind
  state : String
  result : AssetABI.Kind
  fallback : Fallback
  deriving DecidableEq

def all : List Rule := [
"""


def render(rows):
    return HEADER + ",\n".join(row.lean() for row in rows) + "\n]\n\nend SoraSwap.AssetMaps\n"


def check(snapshot, nodes, *, write=False):
    result = rules(snapshot, nodes)
    content = render(result).encode()
    if write:
        OUTPUT.write_bytes(content)
    elif not OUTPUT.is_file() or OUTPUT.read_bytes() != content:
        raise ValueError("missing or stale AssetMaps.lean")
    return len(result)


if __name__ == "__main__":
    from check_asset_access import graph

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the reviewed lookup table")
    args = parser.parse_args()
    snapshot = Snapshot.read(ROOT)
    try:
        count = check(snapshot, graph(snapshot), write=args.write)
        snapshot.verify_current(ROOT)
    except (OSError, ValueError) as err:
        parser.exit(1, f"{err}\n")
    print(f"Checked {count} map selectors for 36 account and 36 asset operands")
